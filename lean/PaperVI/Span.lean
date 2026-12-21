/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.Seven

/-!
# Theorem 1.1(1): the unconstrained rank-5 span dichotomy

Paper VI, Theorem 1.1(1), over every infinite field `K`:
* `comp_shapes` (proof, note lines 35–41): a compression of size `7` of a space with `crk = 5`, `ncrk = 7` has
  shape `(0, 7)`, `(6, 1)` or `(3, 4)`, or else `d_Q ≤ 7`. (`(7, 0)`: `U` is everything; `(4, 3)`: `Q₂₁` has
  `crk 2`, `ncrk 3`, so `d ≤ 3` by `dQ_le_three`; `(1, 6)`: rank-4 rigidity; `(5, 2)`, `(2, 5)`: impossible.)
* `restrict_kernel`: with a `(0, q)`-compression, the space lives on `q` columns (note line 20).
* `core7`: the seven-column core, via the rank normal form and `seven_normal_dQ` (note lines 20–31).
* `span_dichotomy_unique`, `span_dichotomy`, `span_dichotomy_unique_row`: the three forms of Theorem 1.1(1);
  `spanDichotomy_holds`, `spanDichotomyUnique_holds`, `spanDichotomyUniqueRow_holds`, `spanShapes_holds`: the
  same as the `Prop`s of `PaperVI.Statements`.
* Helpers: `comp_transport` (compressions under `B ↦ P B Q`), `isCompression_trSp`, `hasComp_of_trSp`
  (transposition swaps `(p, q)`).
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

variable {K : Type*} [Field K]

/-- Compressions push forward along a transport `B ↦ P B Q` (with `Q Q' = 1`). -/
lemma comp_transport {m n m₀ n₀ : Type*} [Fintype m] [Fintype n] [Fintype m₀] [Fintype n₀]
    [DecidableEq n] {P : Matrix m₀ m K} {Q : Matrix n n₀ K} {Q' : Matrix n₀ n K} (hQ : Q * Q' = 1)
    {L : Submodule K (Matrix m n K)} {U : Submodule K (n → K)} {Y : Submodule K (m → K)}
    (hc : IsCompression L U Y) :
    IsCompression (transport P Q L) (U.map Q'.mulVecLin) (Y.map P.mulVecLin) := by
  intro X hX u' hu'
  obtain ⟨B, hB, rfl⟩ := mem_transport.mp hX
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hu'
  refine Submodule.mem_map.mpr ⟨B *ᵥ u, hc B hB u hu, ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ, Matrix.mul_one]

/-- A compression `(U, Y)` of `L` gives the compression `(Y^⊥, U^⊥)` of `Lᵀ`. -/
lemma isCompression_trSp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {L : Submodule K (Matrix m n K)} {U : Submodule K (n → K)} {Y : Submodule K (m → K)}
    (hc : IsCompression L U Y) : IsCompression (trSp L) (perp Y) (perp U) := by
  intro B hB w hw
  rw [mem_trSp] at hB
  rw [mem_perp] at hw ⊢
  intro u hu
  have := hw _ (hc _ hB u hu)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  exact this

/-- A `(p, q)`-compression of `Rᵀ` is a `(q, p)`-compression of `R`. -/
lemma hasComp_of_trSp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (R : Submodule K (Matrix m n K)) {p q : ℕ} (h : HasComp (trSp R) p q) : HasComp R q p := by
  obtain ⟨U, Y, hc, hp, hq⟩ := h
  have hc' := isCompression_trSp hc
  rw [trSp_trSp] at hc'
  refine ⟨perp Y, perp U, hc', ?_, ?_⟩
  · have := finrank_perp U
    omega
  · have := finrank_perp Y
    omega

/-- **Shapes of size-7 compressions** (Paper VI, proof of Theorem 1.1(1), note lines 35–41). If
`crk Q = 5`, `ncrk Q = 7` and `(U, Y)` is a compression of size `7`, then `p = dim Y` is `0`, `6` or `3`, or
`d_Q ≤ 7`. (The proof follows `PaperIV.rig_col`.) -/
theorem comp_shapes [Infinite K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (Q : Submodule K (Matrix m n K)) (hc : crk Q = 5) (hnc : ncrk Q = 7)
    (U : Submodule K (n → K)) (Y : Submodule K (m → K)) (hcomp : IsCompression Q U Y)
    (hsize : finrank K Y + (Fintype.card n - finrank K U) = 7) :
    finrank K Y = 0 ∨ finrank K Y = 6 ∨ finrank K Y = 3 ∨ dQ Q ≤ 7 := by
  classical
  obtain ⟨c, GC, PmC, hcN, hGCk, -, hGCN, hPmC⟩ := exists_compl_mat (le_top : U ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hcN
  have hPmC' : ∀ v, v - GC *ᵥ (PmC *ᵥ v) ∈ U := fun v => hPmC v Submodule.mem_top
  obtain ⟨cY, GY, PmY, -, hGYk, -, hGYN, hPmY⟩ := exists_compl_mat (le_top : Y ≤ ⊤)
  have hPmY' : ∀ w, w - GY *ᵥ (PmY *ᵥ w) ∈ Y := fun w => hPmY w Submodule.mem_top
  have hYkill := pm_kill hGYk hGYN hPmY'
  obtain ⟨EU, hEUr, hEUk⟩ := exists_basisMat U
  obtain ⟨EY, hEYr, hEYk⟩ := exists_basisMat Y
  obtain ⟨LY, hLY⟩ := exists_leftInv_mat hEYk
  have hXU : ∀ X ∈ Q, ∀ c', (X * EU) *ᵥ c' ∈ Y := fun X hX c' => by
    rw [← Matrix.mulVec_mulVec]; exact hcomp X hX _ (hEUr.le ⟨c', rfl⟩)
  have hfacY : ∀ X ∈ Q, EY * (LY * (X * EU)) = X * EU := by
    intro X hX
    have hr : LinearMap.range (X * EU).mulVecLin ≤ LinearMap.range EY.mulVecLin := by
      rw [hEYr]; rintro _ ⟨y, rfl⟩; exact hXU X hX y
    obtain ⟨M', hM'⟩ := exists_mul_eq_of_range_le hr
    rw [← hM', ← Matrix.mul_assoc LY EY M', hLY, Matrix.one_mul]
  set q12 : Q →ₗ[K] Matrix (Fin (finrank K Y)) (Fin (finrank K U)) K :=
    mulLeftLin LY ∘ₗ mulRightLin EU ∘ₗ Q.subtype with hq12
  set q21 : Q →ₗ[K] Matrix (Fin cY) (Fin c) K := mulLeftLin PmY ∘ₗ mulRightLin GC ∘ₗ Q.subtype
    with hq21
  have hq12_apply : ∀ X : Q, q12 X = LY * ((X : Matrix m n K) * EU) := fun X => rfl
  have hq21_apply : ∀ X : Q, q21 X = PmY * ((X : Matrix m n K) * GC) := fun X => rfl
  -- (i) `ncrk Q ≤ ncrk Q₁₂ + q`
  have h12 : ncrk Q ≤ ncrk (LinearMap.range q12) + c := by
    obtain ⟨U', Y', hc', hs'⟩ := exists_compression_eq_ncrk (LinearMap.range q12)
    have hcQ : IsCompression Q (U'.map EU.mulVecLin) (Y'.map EY.mulVecLin) := by
      intro X hX u hu
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hu
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hfacY X hX, ← Matrix.mulVec_mulVec]
      exact Submodule.mem_map_of_mem (hc' _ ⟨⟨X, hX⟩, rfl⟩ u' hu')
    have h1 := ncrk_le_of_compression hcQ
    have h2 := Submodule.finrank_map_le EY.mulVecLin Y'
    have h3 : finrank K ↥(U'.map EU.mulVecLin) = finrank K U' :=
      (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hEUk) U').finrank_eq.symm
    have h4 : finrank K U' ≤ finrank K U := (Submodule.finrank_le U').trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    rw [Fintype.card_fin] at hs'
    omega
  -- (ii) `ncrk Q ≤ p + ncrk Q₂₁`
  have h21 : ncrk Q ≤ finrank K Y + ncrk (LinearMap.range q21) := by
    obtain ⟨U'', Y'', hc'', hs''⟩ := exists_compression_eq_ncrk (LinearMap.range q21)
    have hcQ : IsCompression Q (U ⊔ U''.map GC.mulVecLin) (Y''.map GY.mulVecLin ⊔ Y) := by
      intro X hX v hv
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨u'', hu'', rfl⟩ := Submodule.mem_map.mp hy
      rw [Matrix.mulVecLin_apply]
      set w := X *ᵥ (GC *ᵥ u'') with hw
      have hPw : PmY *ᵥ w ∈ Y'' := by
        have := hc'' _ ⟨⟨X, hX⟩, rfl⟩ u'' hu''
        rwa [hq21_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
      rw [Matrix.mulVec_add]
      refine Submodule.mem_sup.mpr ⟨GY *ᵥ (PmY *ᵥ w), Submodule.mem_map_of_mem hPw,
        X *ᵥ u + (w - GY *ᵥ (PmY *ᵥ w)), Y.add_mem (hcomp X hX u hu) (hPmY' w), by abel⟩
    have h1 := ncrk_le_of_compression hcQ
    have hinf : U ⊓ U''.map GC.mulVecLin = ⊥ := by
      rw [inf_comm]
      exact eq_bot_iff.mpr (le_trans (inf_le_inf_right U LinearMap.map_le_range) hGCN.le)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq U (U''.map GC.mulVecLin)
    rw [hinf, finrank_bot, add_zero,
      ← (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hGCk) U'').finrank_eq] at h2
    have h3 := Submodule.finrank_add_le_finrank_add_finrank (Y''.map GY.mulVecLin) Y
    have h4 := Submodule.finrank_map_le GY.mulVecLin Y''
    have h5 : finrank K U'' ≤ c := (Submodule.finrank_le U'').trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    rw [Fintype.card_fin] at hs''
    omega
  -- (iii) `crk Q₁₂ + crk Q₂₁ ≤ 5`
  have hcsum : crk (LinearMap.range q12) + crk (LinearMap.range q21) ≤ 5 := by
    obtain ⟨A1, ⟨X1, rfl⟩, hX1⟩ := exists_rank_eq_crk (LinearMap.range q12)
    obtain ⟨A2, ⟨X2, rfl⟩, hX2⟩ := exists_rank_eq_crk (LinearMap.range q21)
    obtain ⟨X0, h01, h02⟩ := exists_common_generic q12 q21 X1 X2 le_rfl le_rfl
    have hblock : (q12 X0).rank + (q21 X0).rank ≤ (X0 : Matrix m n K).rank := by
      have hzero : PmY * ((X0 : Matrix m n K) * EU) = 0 := eq_zero_of_mulVec_eq_zero fun c' => by
        rw [← Matrix.mulVec_mulVec]; exact hYkill _ (hXU _ X0.2 c')
      have hM : Matrix.fromRows LY PmY * (X0 : Matrix m n K) * Matrix.fromCols EU GC =
          Matrix.fromBlocks (q12 X0) (LY * ((X0 : Matrix m n K) * GC)) 0 (q21 X0) := by
        rw [Matrix.mul_assoc, Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols, hq12_apply,
          hq21_apply, hzero]
      have h1 := rank_add_rank_le_block (q12 X0) (LY * ((X0 : Matrix m n K) * GC)) (q21 X0)
      rw [← hM] at h1
      exact h1.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
    have h3 := rank_le_crk X0.2
    omega
  -- `d_Q ≤ p + d_{Q₂₁}`
  have hdQ : dQ Q ≤ finrank K Y + dQ (LinearMap.range q21) := by
    have hle : imgSpan Q ≤ Y ⊔ (imgSpan (LinearMap.range q21)).map GY.mulVecLin := by
      show (⨆ A ∈ Q, LinearMap.range A.mulVecLin) ≤ _
      refine iSup₂_le fun X hX => ?_
      rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply]
      set w := X *ᵥ (GC *ᵥ (PmC *ᵥ x)) with hw
      have hPw : PmY *ᵥ w ∈ imgSpan (LinearMap.range q21) := by
        have := mulVec_mem_imgSpan (L := LinearMap.range q21) (A := q21 ⟨X, hX⟩) ⟨⟨X, hX⟩, rfl⟩
          (PmC *ᵥ x)
        rwa [hq21_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
      have hx : X *ᵥ x = (X *ᵥ (x - GC *ᵥ (PmC *ᵥ x)) + (w - GY *ᵥ (PmY *ᵥ w))) +
          GY *ᵥ (PmY *ᵥ w) := by
        rw [hw, Matrix.mulVec_sub]; abel
      rw [hx]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Y.add_mem (hcomp X hX _ (hPmC' x))
        (hPmY' w))) (Submodule.mem_sup_right (Submodule.mem_map_of_mem hPw))
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_le_finrank_add_finrank Y
      ((imgSpan (LinearMap.range q21)).map GY.mulVecLin)
    have h3 := Submodule.finrank_map_le GY.mulVecLin (imgSpan (LinearMap.range q21))
    unfold dQ
    omega
  -- the case analysis on `p = dim Y`
  obtain ⟨a1, a2, a4, a5⟩ := crk_ge_of_ncrk (LinearMap.range q12)
  obtain ⟨b1, b2, b4, b5⟩ := crk_ge_of_ncrk (LinearMap.range q21)
  have hp7 : finrank K Y + c = 7 := by omega
  rcases (by omega : finrank K Y = 0 ∨ finrank K Y = 6 ∨ finrank K Y = 3 ∨ finrank K Y = 7 ∨
      finrank K Y = 4 ∨ finrank K Y = 1 ∨ finrank K Y = 2 ∨ finrank K Y = 5)
    with h0 | h6 | h3 | h7 | h4 | h1 | h2 | h5
  · exact Or.inl h0
  · exact Or.inr (Or.inl h6)
  · exact Or.inr (Or.inr (Or.inl h3))
  · -- `(7, 0)`: `U` is everything, so all images lie in `Y`
    refine Or.inr (Or.inr (Or.inr ?_))
    have hU : U = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fintype_fun_eq_card]
      have := Submodule.finrank_le U
      rw [Module.finrank_fintype_fun_eq_card] at this
      omega)
    have hle : imgSpan Q ≤ Y := by
      show (⨆ A ∈ Q, LinearMap.range A.mulVecLin) ≤ _
      refine iSup₂_le fun X hX => ?_
      rintro _ ⟨x, rfl⟩
      exact hcomp X hX x (by rw [hU]; exact Submodule.mem_top)
    have := Submodule.finrank_mono hle
    unfold dQ
    omega
  · -- `(4, 3)`: `Q₂₁` has `crk 2`, `ncrk ≥ 3`
    refine Or.inr (Or.inr (Or.inr ?_))
    have hd3 := dQ_le_three (LinearMap.range q21) (by omega) (by omega)
    omega
  · -- `(1, 6)`: rank-4 rigidity for `Q₂₁`
    refine Or.inr (Or.inr (Or.inr ?_))
    have hn6 : ncrk (LinearMap.range q21) = 6 := le_antisymm
      ((ncrk_le_card_width _).trans_eq (by rw [Fintype.card_fin]; omega)) (by omega)
    have hc4 : crk (LinearMap.range q21) = 4 := le_antisymm (by omega) (b5 (by omega))
    have hd6 := (rank4_rigidity (LinearMap.range q21) hc4 hn6).1
    omega
  · -- `(2, 5)`: impossible
    exfalso
    omega
  · -- `(5, 2)`: impossible
    exfalso
    omega

/-- **Restriction to the complement of a common kernel** (note line 20). If every `X ∈ Q` kills `U`, then
`L = {X G_C}` (with `range G_C` a complement of `U`, `c = codim U` columns) has the same `crk`, at least the
same `d`, and every compression of `L` comes from a compression of `Q` with the same `Y` and the same
size. -/
theorem restrict_kernel {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Submodule K (Matrix m n K)) (U : Submodule K (n → K))
    (hU : ∀ X ∈ Q, ∀ u ∈ U, X *ᵥ u = 0) :
    ∃ (c : ℕ) (L : Submodule K (Matrix m (Fin c) K)), c = Fintype.card n - finrank K U ∧
      crk L = crk Q ∧ dQ Q ≤ dQ L ∧
      ∀ (U' : Submodule K (Fin c → K)) (Y' : Submodule K (m → K)), IsCompression L U' Y' →
        ∃ U'' : Submodule K (n → K), IsCompression Q U'' Y' ∧
          Fintype.card n - finrank K U'' = c - finrank K U' := by
  classical
  obtain ⟨c, GC, PmC, hcN, hGCk, -, hGCN, hPmC⟩ := exists_compl_mat (le_top : U ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hcN
  have hPmC' : ∀ v, v - GC *ᵥ (PmC *ᵥ v) ∈ U := fun v => hPmC v Submodule.mem_top
  have hfac : ∀ X ∈ Q, X = X * GC * PmC := fun X hX => eq_mul_mul_of_ker hPmC' (hU X hX)
  refine ⟨c, Q.map (mulRightLin GC), by omega, ?_, ?_, ?_⟩
  · apply le_antisymm
    · refine crk_le_of_forall ?_
      rintro _ ⟨X, hX, rfl⟩
      rw [mulRightLin_apply]
      exact (Matrix.rank_mul_le_left _ _).trans (rank_le_crk hX)
    · obtain ⟨X, hX, hXr⟩ := exists_rank_eq_crk Q
      have hmem : X * GC ∈ Q.map (mulRightLin GC) := Submodule.mem_map_of_mem (f := mulRightLin GC) hX
      have h1 : X.rank ≤ (X * GC).rank := by
        conv_lhs => rw [hfac X hX]
        exact Matrix.rank_mul_le_left _ _
      rw [← hXr]
      exact h1.trans (rank_le_crk hmem)
  · have hle : imgSpan Q ≤ imgSpan (Q.map (mulRightLin GC)) := by
      show (⨆ A ∈ Q, LinearMap.range A.mulVecLin) ≤ _
      refine iSup₂_le fun X hX => ?_
      rintro _ ⟨x, rfl⟩
      have hmem : X * GC ∈ Q.map (mulRightLin GC) :=
        Submodule.mem_map_of_mem (f := mulRightLin GC) hX
      have h1 := mulVec_mem_imgSpan hmem (PmC *ᵥ x)
      rw [Matrix.mulVec_mulVec, ← hfac X hX] at h1
      rw [Matrix.mulVecLin_apply]
      exact h1
    exact Submodule.finrank_mono hle
  · intro U' Y' hc'
    refine ⟨U ⊔ U'.map GC.mulVecLin, ?_, ?_⟩
    · intro X hX v hv
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hy
      have hmem : X * GC ∈ Q.map (mulRightLin GC) :=
        Submodule.mem_map_of_mem (f := mulRightLin GC) hX
      rw [Matrix.mulVec_add, hU X hX u hu, zero_add, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      exact hc' _ hmem u' hu'
    · have hinf : U ⊓ U'.map GC.mulVecLin = ⊥ := by
        rw [inf_comm]
        exact eq_bot_iff.mpr (le_trans (inf_le_inf_right U LinearMap.map_le_range) hGCN.le)
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq U (U'.map GC.mulVecLin)
      rw [hinf, finrank_bot, add_zero,
        ← (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hGCk) U').finrank_eq] at h2
      have h5 : finrank K U' ≤ c := (Submodule.finrank_le U').trans_eq
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
      omega

/-- **The seven-column core** (note lines 20–31): a space on `7` columns with `crk = 5`, all compressions of
size `≥ 7` and all compressions with `p ≥ 1` of size `≥ 8` has `d ≤ 9`. -/
theorem core7 [Infinite K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (hn : Fintype.card n = 7) (L : Submodule K (Matrix m n K)) (hc : crk L = 5)
    (hN : ∀ U Y, IsCompression L U Y → 7 ≤ finrank K Y + (Fintype.card n - finrank K U))
    (hNP : ∀ U Y, IsCompression L U Y → 1 ≤ finrank K Y →
      8 ≤ finrank K Y + (Fintype.card n - finrank K U)) : dQ L ≤ 9 := by
  classical
  obtain ⟨A, hAL, hAr⟩ := exists_rank_eq_crk L
  obtain ⟨P, P', R, R', hP, hP2, hR, hR2, hPAR⟩ := exists_normal_form A
  have hcardn : Fintype.card (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) = Fintype.card n := by
    have := A.rank_le_card_width
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hr5 : A.rank = 5 := hAr.trans hc
  rw [← dQ_transport hP hR L]
  -- compressions of the transported space pull back
  have hpull : ∀ U Y, IsCompression (transport P R L) U Y →
      IsCompression L (U.map R.mulVecLin) (Y.map P'.mulVecLin) ∧
        finrank K (U.map R.mulVecLin) = finrank K U ∧
        finrank K (Y.map P'.mulVecLin) = finrank K Y := by
    intro U Y hcU
    have h := comp_transport (P := P') hR2 hcU
    rw [transport_transport hP hR] at h
    exact ⟨h, finrank_map_mulVecLin hR2 U, finrank_map_mulVecLin hP2 Y⟩
  refine seven_normal_dQ hr5 (by rw [Fintype.card_fin, hn, hr5]) (mem_transport.mpr ⟨A, hAL, hPAR⟩)
    ((crk_transport hP hR L).trans hAr.symm).le ?_ ?_
  · intro U Y hcU
    obtain ⟨h1, h2, h3⟩ := hpull U Y hcU
    have := hN _ _ h1
    rw [h2, h3] at this
    rw [hcardn]
    exact this
  · intro U Y hcU hY
    obtain ⟨h1, h2, h3⟩ := hpull U Y hcU
    have := hNP _ _ h1 (by rw [h3]; exact hY)
    rw [h2, h3] at this
    rw [hcardn]
    exact this

/-- **Theorem 1.1(1), "in particular"** (note lines 16, 20–33): if `crk Q = 5`, `ncrk Q = 7` and `Q` has no
`(p, q)`-compression with `p + q = 7` and `p ≥ 1`, then `d_Q ≤ 9`. -/
theorem span_dichotomy_unique [Infinite K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (Q : Submodule K (Matrix m n K)) (hc : crk Q = 5) (hn : ncrk Q = 7)
    (hu : ∀ p q, 1 ≤ p → p + q = 7 → ¬ HasComp Q p q) : dQ Q ≤ 9 := by
  classical
  obtain ⟨U, Y, hcomp, hsize⟩ := exists_compression_eq_ncrk Q
  rw [hn] at hsize
  -- the minimal compression is a `(0, 7)`-compression
  have hY0 : finrank K Y = 0 := by
    by_contra h
    exact hu (finrank K Y) (Fintype.card n - finrank K U) (by omega) hsize ⟨U, Y, hcomp, rfl, rfl⟩
  have hY : Y = ⊥ := Submodule.finrank_eq_zero.mp hY0
  have hU : ∀ X ∈ Q, ∀ u ∈ U, X *ᵥ u = 0 := fun X hX u hu => by
    have := hcomp X hX u hu
    rwa [hY, Submodule.mem_bot] at this
  obtain ⟨c, L, hcq, hcrk, hdQ, hlift⟩ := restrict_kernel Q U hU
  refine hdQ.trans (core7 (by rw [Fintype.card_fin]; omega) L (hcrk.trans hc) ?_ ?_)
  · intro U' Y' hc'
    obtain ⟨U'', hc'', hs''⟩ := hlift U' Y' hc'
    have := ncrk_le_of_compression hc''
    rw [Fintype.card_fin]
    omega
  · intro U' Y' hc' hY'
    obtain ⟨U'', hc'', hs''⟩ := hlift U' Y' hc'
    have hle := ncrk_le_of_compression hc''
    rw [Fintype.card_fin]
    by_contra hlt
    exact hu (finrank K Y') (Fintype.card n - finrank K U'') hY' (by omega) ⟨U'', Y', hc'', rfl, rfl⟩

/-- **Theorem 1.1(1)** (Paper VI source note, line 11): `crk Q = 5`, `ncrk Q = 7` ⇒ `d_Q ≤ 9`, or a
`(6, 1)`-compression, or a `(3, 4)`-compression. -/
theorem span_dichotomy [Infinite K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (Q : Submodule K (Matrix m n K)) (hc : crk Q = 5) (hn : ncrk Q = 7) :
    dQ Q ≤ 9 ∨ HasComp Q 6 1 ∨ HasComp Q 3 4 := by
  by_cases hu : ∀ p q, 1 ≤ p → p + q = 7 → ¬ HasComp Q p q
  · exact Or.inl (span_dichotomy_unique Q hc hn hu)
  push Not at hu
  obtain ⟨p, q, hp, hpq, U, Y, hcomp, hY, hU⟩ := hu
  rcases comp_shapes Q hc hn U Y hcomp (by omega) with h0 | h6 | h3 | hd
  · omega
  · exact Or.inr (Or.inl ⟨U, Y, hcomp, h6, by omega⟩)
  · exact Or.inr (Or.inr ⟨U, Y, hcomp, h3, by omega⟩)
  · exact Or.inl (by omega)

/-- **Theorem 1.1(1), transposed** (note line 16): if `crk R = 5`, `ncrk R = 7` and `R` has no
`(p, q)`-compression with `p + q = 7` and `q ≥ 1`, then `d_R^row ≤ 9`. -/
theorem span_dichotomy_unique_row [Infinite K] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (R : Submodule K (Matrix m n K)) (hc : crk R = 5)
    (hn : ncrk R = 7) (hu : ∀ p q, 1 ≤ q → p + q = 7 → ¬ HasComp R p q) : dQrow R ≤ 9 := by
  show dQ (trSp R) ≤ 9
  refine span_dichotomy_unique (trSp R) (by rw [crk_trSp]; exact hc) (by rw [ncrk_trSp]; exact hn) ?_
  intro p q hp hpq h
  exact hu q p hp (by omega) (hasComp_of_trSp R h)

/-- **Theorem 1.1(1)** (note line 11) as the `Prop` `SpanDichotomy K`, for every infinite `K`. -/
theorem spanDichotomy_holds [Infinite K] : SpanDichotomy K :=
  fun _ _ _ _ _ _ Q hc hn => span_dichotomy Q hc hn

/-- **Theorem 1.1(1), "in particular"** (note line 16) as the `Prop` `SpanDichotomyUnique K`. -/
theorem spanDichotomyUnique_holds [Infinite K] : SpanDichotomyUnique K :=
  fun _ _ _ _ _ _ Q hc hn hu => span_dichotomy_unique Q hc hn hu

/-- **Theorem 1.1(1), transposed** (note line 16) as the `Prop` `SpanDichotomyUniqueRow K`. -/
theorem spanDichotomyUniqueRow_holds [Infinite K] : SpanDichotomyUniqueRow K :=
  fun _ _ _ _ _ _ R hc hn hu => span_dichotomy_unique_row R hc hn hu

/-- **Shapes of size-7 compressions** (proof of Theorem 1.1(1), note lines 35–41) as the `Prop` `SpanShapes K`. -/
theorem spanShapes_holds [Infinite K] : SpanShapes K := by
  intro m n _ _ _ _ Q hc hn p q hpq h
  obtain ⟨U, Y, hcomp, hY, hU⟩ := h
  rcases comp_shapes Q hc hn U Y hcomp (by omega) with h0 | h6 | h3 | hd
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr hd))

end PaperVI
