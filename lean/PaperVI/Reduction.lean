/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.CompIneq

/-!
# the proof of Theorem 1.2(1): `M(12) ≤ 20` and `M(13) ≤ 21`, reduced to the `q = 9` core

Paper VI, proof of Theorem 1.2(1). Suppose `crk L = r ∈ {12, 13}` and `ncrk L ≥ r + 9`. After the
normal form, `r_Q, r_R ≥ 6` (as `M(5) ≤ 7`), and up to transposition `r_Q = 6`. The uniqueness step (`uniq_min`) makes the
`(0, q)`-compression of `Q` unique (`q = ncrk Q ∈ {9, 10}`), and Lemma 3.1(1) (`univ_comp`) gives
`2 dim Q(X)U ≤ p + 1` for every compression `(U, Y)` of `Q`. Deleting the `b − r − q` zero columns and passing to
the normal form of `Q` (rank `6`) gives a normalised space on `6 + (q − 6)` columns with
* (H1) all compressions of size `≥ q`, (H2) those with `p ≥ 1` of size `≥ q + 1`,
* (H3) `2 dim X(U) ≤ dim Y + 1` for every compression `(U, Y)` and every `X`.
For `q = 10` this is impossible (`core_q10`: `ncrk Q' = 4` forces `crk R' ≤ 3`, and a compression of `R'` of size
`≤ 4` lifts to one of size `≤ 10` with `p ≥ 6`). The case `q = 9` is the named statement `Core9 K` (the cases
`r_{Q_Q} = 2, 3` of the paper's proof).

* `ncrk_le_20`, `ncrk_le_21`: `Base5 K → Core9 K → crk L = 12 → ncrk L ≤ 20` (resp. `13`, `21`).
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

variable {K : Type*} [Field K]

/-- **The `q = 9` core of the proof of Theorem 1.2(1)** (the cases `r_{Q_Q} = 2, 3` of the paper's proof; proved from `M(5) ≤ 7` in `PaperVI.Core9`). A
normalised space with
identity block of size `6` and `3` further columns, all compressions of size `≥ 9`, all compressions with `p ≥ 1` of
size `≥ 10`, and `2 dim X(U) ≤ dim Y + 1` for every compression `(U, Y)` and every member `X`, does not exist. -/
def Core9 (K : Type*) [Field K] : Prop :=
  ∀ (r b : ℕ) (m' : Type) [Fintype m'] [DecidableEq m']
    (L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ Fin b) K)), r = 6 → b = 3 →
    Matrix.fromBlocks 1 0 0 0 ∈ L → crk L ≤ r →
    (∀ U Y, IsCompression L U Y → 9 ≤ finrank K Y + (Fintype.card (Fin r ⊕ Fin b) - finrank K U)) →
    (∀ U Y, IsCompression L U Y → 1 ≤ finrank K Y →
      10 ≤ finrank K Y + (Fintype.card (Fin r ⊕ Fin b) - finrank K U)) →
    (∀ U Y, IsCompression L U Y → ∀ X ∈ L, 2 * finrank K (U.map X.mulVecLin) ≤ finrank K Y + 1) →
    False

/-- **The rank normal form with compressions pulled back**: `L` is transported to a normalised space `L'` with
identity block of size `crk L`; every compression of `L'` comes from a compression of `L` with the same dimensions, and
the images of `U` under members correspond. -/
theorem exists_normal_pull {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (L : Submodule K (Matrix m n K)) :
    ∃ (r : ℕ) (L' : Submodule K (Matrix (Fin r ⊕ Fin (Fintype.card m - r))
        (Fin r ⊕ Fin (Fintype.card n - r)) K)),
      r = crk L ∧ r ≤ Fintype.card n ∧ Matrix.fromBlocks 1 0 0 0 ∈ L' ∧ crk L' ≤ r ∧
      ∀ (U : Submodule K (Fin r ⊕ Fin (Fintype.card n - r) → K))
        (Y : Submodule K (Fin r ⊕ Fin (Fintype.card m - r) → K)), IsCompression L' U Y →
        ∃ (U'' : Submodule K (n → K)) (Y'' : Submodule K (m → K)), IsCompression L U'' Y'' ∧
          finrank K U'' = finrank K U ∧ finrank K Y'' = finrank K Y ∧
          ∀ X' ∈ L', ∃ X ∈ L, finrank K (U.map X'.mulVecLin) = finrank K (U''.map X.mulVecLin) := by
  classical
  obtain ⟨A, hAL, hAr⟩ := exists_rank_eq_crk L
  obtain ⟨P, P', R, R', hP, hP2, hR, hR2, hPAR⟩ := exists_normal_form A
  refine ⟨A.rank, transport P R L, hAr, A.rank_le_card_width, mem_transport.mpr ⟨A, hAL, hPAR⟩,
    ((crk_transport hP hR L).trans hAr.symm).le, ?_⟩
  intro U Y hcU
  have h := comp_transport (P := P') hR2 hcU
  rw [transport_transport hP hR] at h
  refine ⟨U.map R.mulVecLin, Y.map P'.mulVecLin, h, finrank_map_mulVecLin hR2 U,
    finrank_map_mulVecLin hP2 Y, ?_⟩
  intro X' hX'
  obtain ⟨B, hB, rfl⟩ := mem_transport.mp hX'
  refine ⟨B, hB, ?_⟩
  have e : U.map (P * B * R).mulVecLin = ((U.map R.mulVecLin).map B.mulVecLin).map P.mulVecLin := by
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, Submodule.map_comp, Submodule.map_comp]
  rw [e]
  have hinj : Function.Injective P.mulVecLin := by
    intro x y hxy
    have := congrArg (fun v => P' *ᵥ v) hxy
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP] using this
  exact ((Submodule.equivMapOfInjective _ hinj _).finrank_eq).symm

/-- `restrict_kernel` with the column map recorded: if `Q` kills `U`, then `Q₀ = {X G_C}` (with `range G_C` a
complement of `U`) has the same `crk`, and a compression `(U', Y')` of `Q₀` comes from the compression
`(U ⊔ G_C U', Y')` of `Q`, of the same size, with `(U ⊔ G_C U').map X = U'.map (X G_C)`. -/
theorem restrict_kernel' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Submodule K (Matrix m n K)) (U : Submodule K (n → K))
    (hU : ∀ X ∈ Q, ∀ u ∈ U, X *ᵥ u = 0) :
    ∃ (c : ℕ) (GC : Matrix n (Fin c) K), c = Fintype.card n - finrank K U ∧
      crk (Q.map (mulRightLin GC)) = crk Q ∧
      ∀ (U' : Submodule K (Fin c → K)) (Y' : Submodule K (m → K)),
        IsCompression (Q.map (mulRightLin GC)) U' Y' →
        ∃ U'' : Submodule K (n → K), IsCompression Q U'' Y' ∧
          Fintype.card n - finrank K U'' = c - finrank K U' ∧
          ∀ X ∈ Q, U''.map X.mulVecLin = U'.map (X * GC).mulVecLin := by
  classical
  obtain ⟨c, GC, PmC, hcN, hGCk, -, hGCN, hPmC⟩ := exists_compl_mat (le_top : U ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hcN
  have hPmC' : ∀ v, v - GC *ᵥ (PmC *ᵥ v) ∈ U := fun v => hPmC v Submodule.mem_top
  have hfac : ∀ X ∈ Q, X = X * GC * PmC := fun X hX => eq_mul_mul_of_ker hPmC' (hU X hX)
  refine ⟨c, GC, by omega, ?_, ?_⟩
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
  · intro U' Y' hc'
    refine ⟨U ⊔ U'.map GC.mulVecLin, ?_, ?_, ?_⟩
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
    · intro X hX
      have h0 : U.map X.mulVecLin = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨u, hu, rfl⟩
        exact (Submodule.mem_bot K).mpr (hU X hX u hu)
      rw [Submodule.map_sup, h0, bot_sup_eq, ← Submodule.map_comp, ← Matrix.mulVecLin_mul]

section Normal

variable [Infinite K]

/-- `q = 10` is impossible: a normalised space with identity block `6`, `4` further columns, all compressions of size
`≥ 10` and those with `p ≥ 1` of size `≥ 11`, does not exist. -/
theorem core_q10 {r b : ℕ} {m' : Type} [Fintype m'] [DecidableEq m'] (hr : r = 6)
    {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ Fin b) K)} (hA : Matrix.fromBlocks 1 0 0 0 ∈ L)
    (hcrk : crk L ≤ r)
    (hN : ∀ U Y, IsCompression L U Y → 10 ≤ finrank K Y + (Fintype.card (Fin r ⊕ Fin b) - finrank K U))
    (hNP : ∀ U Y, IsCompression L U Y → 1 ≤ finrank K Y →
      11 ≤ finrank K Y + (Fintype.card (Fin r ⊕ Fin b) - finrank K U)) : False := by
  classical
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA hcrk hB).1
  have hn : 10 ≤ ncrk L := by
    obtain ⟨U, Y, hc, hs⟩ := exists_compression_eq_ncrk L
    have := hN U Y hc
    omega
  have hQn := ncrk_le_add_ncrk_blkQ hS
  have hsum := crk_blkQ_add_crk_blkR hA hcrk
  obtain ⟨-, -, a4, -⟩ := crk_ge_of_ncrk (L.map blkQ)
  have hQ3 : 3 ≤ crk (L.map blkQ) := a4 (by omega)
  have hR4 : ncrk (L.map blkR) ≤ 4 := by
    have h1 := ncrk_le_fpc (L.map blkR)
    have h2 : fpc (crk (L.map blkR)) ≤ fpc 3 := fpc_mono (by omega)
    rw [fpc_three] at h2
    omega
  obtain ⟨U1, Y1, hc1, hs1⟩ := exists_compression_eq_ncrk (L.map blkR)
  have hc' : IsCompression L (sumSub U1 ⊤) (sumSub ⊤ Y1) := by
    intro B hB u hu
    rw [mem_sumSub] at hu ⊢
    have hB' : B = Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks B).symm
    rw [hB', Matrix.fromBlocks_mulVec, hS B hB, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, add_zero]
    exact ⟨Submodule.mem_top, hc1 _ (Submodule.mem_map_of_mem hB) _ hu.1⟩
  have h := hNP _ _ hc' (by
    rw [finrank_sumSub, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega)
  have hU1 : finrank K U1 ≤ r := (Submodule.finrank_le U1).trans_eq
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  rw [finrank_sumSub, finrank_sumSub, finrank_top, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin] at h
  rw [Fintype.card_fin] at hs1
  omega

variable {r : ℕ} {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']

/-- The normalised case `crk Q = 6` of the proof of Theorem 1.2(1), given `M(5) ≤ 7` and `Core9`. -/
theorem m12_core (h5 : Base5 K) (hcore : Core9 K) (hr : r ≤ 13)
    {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)} (hA : Matrix.fromBlocks 1 0 0 0 ∈ L)
    (hcrk : crk L ≤ r) (hn : r + 9 ≤ ncrk L) (hQc : crk (L.map blkQ) = 6) : False := by
  classical
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA hcrk hB).1
  have hQn : 9 ≤ ncrk (L.map blkQ) := by
    have := ncrk_le_add_ncrk_blkQ hS
    omega
  have hRn : 9 ≤ ncrk (L.map blkR) := by
    have := ncrk_le_add_ncrk_blkR hS
    omega
  have hR6 : 6 ≤ crk (L.map blkR) := six_le_crk_of_ncrk h5 _ hRn
  have hmin : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)),
      9 ≤ ncrk M → 6 ≤ crk M := fun p q _ _ M h => six_le_crk_of_ncrk h5 M h
  have hN : ∀ (U : Submodule K (Fin r ⊕ n' → K)) (Y : Submodule K (Fin r ⊕ m' → K)),
      (∀ X : L, ∀ u ∈ U, Matrix.fromBlocks ((PaperIV.blkP ∘ₗ L.subtype) X) ((blkQ ∘ₗ L.subtype) X)
        ((blkR ∘ₗ L.subtype) X) 0 *ᵥ u ∈ Y) →
        r + 9 ≤ finrank K Y + (Fintype.card (Fin r ⊕ n') - finrank K U) := fun U Y hUY =>
    hn.trans (ncrk_le_of_compression (isCompression_of_blocks hS U Y hUY))
  have hRQ : ∀ X : L, (blkR ∘ₗ L.subtype) X * (blkQ ∘ₗ L.subtype) X = 0 :=
    fun X => (block_core hA hcrk X.2).2
  have hRPQ : ∀ X : L, (blkR ∘ₗ L.subtype) X * (PaperIV.blkP ∘ₗ L.subtype) X *
      (blkQ ∘ₗ L.subtype) X = 0 := fun X => block_core_RPQ hA hcrk X.2
  -- uniqueness of `(0, q)`
  have huniq : ∀ (U : Submodule K (n' → K)) (Y : Submodule K (Fin r → K)),
      IsCompression (L.map blkQ) U Y → 1 ≤ finrank K Y →
        ncrk (L.map blkQ) + 1 ≤ finrank K Y + (Fintype.card n' - finrank K U) := by
    intro U Y hc hp
    have h := uniq_min (PaperIV.blkP ∘ₗ L.subtype) (blkQ ∘ₗ L.subtype) (blkR ∘ₗ L.subtype)
      (Fintype.card_fin r) hr hRQ hRPQ hN h5 (by rw [range_blk_comp]; exact hQn)
      (by rw [range_blk_comp]; exact hQc) (by rw [range_blk_comp]; exact hR6) U Y
      (by rw [range_blk_comp]; exact hc) hp
    rwa [range_blk_comp] at h
  -- (H3) for `Q` (Lemma 3.1(1))
  have hH3 : ∀ (U : Submodule K (n' → K)) (Y : Submodule K (Fin r → K)),
      IsCompression (L.map blkQ) U Y → ∀ X ∈ L.map blkQ,
        2 * finrank K (U.map X.mulVecLin) ≤ finrank K Y + 1 := by
    intro U Y hc X hX
    obtain ⟨B, hB, rfl⟩ := hX
    have h := univ_comp (PaperIV.blkP ∘ₗ L.subtype) (blkQ ∘ₗ L.subtype) (blkR ∘ₗ L.subtype)
      (Fintype.card_fin r) hRQ hRPQ hN hmin U Y
      (fun Z u hu => hc _ (Submodule.mem_map_of_mem Z.2) u hu) ⟨B, hB⟩
    rw [range_blk_comp] at h
    have e : (blkQ ∘ₗ L.subtype) ⟨B, hB⟩ = blkQ B := rfl
    rw [e] at h
    omega
  -- the minimal compression is `(0, q)`: `Q` kills `U₀`
  have hq10 : ncrk (L.map blkQ) ≤ 10 := (ncrk_bounds h5 (L.map blkQ)).2.2.2.2.2.2 hQc.le
  obtain ⟨U0, Y0, hc0, hs0⟩ := exists_compression_eq_ncrk (L.map blkQ)
  have hY0 : finrank K Y0 = 0 := by
    by_contra h
    have := huniq U0 Y0 hc0 (by omega)
    omega
  have hY0b : Y0 = ⊥ := Submodule.finrank_eq_zero.mp hY0
  have hU0 : ∀ X ∈ L.map blkQ, ∀ u ∈ U0, X *ᵥ u = 0 := fun X hX u hu => by
    have := hc0 X hX u hu
    rwa [hY0b, Submodule.mem_bot] at this
  -- delete the zero columns
  obtain ⟨c, GC, hcq, hcrk0, hlift0⟩ := restrict_kernel' (L.map blkQ) U0 hU0
  have hc : c = ncrk (L.map blkQ) := by omega
  have H1 : ∀ U' Y', IsCompression ((L.map blkQ).map (mulRightLin GC)) U' Y' →
      c ≤ finrank K Y' + (Fintype.card (Fin c) - finrank K U') := by
    intro U' Y' hc'
    obtain ⟨U'', hc'', hs'', -⟩ := hlift0 U' Y' hc'
    have := ncrk_le_of_compression hc''
    rw [Fintype.card_fin]
    omega
  have H2 : ∀ U' Y', IsCompression ((L.map blkQ).map (mulRightLin GC)) U' Y' → 1 ≤ finrank K Y' →
      c + 1 ≤ finrank K Y' + (Fintype.card (Fin c) - finrank K U') := by
    intro U' Y' hc' hp
    obtain ⟨U'', hc'', hs'', -⟩ := hlift0 U' Y' hc'
    have := huniq U'' Y' hc'' hp
    rw [Fintype.card_fin]
    omega
  have H3 : ∀ U' Y', IsCompression ((L.map blkQ).map (mulRightLin GC)) U' Y' →
      ∀ X' ∈ (L.map blkQ).map (mulRightLin GC), 2 * finrank K (U'.map X'.mulVecLin) ≤ finrank K Y' + 1 := by
    intro U' Y' hc' X' hX'
    obtain ⟨X, hX, rfl⟩ := hX'
    obtain ⟨U'', hc'', -, hmap⟩ := hlift0 U' Y' hc'
    have h := hH3 U'' Y' hc'' X hX
    rw [hmap X hX] at h
    exact h
  -- the normal form of `Q₀` (rank `6`)
  obtain ⟨r1, Q1, hr1, hr1le, hA1, hcrk1, hpull⟩ := exists_normal_pull ((L.map blkQ).map (mulRightLin GC))
  rw [hcrk0, hQc] at hr1
  rw [Fintype.card_fin] at hr1le
  have hcard : Fintype.card (Fin r1 ⊕ Fin (Fintype.card (Fin c) - r1)) = c := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have H1' : ∀ U Y, IsCompression Q1 U Y →
      c ≤ finrank K Y + (Fintype.card (Fin r1 ⊕ Fin (Fintype.card (Fin c) - r1)) - finrank K U) := by
    intro U Y hcU
    obtain ⟨U'', Y'', hc'', hU'', hY'', -⟩ := hpull U Y hcU
    have := H1 U'' Y'' hc''
    rw [hcard]
    rw [Fintype.card_fin] at this
    omega
  have H2' : ∀ U Y, IsCompression Q1 U Y → 1 ≤ finrank K Y →
      c + 1 ≤ finrank K Y + (Fintype.card (Fin r1 ⊕ Fin (Fintype.card (Fin c) - r1)) - finrank K U) := by
    intro U Y hcU hp
    obtain ⟨U'', Y'', hc'', hU'', hY'', -⟩ := hpull U Y hcU
    have := H2 U'' Y'' hc'' (by omega)
    rw [hcard]
    rw [Fintype.card_fin] at this
    omega
  have H3' : ∀ U Y, IsCompression Q1 U Y → ∀ X ∈ Q1,
      2 * finrank K (U.map X.mulVecLin) ≤ finrank K Y + 1 := by
    intro U Y hcU X hX
    obtain ⟨U'', Y'', hc'', hU'', hY'', hX''⟩ := hpull U Y hcU
    obtain ⟨X0, hX0, he⟩ := hX'' X hX
    have := H3 U'' Y'' hc'' X0 hX0
    omega
  rcases (by omega : c = 9 ∨ c = 10) with h9 | h10
  · refine hcore r1 (Fintype.card (Fin c) - r1) (Fin (Fintype.card (Fin r) - r1)) Q1 hr1
      (by rw [Fintype.card_fin]; omega) hA1 hcrk1 (fun U Y hcU => ?_) (fun U Y hcU hp => ?_) H3'
    · have := H1' U Y hcU
      omega
    · have := H2' U Y hcU hp
      omega
  · refine core_q10 hr1 hA1 hcrk1 (fun U Y hcU => ?_)
      (fun U Y hcU hp => ?_)
    · have := H1' U Y hcU
      omega
    · have := H2' U Y hcU hp
      omega

/-- A normalised space with `r ≤ 13` and `ncrk ≥ r + 9` does not exist (given `M(5) ≤ 7` and `Core9`). -/
theorem m12_normal (h5 : Base5 K) (hcore : Core9 K) (hr : r ≤ 13)
    {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)} (hA : Matrix.fromBlocks 1 0 0 0 ∈ L)
    (hcrk : crk L ≤ r) (hn : r + 9 ≤ ncrk L) : False := by
  classical
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA hcrk hB).1
  have hQ6 : 6 ≤ crk (L.map blkQ) :=
    six_le_crk_of_ncrk h5 _ (by have := ncrk_le_add_ncrk_blkQ hS; omega)
  have hR6 : 6 ≤ crk (L.map blkR) :=
    six_le_crk_of_ncrk h5 _ (by have := ncrk_le_add_ncrk_blkR hS; omega)
  have hsum := crk_blkQ_add_crk_blkR hA hcrk
  rcases (by omega : crk (L.map blkQ) = 6 ∨ crk (L.map blkR) = 6) with hQc | hRc
  · exact m12_core h5 hcore hr hA hcrk hn hQc
  · have hA' : Matrix.fromBlocks 1 0 0 0 ∈ trSp L := by
      rw [mem_trSp, fromBlocks_one_transpose]
      exact hA
    have hcrk' : crk (trSp L) ≤ r := by rw [crk_trSp]; exact hcrk
    have hn' : r + 9 ≤ ncrk (trSp L) := by rw [ncrk_trSp]; exact hn
    exact m12_core h5 hcore hr hA' hcrk' hn' (by rw [trSp_map_blkQ, crk_trSp]; exact hRc)

end Normal

/-- Spaces with `crk L = r ≤ 13` have `ncrk L ≤ r + 8`, given `M(5) ≤ 7` and `Core9`. -/
theorem ncrk_le_add_eight [Infinite K] (h5 : Base5 K) (hcore : Core9 K) {m n : Type*} [Fintype m]
    [Fintype n] (L : Submodule K (Matrix m n K)) {r : ℕ} (hr : r ≤ 13) (hc : crk L = r) :
    ncrk L ≤ r + 8 := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨A, hAL, hAr⟩ := exists_rank_eq_crk L
  obtain ⟨P, P', Q, Q', hP, hP2, hQ, hQ2, hPAQ⟩ := exists_normal_form A
  have hcardn : Fintype.card (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) = Fintype.card n := by
    have := A.rank_le_card_width
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hncrk : ncrk (transport P Q L) = ncrk L := ncrk_transport hP hP2 hQ hQ2 hcardn L
  have hcrkT : crk (transport P Q L) ≤ A.rank := ((crk_transport hP hQ L).trans hAr.symm).le
  have hA0 : Matrix.fromBlocks 1 0 0 0 ∈ transport P Q L := mem_transport.mpr ⟨A, hAL, hPAQ⟩
  have hrA : A.rank = r := hAr.trans hc
  exact m12_normal h5 hcore (by omega) hA0 hcrkT (by omega)

/-- **`M(12) ≤ 20`** (Theorem 1.2(1)), over every infinite field, given `M(5) ≤ 7` and `Core9`. -/
theorem ncrk_le_20 [Infinite K] (h5 : Base5 K) (hcore : Core9 K) {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) (h12 : crk L = 12) : ncrk L ≤ 20 :=
  ncrk_le_add_eight h5 hcore L (by norm_num) h12

/-- **`M(13) ≤ 21`** (Theorem 1.2(1)), over every infinite field, given `M(5) ≤ 7` and `Core9`. -/
theorem ncrk_le_21 [Infinite K] (h5 : Base5 K) (hcore : Core9 K) {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) (h13 : crk L = 13) : ncrk L ≤ 21 :=
  ncrk_le_add_eight h5 hcore L (by norm_num) h13

end PaperVI
