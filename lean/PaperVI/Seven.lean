/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.GenCases

/-!
# Theorem 1.1(1): the seven-column core

The core of the proof of Theorem 1.1(1) (Paper VI source note, lines 20–33): a normalised space
`X = [[P, Q], [R, 0]]` with an identity block of size `5`, two further columns, all compressions of size
`≥ 7` and all compressions with `p ≥ 1` of size `≥ 8` has `d_R ≤ 4`, hence `d ≤ 9`.

* `comp_quot`: for a compression `(U, Y)` of a space `Q`, the quotient family `Q̄ = Q mod Y` restricted to a
  complement of `U` satisfies `ncrk Q ≤ p + ncrk Q̄`, `d_Q ≤ p + d_{Q̄}`, and if `Q̄` reaches full column rank
  then some `X ∈ Q` has `X v ∈ Y ⇒ v ∈ U`.
* `gen_caseB3`: the subcases of Paper VI, Section 2, `(p_R, q_R)` with `p_R, q_R ≥ 1` (note lines 29–31), for `R̄` reaching full
  column rank. Generically `im Q(X) ⊆ U₁`; the stacked family `M = [R|_{U₁} mod-free rows; φ P|_{U₁}]` kills
  `Q(X)` in `U₁`-coordinates, so `crk M ≤ dim U₁ − 2`. A compression of `M` of size `s` lifts to one of the
  whole space of size `≤ r + s` with `p ≥ dim U₁`. When `dim U₁ = 4` and `ncrk M = 3`, `rank2_structure` gives a
  common kernel vector of `M`, hence of `R`, and `gen_caseA` applies.
  This replaces the source's use of the full `Alt₃` normal form and the `W ∈ GL₃` identity (note line 31) by
  `rank2_structure` (a proved consequence of the rank-2 classification, Tensor-Rank Paper II).
* `seven_col_dQ`, `seven_normal_dQ`: the case analysis of note lines 23–31.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

variable {K : Type*} [Field K]

/-- **Quotient by a compression.** For a compression `(U, Y)` of `Q`, with `C = range G_C` a complement of
`U` and `Pm_Y` killing `Y`, the family `Q̄(X) = Pm_Y X G_C` (`c = codim U` columns) satisfies
`ncrk Q ≤ dim Y + ncrk Q̄` and `d_Q ≤ dim Y + d_{Q̄}`; and if `crk Q̄ ≥ c` then some `X ∈ Q` has
`X v ∈ Y ⇒ v ∈ U`. (The first two are steps (ii) and the `d_Q` bound of `PaperIV.rig_col`.) -/
theorem comp_quot {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Q : Submodule K (Matrix m n K)) (U : Submodule K (n → K)) (Y : Submodule K (m → K))
    (hcomp : IsCompression Q U Y) :
    ∃ (c cY : ℕ) (q21 : Q →ₗ[K] Matrix (Fin cY) (Fin c) K), c = Fintype.card n - finrank K U ∧
      ncrk Q ≤ finrank K Y + ncrk (LinearMap.range q21) ∧
      dQ Q ≤ finrank K Y + dQ (LinearMap.range q21) ∧
      (c ≤ crk (LinearMap.range q21) → ∃ X ∈ Q, ∀ v, X *ᵥ v ∈ Y → v ∈ U) := by
  classical
  obtain ⟨c, GC, PmC, hcN, hGCk, -, hGCN, hPmC⟩ := exists_compl_mat (le_top : U ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hcN
  have hPmC' : ∀ v, v - GC *ᵥ (PmC *ᵥ v) ∈ U := fun v => hPmC v Submodule.mem_top
  obtain ⟨cY, GY, PmY, -, hGYk, -, hGYN, hPmY⟩ := exists_compl_mat (le_top : Y ≤ ⊤)
  have hPmY' : ∀ w, w - GY *ᵥ (PmY *ᵥ w) ∈ Y := fun w => hPmY w Submodule.mem_top
  have hYkill := pm_kill hGYk hGYN hPmY'
  set q21 : Q →ₗ[K] Matrix (Fin cY) (Fin c) K := mulLeftLin PmY ∘ₗ mulRightLin GC ∘ₗ Q.subtype
    with hq21
  have hq21_apply : ∀ X : Q, q21 X = PmY * ((X : Matrix m n K) * GC) := fun X => rfl
  refine ⟨c, cY, q21, by omega, ?_, ?_, ?_⟩
  · -- `ncrk Q ≤ p + ncrk Q̄`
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
  · -- `d_Q ≤ p + d_{Q̄}`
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
  · -- full column rank of `Q̄` somewhere
    intro hc
    obtain ⟨A, ⟨X0, rfl⟩, hA⟩ := exists_rank_eq_crk (LinearMap.range q21)
    refine ⟨X0, X0.2, fun v hv => ?_⟩
    have hinj : LinearMap.ker (q21 X0).mulVecLin = ⊥ := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (q21 X0).mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
      have h2 : (q21 X0).rank = finrank K (LinearMap.range (q21 X0).mulVecLin) := rfl
      exact Submodule.finrank_eq_zero.mp (by omega)
    set w := PmC *ᵥ v with hw
    have hXw : (X0 : Matrix m n K) *ᵥ (GC *ᵥ w) ∈ Y := by
      have h1 := hcomp _ X0.2 _ (hPmC' v)
      rw [Matrix.mulVec_sub] at h1
      have h2 := Y.sub_mem hv h1
      rwa [sub_sub_cancel] at h2
    have hw0 : w = 0 := by
      have h3 : w ∈ LinearMap.ker (q21 X0).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hq21_apply, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
        exact hYkill _ hXw
      rwa [hinj, Submodule.mem_bot] at h3
    have h4 := hPmC' v
    rwa [← hw, hw0, Matrix.mulVec_zero, sub_zero] at h4

section Gen

variable [Infinite K] {P : Type*} [AddCommGroup P] [Module K P] {ι m' n' : Type} [Fintype ι]
  [Fintype m'] [Fintype n'] [DecidableEq ι] [DecidableEq m'] [DecidableEq n']

/-- **Type `(p_R, q_R)` with `p_R, q_R ≥ 1`, general size** (Paper VI source note, lines 29–31; generalising
`PaperIV.six_caseB3`). Let `R(X) U₁ ⊆ Y₁`, with `R̄ = R mod Y₁` injective modulo `U₁` at some `X₃`. Then
generically `im Q(X) ⊆ U₁`, and the stacked family `M` (rows of `R|_{U₁}` in `Y₁`-coordinates and
`φ P|_{U₁}`, `ker φ = U₁`) kills `Q(X)` in `U₁`-coordinates, so `crk M ≤ dim U₁ − 2`. A compression of `M`
of size `s` lifts to a compression of the whole space with `p ≥ dim U₁` and size `≤ r + s`. If
`dim U₁ ≤ 4`, `r + dim U₁ − 2 < T` and `R` has no common kernel vector, this is impossible: for
`dim U₁ = 4` and `ncrk M = 3`, `rank2_structure` gives a common kernel vector of `M`, hence of `R`. -/
theorem gen_caseB3 (pf : P →ₗ[K] Matrix ι ι K) (qf : P →ₗ[K] Matrix ι n' K)
    (rf : P →ₗ[K] Matrix m' ι K) {r T : ℕ} (hι : Fintype.card ι = r) (hn' : Fintype.card n' = 2)
    (hRQ : ∀ X, rf X * qf X = 0) (hRPQ : ∀ X, rf X * pf X * qf X = 0)
    (X₂ : P) (hX₂' : 2 ≤ (qf X₂).rank)
    (hN : ∀ (U : Submodule K (ι ⊕ n' → K)) (Y : Submodule K (ι ⊕ m' → K)),
      (∀ X, ∀ u ∈ U, Matrix.fromBlocks (pf X) (qf X) (rf X) 0 *ᵥ u ∈ Y) → 1 ≤ finrank K Y →
        T ≤ finrank K Y + (Fintype.card (ι ⊕ n') - finrank K U))
    (U₁ : Submodule K (ι → K)) (Y₁ : Submodule K (m' → K)) (hUY : ∀ X, ∀ u ∈ U₁, rf X *ᵥ u ∈ Y₁)
    (X₃ : P) (hX₃ : ∀ v, rf X₃ *ᵥ v ∈ Y₁ → v ∈ U₁)
    (hu4 : finrank K U₁ ≤ 4) (hT : r + (finrank K U₁ - 2) < T)
    (hker : ∀ e : ι → K, e ≠ 0 → (∀ X, rf X *ᵥ e = 0) → False) : False := by
  classical
  -- `Pm₁` with kernel `U₁`
  obtain ⟨c₁, G₁, Pm₁, hc₁, hG₁k, -, hG₁N, hPm₁⟩ := exists_compl_mat (le_top : U₁ ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, hι] at hc₁
  have hPm₁' : ∀ v, v - G₁ *ᵥ (Pm₁ *ᵥ v) ∈ U₁ := fun v => hPm₁ v Submodule.mem_top
  have hker₁ : ∀ v, Pm₁ *ᵥ v = 0 → v ∈ U₁ := fun v h => by simpa [h] using hPm₁' v
  -- `PmY` killing `Y₁`
  obtain ⟨cY, GY, PmY, -, hGYk, -, hGYN, hPmY⟩ := exists_compl_mat (le_top : Y₁ ≤ ⊤)
  have hPmY' : ∀ w, w - GY *ᵥ (PmY *ᵥ w) ∈ Y₁ := fun w => hPmY w Submodule.mem_top
  have hkerY : ∀ w, PmY *ᵥ w = 0 → w ∈ Y₁ := fun w h => by simpa [h] using hPmY' w
  have hYkill := pm_kill hGYk hGYN hPmY'
  -- `R̄ = PmY R` kills `U₁`
  set rb : P →ₗ[K] Matrix (Fin cY) ι K := mulLeftLin PmY ∘ₗ rf with hrb
  have hrb_apply : ∀ X, rb X = PmY * rf X := fun X => rfl
  have hrbU : ∀ X, ∀ u ∈ U₁, rb X *ᵥ u = 0 := fun X u hu => by
    rw [hrb_apply, ← Matrix.mulVec_mulVec]; exact hYkill _ (hUY X u hu)
  have hrbfac : ∀ X, rb X = rb X * G₁ * Pm₁ := fun X => eq_mul_mul_of_ker hPm₁' (hrbU X)
  have hrbG : ∀ X, (rb X).rank ≤ (rb X * G₁).rank := fun X => by
    conv_lhs => rw [hrbfac X]
    exact Matrix.rank_mul_le_left _ _
  -- `R̄(X₃)` has rank `c₁`
  have hX₃r : c₁ ≤ (rb X₃).rank := by
    have hinj : LinearMap.ker (rb X₃ * G₁).mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hrb_apply, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec] at hw
      have h1 := hX₃ (G₁ *ᵥ w) (by rw [Matrix.mulVec_mulVec]; exact hkerY _ hw)
      have h2 : G₁ *ᵥ w ∈ LinearMap.range G₁.mulVecLin ⊓ U₁ := ⟨⟨w, rfl⟩, h1⟩
      rw [hG₁N, Submodule.mem_bot] at h2
      have h3 : w ∈ LinearMap.ker G₁.mulVecLin := h2
      rwa [hG₁k] at h3
    have h1 := LinearMap.finrank_range_add_finrank_ker (rb X₃ * G₁).mulVecLin
    rw [hinj, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    have h2 : (rb X₃ * G₁).rank ≤ (rb X₃).rank := Matrix.rank_mul_le_left _ _
    have h3 : (rb X₃ * G₁).rank = finrank K (LinearMap.range (rb X₃ * G₁).mulVecLin) := rfl
    omega
  -- generically, `R̄ M = 0` forces `φ M = 0`
  have hgen : ∀ X {s : Type} [Fintype s] (M : Matrix ι s K), c₁ ≤ (rb X).rank →
      rb X * M = 0 → Pm₁ * M = 0 := by
    intro X s _ M hX hM
    have h0 : (rb X * G₁) * (Pm₁ * M) = 0 := by rw [← Matrix.mul_assoc, ← hrbfac X, hM]
    have h1 := rank_add_rank_le_of_mul_eq_zero h0
    rw [Fintype.card_fin] at h1
    have h2 := hrbG X
    exact eq_zero_of_rank_eq_zero (by omega)
  -- `im Q(X) ⊆ U₁`
  have hPQ : ∀ X, Pm₁ * qf X = 0 := by
    intro X
    have hr : ((mulLeftLin Pm₁ ∘ₗ qf) X).rank ≤ 0 := by
      refine rank_le_of_generic (mulLeftLin Pm₁ ∘ₗ qf) rb X₃ hX₃r (fun X hX => ?_) X
      have := hgen X (qf X) hX (by rw [hrb_apply, Matrix.mul_assoc, hRQ X, Matrix.mul_zero])
      show (Pm₁ * qf X).rank ≤ 0
      rw [this, Matrix.rank_zero]
    exact eq_zero_of_rank_eq_zero (Nat.le_zero.mp hr)
  have hQU : ∀ X y, qf X *ᵥ y ∈ U₁ := fun X y =>
    hker₁ _ (by rw [Matrix.mulVec_mulVec, hPQ X, Matrix.zero_mulVec])
  -- `φ P(X) Q(X) = 0` generically
  have hPPQ : ∀ X, c₁ ≤ (rb X).rank → Pm₁ * (pf X * qf X) = 0 := fun X hX =>
    hgen X (pf X * qf X) hX (by
      rw [hrb_apply, Matrix.mul_assoc, ← Matrix.mul_assoc (rf X), hRPQ X, Matrix.mul_zero])
  -- coordinates on `U₁` and `Y₁`
  obtain ⟨EU, hEUr, hEUk⟩ := exists_basisMat U₁
  obtain ⟨LU, hLU⟩ := exists_leftInv_mat hEUk
  obtain ⟨EY, hEYr, hEYk⟩ := exists_basisMat Y₁
  obtain ⟨LY, hLY⟩ := exists_leftInv_mat hEYk
  have hfacU : ∀ {s : Type} [Fintype s] [DecidableEq s] (M : Matrix ι s K),
      (∀ y, M *ᵥ y ∈ U₁) → EU * (LU * M) = M := by
    intro s _ _ M hM
    have hr : LinearMap.range M.mulVecLin ≤ LinearMap.range EU.mulVecLin := by
      rw [hEUr]; rintro _ ⟨y, rfl⟩; exact hM y
    obtain ⟨M', hM'⟩ := exists_mul_eq_of_range_le hr
    rw [← hM', ← Matrix.mul_assoc LU EU M', hLU, Matrix.one_mul]
  have hfacY : ∀ {s : Type} [Fintype s] [DecidableEq s] (M : Matrix m' s K),
      (∀ y, M *ᵥ y ∈ Y₁) → EY * (LY * M) = M := by
    intro s _ _ M hM
    have hr : LinearMap.range M.mulVecLin ≤ LinearMap.range EY.mulVecLin := by
      rw [hEYr]; rintro _ ⟨y, rfl⟩; exact hM y
    obtain ⟨M', hM'⟩ := exists_mul_eq_of_range_le hr
    rw [← hM', ← Matrix.mul_assoc LY EY M', hLY, Matrix.one_mul]
  set q2 : P →ₗ[K] Matrix (Fin (finrank K U₁)) n' K := mulLeftLin LU ∘ₗ qf with hq2
  have hq2fac : ∀ X, EU * q2 X = qf X := fun X => hfacU (qf X) (hQU X)
  set r5 : P →ₗ[K] Matrix (Fin (finrank K Y₁)) (Fin (finrank K U₁)) K :=
    mulLeftLin LY ∘ₗ mulRightLin EU ∘ₗ rf with hr5
  have hr5fac : ∀ X, EY * r5 X = rf X * EU := fun X =>
    hfacY (rf X * EU) (fun y => by rw [← Matrix.mulVec_mulVec]; exact hUY X _ (hEUr.le ⟨y, rfl⟩))
  set p1 : P →ₗ[K] Matrix (Fin c₁) (Fin (finrank K U₁)) K :=
    mulLeftLin Pm₁ ∘ₗ mulRightLin EU ∘ₗ pf with hp1
  have hp1_apply : ∀ X, p1 X = Pm₁ * (pf X * EU) := fun X => rfl
  -- `r₅ Q₂ = 0` always, `p₁ Q₂ = 0` generically
  have hr5q : ∀ X, r5 X * q2 X = 0 := by
    intro X
    have h1 : EY * (r5 X * q2 X) = 0 := by
      rw [← Matrix.mul_assoc, hr5fac X, Matrix.mul_assoc, hq2fac X, hRQ X]
    have h2 : LY * (EY * (r5 X * q2 X)) = r5 X * q2 X := by
      rw [← Matrix.mul_assoc, hLY, Matrix.one_mul]
    rw [← h2, h1, Matrix.mul_zero]
  have hp1q : ∀ X, c₁ ≤ (rb X).rank → p1 X * q2 X = 0 := by
    intro X hX
    rw [hp1_apply, Matrix.mul_assoc, Matrix.mul_assoc, hq2fac X]
    exact hPPQ X hX
  -- the stacked family has `crk ≤ dim U₁ − 2`
  set M := fromRowsLin r5 p1 with hM
  have hX₂'' : 2 ≤ (q2 X₂).rank := by
    have h1 : (qf X₂).rank ≤ (q2 X₂).rank := by
      rw [← hq2fac X₂]; exact Matrix.rank_mul_le_right _ _
    omega
  have hu2 : 2 ≤ finrank K U₁ :=
    hX₂''.trans ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin _))
  obtain ⟨X₀, hX₀2, hX₀1⟩ := exists_common_generic q2 rb X₂ X₃ hX₂'' hX₃r
  have hMr : ∀ X, (M X).rank ≤ finrank K U₁ - 2 := by
    intro X
    refine rank_le_of_generic₂ M q2 rb X₀ hX₀2 hX₀1 (fun X h2 h1 => ?_) X
    have h0 : M X * q2 X = 0 := by
      rw [hM, fromRowsLin_apply, Matrix.fromRows_mul, hr5q X, hp1q X h1, Matrix.fromRows_zero]
    have := rank_add_rank_le_of_mul_eq_zero h0
    rw [Fintype.card_fin] at this
    omega
  have hMc : crk (LinearMap.range M) ≤ finrank K U₁ - 2 :=
    crk_le_of_forall (by rintro _ ⟨X, rfl⟩; exact hMr X)
  -- every compression of `M` lifts
  have hlift : ∀ (U' : Submodule K (Fin (finrank K U₁) → K))
      (Y' : Submodule K (Fin (finrank K Y₁) ⊕ Fin c₁ → K)), IsCompression (LinearMap.range M) U' Y' →
      T ≤ r + (finrank K Y' + (finrank K U₁ - finrank K U')) := by
    intro U' Y' hcM
    set W : Matrix (ι ⊕ m') (Fin (finrank K Y₁) ⊕ Fin c₁) K := Matrix.fromBlocks 0 G₁ EY 0 with hW
    have hcomp := hN (sumSub (U'.map EU.mulVecLin) ⊤) (sumSub U₁ ⊥ ⊔ Y'.map W.mulVecLin) (by
      intro X u hu
      rw [mem_sumSub] at hu
      obtain ⟨u', hu', hu'e⟩ := Submodule.mem_map.mp hu.1
      rw [Matrix.mulVecLin_apply] at hu'e
      set t := pf X *ᵥ (u ∘ Sum.inl) + qf X *ᵥ (u ∘ Sum.inr) with ht
      have hPt : Pm₁ *ᵥ t = p1 X *ᵥ u' := by
        rw [ht, Matrix.mulVec_add, Matrix.mulVec_mulVec _ Pm₁ (qf X), hPQ X, Matrix.zero_mulVec,
          add_zero, ← hu'e, hp1_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hbot : rf X *ᵥ (u ∘ Sum.inl) = EY *ᵥ (r5 X *ᵥ u') := by
        rw [← hu'e, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hr5fac X]
      refine Submodule.mem_sup.mpr ⟨Sum.elim (t - G₁ *ᵥ (Pm₁ *ᵥ t)) 0, ?_,
        W *ᵥ (M X *ᵥ u'), Submodule.mem_map_of_mem (hcM _ ⟨X, rfl⟩ u' hu'), ?_⟩
      · rw [mem_sumSub, Sum.elim_comp_inl, Sum.elim_comp_inr]
        exact ⟨hPm₁' t, Submodule.zero_mem _⟩
      · rw [hW, hM, fromRowsLin_apply, Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec,
          Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, ← hPt, ← hbot]
        ext (i | i)
        · simp [ht]
        · simp) (by
      have h0 := Submodule.finrank_mono
        (le_sup_left : sumSub U₁ ⊥ ≤ sumSub U₁ ⊥ ⊔ Y'.map W.mulVecLin)
      rw [finrank_sumSub, finrank_bot, add_zero] at h0
      omega)
    have h1 : finrank K ↥(sumSub U₁ ⊥ ⊔ Y'.map W.mulVecLin) ≤ finrank K U₁ + finrank K Y' := by
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
      rw [finrank_sumSub, finrank_bot, add_zero]
      exact Nat.add_le_add_left (Submodule.finrank_map_le _ _) _
    have h2 : finrank K ↥(sumSub (U'.map EU.mulVecLin) (⊤ : Submodule K (n' → K))) =
        finrank K U' + 2 := by
      rw [finrank_sumSub, finrank_top, Module.finrank_fintype_fun_eq_card, hn',
        (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hEUk) U').finrank_eq]
    have h3 : finrank K U' ≤ finrank K U₁ := (Submodule.finrank_le U').trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    rw [Fintype.card_sum, hι, hn', h2] at hcomp
    omega
  obtain ⟨U', Y', hcM, hsizeM⟩ := exists_compression_eq_ncrk (LinearMap.range M)
  have hT' := hlift U' Y' hcM
  rw [Fintype.card_fin] at hsizeM
  by_cases hk : ncrk (LinearMap.range M) ≤ finrank K U₁ - 2
  · omega
  -- `dim U₁ = 4` and `crk M ≤ 2 < ncrk M`: a common kernel vector
  have hu1 : finrank K U₁ = 4 := by
    by_contra hne
    rcases Nat.lt_or_ge (crk (LinearMap.range M)) 1 with h0 | h1
    · have := ncrk_eq_zero_of_crk_eq_zero (L := LinearMap.range M) (by omega)
      omega
    · have := ncrk_le_one_of_crk_le_one (LinearMap.range M) (by omega)
      omega
  obtain ⟨-, hz, -⟩ := rank2_structure (LinearMap.range M) (by omega) (by omega)
  obtain ⟨z, hz0, hzk⟩ := hz (by rw [Fintype.card_fin]; omega)
  refine hker (EU *ᵥ z) ?_ ?_
  · intro h
    have h' : z ∈ LinearMap.ker EU.mulVecLin := h
    rw [hEUk, Submodule.mem_bot] at h'
    exact hz0 h'
  · intro X
    have h1 := hzk _ ⟨X, rfl⟩
    rw [hM, fromRowsLin_apply, Matrix.fromRows_mulVec] at h1
    have h2 : r5 X *ᵥ z = 0 := by
      funext i
      have := congrFun h1 (Sum.inl i)
      simpa using this
    rw [Matrix.mulVec_mulVec, ← hr5fac X, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]

/-- **Theorem 1.1(1), seven-column core** (Paper VI source note, lines 22–31). In the normalised setting with
`r = 5` and two further columns, if `crk Q = 2`, `crk R ≤ 3`, every compression of the whole space has size
`≥ 7` and every compression with `p ≥ 1` has size `≥ 8`, then `d_R ≤ 4`. -/
theorem seven_col_dQ (pf : P →ₗ[K] Matrix ι ι K) (qf : P →ₗ[K] Matrix ι n' K)
    (rf : P →ₗ[K] Matrix m' ι K) (hι : Fintype.card ι = 5) (hn' : Fintype.card n' = 2)
    (hRQ : ∀ X, rf X * qf X = 0) (hRPQ : ∀ X, rf X * pf X * qf X = 0)
    (hQc : crk (LinearMap.range qf) = 2) (hRc : crk (LinearMap.range rf) ≤ 3)
    (hN : ∀ (U : Submodule K (ι ⊕ n' → K)) (Y : Submodule K (ι ⊕ m' → K)),
      (∀ X, ∀ u ∈ U, Matrix.fromBlocks (pf X) (qf X) (rf X) 0 *ᵥ u ∈ Y) →
        7 ≤ finrank K Y + (Fintype.card (ι ⊕ n') - finrank K U))
    (hNP : ∀ (U : Submodule K (ι ⊕ n' → K)) (Y : Submodule K (ι ⊕ m' → K)),
      (∀ X, ∀ u ∈ U, Matrix.fromBlocks (pf X) (qf X) (rf X) 0 *ᵥ u ∈ Y) → 1 ≤ finrank K Y →
        8 ≤ finrank K Y + (Fintype.card (ι ⊕ n') - finrank K U)) :
    dQ (LinearMap.range rf) ≤ 4 := by
  classical
  by_contra hd
  rw [not_le] at hd
  -- every compression of `R` lifts, with `p ≥ 5` (note line 24)
  have hlift : ∀ (U₁ : Submodule K (ι → K)) (Y₁ : Submodule K (m' → K)),
      IsCompression (LinearMap.range rf) U₁ Y₁ → 3 ≤ finrank K Y₁ + (5 - finrank K U₁) := by
    intro U₁ Y₁ hc
    have h := hNP (sumSub U₁ ⊤) (sumSub ⊤ Y₁) (by
      intro X u hu
      rw [mem_sumSub] at hu ⊢
      rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
      refine ⟨Submodule.mem_top, ?_⟩
      rw [Matrix.zero_mulVec, add_zero]
      exact hc _ ⟨X, rfl⟩ _ hu.1) (by
        simp only [finrank_sumSub, finrank_top, Module.finrank_fintype_fun_eq_card, hι]
        omega)
    simp only [finrank_sumSub, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      hι, hn'] at h
    omega
  have hRn3 : 3 ≤ ncrk (LinearMap.range rf) := by
    obtain ⟨U₁, Y₁, hc, hs⟩ := exists_compression_eq_ncrk (LinearMap.range rf)
    have := hlift U₁ Y₁ hc
    rw [hι] at hs
    omega
  have hRn4 : ncrk (LinearMap.range rf) ≤ 4 :=
    (ncrk_le_fpc _).trans ((fpc_mono hRc).trans_eq fpc_three)
  obtain ⟨-, a2, -, -⟩ := crk_ge_of_ncrk (LinearMap.range rf)
  have hRc2 : 2 ≤ crk (LinearMap.range rf) := a2 (by omega)
  -- `crk R = 2` (note line 24)
  rcases (by omega : crk (LinearMap.range rf) = 2 ∨ crk (LinearMap.range rf) = 3) with hc2 | hc3
  · have := dQ_le_three (LinearMap.range rf) hc2.le (by omega)
    omega
  -- `crk R = 3` (note lines 25–31)
  obtain ⟨R0, ⟨X₁, rfl⟩, hX₁⟩ := exists_rank_eq_crk (LinearMap.range rf)
  obtain ⟨Q0, ⟨X₂, rfl⟩, hX₂⟩ := exists_rank_eq_crk (LinearMap.range qf)
  have hX₁' : 3 ≤ (rf X₁).rank := le_of_eq (by rw [hX₁, hc3])
  have hX₂' : 2 ≤ (qf X₂).rank := le_of_eq (by rw [hX₂, hQc])
  -- a common kernel vector of `R` is impossible
  have hker : ∀ e : ι → K, e ≠ 0 → (∀ X, rf X *ᵥ e = 0) → False := fun e he hek =>
    gen_caseA pf qf rf (T := 7) hι hn' hRQ hRPQ X₁ (by omega) X₂ hX₂' e he hek hN (by omega)
  obtain ⟨U₁, Y₁, hc, hsize⟩ := exists_compression_eq_ncrk (LinearMap.range rf)
  rw [hι] at hsize
  have hU₁le : finrank K U₁ ≤ 5 := (Submodule.finrank_le U₁).trans_eq
    (by rw [Module.finrank_fintype_fun_eq_card, hι])
  have hUY : ∀ X, ∀ u ∈ U₁, rf X *ᵥ u ∈ Y₁ := fun X u hu => hc _ ⟨X, rfl⟩ u hu
  -- `q_R = 0`
  by_cases hq0 : finrank K U₁ = 5
  · have hU : U₁ = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fintype_fun_eq_card, hι]; omega)
    have hle : imgSpan (LinearMap.range rf) ≤ Y₁ := by
      show (⨆ A ∈ LinearMap.range rf, LinearMap.range A.mulVecLin) ≤ _
      refine iSup₂_le fun A hA => ?_
      rintro _ ⟨x, rfl⟩
      exact hc A hA x (by rw [hU]; exact Submodule.mem_top)
    have := Submodule.finrank_mono hle
    unfold dQ at hd
    omega
  -- `p_R = 0`: `(0, 3)` and `(0, 4)`
  by_cases hp0 : finrank K Y₁ = 0
  · have hY : Y₁ = ⊥ := Submodule.finrank_eq_zero.mp hp0
    have hZk : ∀ X, ∀ z ∈ U₁, rf X *ᵥ z = 0 := fun X z hz => by
      have := hUY X z hz
      rwa [hY, Submodule.mem_bot] at this
    rcases (by omega : finrank K U₁ = 2 ∨ finrank K U₁ = 1) with h2 | h1
    · exact gen_caseB2 pf qf rf (z := 2) (T := 7) hι hRQ hRPQ X₁ (by omega) X₂ hX₂' hN (by omega)
        U₁ h2 hZk
    · have hne : U₁ ≠ ⊥ := by
        intro h
        rw [h, finrank_bot] at h1
        omega
      obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact hker e he0 (fun X => hZk X e he)
  -- `p_R, q_R ≥ 1`: the quotient `R̄`
  obtain ⟨c, cY, q21, hcq, hn21, hd21, hinj⟩ := comp_quot (LinearMap.range rf) U₁ Y₁ hc
  rw [hι] at hcq
  have hc21 : crk (LinearMap.range q21) ≤ c := crk_le_of_forall (fun A _ =>
    (Matrix.rank_le_card_width A).trans_eq (Fintype.card_fin c))
  by_cases hcr : c ≤ crk (LinearMap.range q21)
  · obtain ⟨A, ⟨X₃, rfl⟩, hX₃⟩ := hinj hcr
    exact gen_caseB3 pf qf rf (T := 8) hι hn' hRQ hRPQ X₂ hX₂' hNP U₁ Y₁ hUY X₃ hX₃ (by omega)
      (by omega) hker
  -- `crk R̄ < c`: only `(1, 3)` with `crk R̄ = 2`, `ncrk R̄ = 3` survives, and then `d_R ≤ 1 + 3`
  obtain ⟨b1, b2, -, -⟩ := crk_ge_of_ncrk (LinearMap.range q21)
  rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3) with h1 | h2 | h3
  · omega
  · omega
  · have := dQ_le_three (LinearMap.range q21) (by omega) (by omega)
    omega

end Gen

section Normal

variable [Infinite K] {r : ℕ} {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m']
  [DecidableEq n']

/-- **Theorem 1.1(1), normalised form** (Paper VI source note, line 22). A normalised space with `r = 5`, two further
columns, all compressions of size `≥ 7` and all compressions with `p ≥ 1` of size `≥ 8` has `d ≤ 9`. -/
theorem seven_normal_dQ (hr : r = 5) (hn' : Fintype.card n' = 2)
    {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)} (hA : Matrix.fromBlocks 1 0 0 0 ∈ L)
    (hcrk : crk L ≤ r)
    (hN : ∀ U Y, IsCompression L U Y →
      7 ≤ finrank K Y + (Fintype.card (Fin r ⊕ n') - finrank K U))
    (hNP : ∀ U Y, IsCompression L U Y → 1 ≤ finrank K Y →
      8 ≤ finrank K Y + (Fintype.card (Fin r ⊕ n') - finrank K U)) : dQ L ≤ 9 := by
  classical
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA hcrk hB).1
  have hn : 7 ≤ ncrk L := by
    obtain ⟨U, Y, hc, hs⟩ := exists_compression_eq_ncrk L
    have := hN U Y hc
    omega
  have hQn := ncrk_le_add_ncrk_blkQ hS
  have hsum := crk_blkQ_add_crk_blkR hA hcrk
  have hQle : ncrk (L.map blkQ) ≤ 2 := (ncrk_le_card_width _).trans_eq hn'
  have hQc2 : crk (L.map blkQ) ≤ 2 := crk_le_of_forall fun A _ =>
    (Matrix.rank_le_card_width A).trans_eq hn'
  have hQc : crk (L.map blkQ) = 2 := by
    refine le_antisymm hQc2 ?_
    by_contra h
    have := ncrk_le_one_of_crk_le_one (L.map blkQ) (by omega)
    omega
  have hconv : ∀ (U : Submodule K (Fin r ⊕ n' → K)) (Y : Submodule K (Fin r ⊕ m' → K)),
      (∀ X : L, ∀ u ∈ U, Matrix.fromBlocks ((PaperIV.blkP ∘ₗ L.subtype) X) ((blkQ ∘ₗ L.subtype) X)
        ((blkR ∘ₗ L.subtype) X) 0 *ᵥ u ∈ Y) → IsCompression L U Y := by
    intro U Y hUY B hB u hu
    have := hUY ⟨B, hB⟩ u hu
    have hB' : Matrix.fromBlocks (PaperIV.blkP B) (blkQ B) (blkR B) 0 = B := by
      rw [← hS B hB]; exact Matrix.fromBlocks_toBlocks B
    simpa [hB'] using this
  have hdR : dQ (L.map blkR) ≤ 4 := by
    have key := seven_col_dQ (PaperIV.blkP ∘ₗ L.subtype) (blkQ ∘ₗ L.subtype) (blkR ∘ₗ L.subtype)
      (by rw [Fintype.card_fin, hr]) hn' (fun X => (block_core hA hcrk X.2).2)
      (fun X => block_core_RPQ hA hcrk X.2)
      (by rw [range_blk_comp]; exact hQc) (by rw [range_blk_comp]; omega)
      (fun U Y hUY => hN U Y (hconv U Y hUY)) (fun U Y hUY hY => hNP U Y (hconv U Y hUY) hY)
    rwa [range_blk_comp] at key
  have := dQ_le_normal hS
  omega

end Normal

end PaperVI
