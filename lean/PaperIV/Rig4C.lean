/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4B
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Rank-4 rigidity, part 3: the six-column case when `R` has a `(1, 1)`-compression

`six_caseB3` (`main.tex` line 417, Type `(1, 1)`, cf. [Tom26c, Lemma 3.4(3)]). Suppose `R(X) U₁ ⊆ Y₁` with
`dim U₁ = 3` and `dim Y₁ = 1`, and `d_R ≥ 3`. Then:
* `R̄ = R mod Y₁` is nonzero and kills `U₁`, so it has rank 1. Generically `im Q(X) ⊆ U₁`, hence always.
* The `Y₁`-row `r₅(X)` of `R(X)|_{U₁}` and the row `p₁(X) = φ P(X)|_{U₁}` (with `ker φ = U₁`) both
  annihilate `Q₂(X) = Q(X)` in `U₁`-coordinates, generically.
* So the `2 × 3` space `{[r₅; p₁]}` has `crk ≤ 1` and therefore a compression `(U', Y')` of size `≤ 1`.
* `(U' × K², U₁ × 0 + W Y')` is then a compression of the whole space of size `≤ 5`.

This replaces the paper's case analysis on the gcd of the `2 × 2` minors of `Q₂`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K]

/-- Stacking two linear families of matrices. -/
def fromRowsLin {P : Type*} [AddCommGroup P] [Module K P] {r₁ r₂ c : Type*}
    (f : P →ₗ[K] Matrix r₁ c K) (g : P →ₗ[K] Matrix r₂ c K) : P →ₗ[K] Matrix (r₁ ⊕ r₂) c K where
  toFun X := Matrix.fromRows (f X) (g X)
  map_add' X Y := by ext (i | i) j <;> simp [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  map_smul' a X := by ext (i | i) j <;> simp [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]

lemma fromRowsLin_apply {P : Type*} [AddCommGroup P] [Module K P] {r₁ r₂ c : Type*}
    (f : P →ₗ[K] Matrix r₁ c K) (g : P →ₗ[K] Matrix r₂ c K) (X : P) :
    fromRowsLin f g X = Matrix.fromRows (f X) (g X) := rfl

/-- Projections onto a complement: `Pm` kills exactly `N`. -/
lemma pm_kill {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℕ} {N : Submodule K (ι → K)}
    {G : Matrix ι (Fin c) K} {Pm : Matrix (Fin c) ι K} (hGk : LinearMap.ker G.mulVecLin = ⊥)
    (hGN : LinearMap.range G.mulVecLin ⊓ N = ⊥) (hPm : ∀ v, v - G *ᵥ (Pm *ᵥ v) ∈ N) :
    ∀ w ∈ N, Pm *ᵥ w = 0 := by
  intro w hw
  have h2 : G *ᵥ (Pm *ᵥ w) ∈ LinearMap.range G.mulVecLin ⊓ N :=
    ⟨⟨_, rfl⟩, by have := N.sub_mem hw (hPm w); simpa using this⟩
  rw [hGN, Submodule.mem_bot] at h2
  have : Pm *ᵥ w ∈ LinearMap.ker G.mulVecLin := h2
  rwa [hGk, Submodule.mem_bot] at this

section Six

variable [Infinite K] {P : Type*} [AddCommGroup P] [Module K P] {ι m' n' : Type} [Fintype ι]
  [Fintype m'] [Fintype n'] [DecidableEq ι] [DecidableEq m'] [DecidableEq n']

/-- **Type `(1, 1)`** (`main.tex` line 417): a `(1, 1)`-compression of `R` with `d_R ≥ 3` yields a
compression of the whole space of size `≤ 5`. -/
theorem six_caseB3 (pf : P →ₗ[K] Matrix ι ι K) (qf : P →ₗ[K] Matrix ι n' K)
    (rf : P →ₗ[K] Matrix m' ι K) (hι : Fintype.card ι = 4) (hn' : Fintype.card n' = 2)
    (hRQ : ∀ X, rf X * qf X = 0) (hRPQ : ∀ X, rf X * pf X * qf X = 0)
    (hQc : crk (LinearMap.range qf) = 2)
    (hN : ∀ (U : Submodule K (ι ⊕ n' → K)) (Y : Submodule K (ι ⊕ m' → K)),
      (∀ X, ∀ u ∈ U, Matrix.fromBlocks (pf X) (qf X) (rf X) 0 *ᵥ u ∈ Y) →
        6 ≤ finrank K Y + (Fintype.card (ι ⊕ n') - finrank K U))
    (hd : 3 ≤ dQ (LinearMap.range rf))
    (U₁ : Submodule K (ι → K)) (Y₁ : Submodule K (m' → K)) (hU₁ : finrank K U₁ = 3)
    (hY₁ : finrank K Y₁ = 1) (hUY : ∀ X, ∀ u ∈ U₁, rf X *ᵥ u ∈ Y₁) : False := by
  classical
  -- `Pm₁` with kernel `U₁`
  obtain ⟨c₁, G₁, Pm₁, hc₁, hG₁k, -, hG₁N, hPm₁⟩ := exists_compl_mat (le_top : U₁ ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, hι, hU₁] at hc₁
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
  -- `R̄ ≠ 0`
  have hX3 : ∃ X₃, 1 ≤ (rb X₃).rank := by
    by_contra hall
    have h0 : ∀ X, rb X = 0 := fun X => eq_zero_of_rank_eq_zero (by
      by_contra h; exact hall ⟨X, by omega⟩)
    have hle : imgSpan (LinearMap.range rf) ≤ Y₁ := by
      show (⨆ A ∈ LinearMap.range rf, LinearMap.range A.mulVecLin) ≤ _
      refine iSup₂_le fun A hA => ?_
      obtain ⟨X, rfl⟩ := hA
      rintro _ ⟨x, rfl⟩
      apply hkerY
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hrb_apply, h0 X, Matrix.zero_mulVec]
    have := Submodule.finrank_mono hle
    unfold dQ at hd
    omega
  obtain ⟨X₃, hX₃⟩ := hX3
  -- generically, a row-rank-1 `R̄` forces `φ M = 0` whenever `R̄ M = 0`
  have hgen : ∀ X {s : Type} [Fintype s] (M : Matrix ι s K), 1 ≤ (rb X).rank →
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
      refine rank_le_of_generic (mulLeftLin Pm₁ ∘ₗ qf) rb X₃ hX₃ (fun X hX => ?_) X
      have := hgen X (qf X) hX (by rw [hrb_apply, Matrix.mul_assoc, hRQ X, Matrix.mul_zero])
      show (Pm₁ * qf X).rank ≤ 0
      rw [this, Matrix.rank_zero]
    exact eq_zero_of_rank_eq_zero (Nat.le_zero.mp hr)
  have hQU : ∀ X y, qf X *ᵥ y ∈ U₁ := fun X y =>
    hker₁ _ (by rw [Matrix.mulVec_mulVec, hPQ X, Matrix.zero_mulVec])
  -- `φ P(X) Q(X) = 0` when `R̄(X) ≠ 0`
  have hPPQ : ∀ X, 1 ≤ (rb X).rank → Pm₁ * (pf X * qf X) = 0 := fun X hX =>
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
  have hq2_apply : ∀ X, q2 X = LU * qf X := fun X => rfl
  have hq2fac : ∀ X, EU * q2 X = qf X := fun X => hfacU (qf X) (hQU X)
  set r5 : P →ₗ[K] Matrix (Fin (finrank K Y₁)) (Fin (finrank K U₁)) K :=
    mulLeftLin LY ∘ₗ mulRightLin EU ∘ₗ rf with hr5
  have hr5_apply : ∀ X, r5 X = LY * (rf X * EU) := fun X => rfl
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
  have hp1q : ∀ X, 1 ≤ (rb X).rank → p1 X * q2 X = 0 := by
    intro X hX
    rw [hp1_apply, Matrix.mul_assoc, Matrix.mul_assoc, hq2fac X]
    exact hPPQ X hX
  -- the stacked `2 × 3` family has `crk ≤ 1`
  set M := fromRowsLin r5 p1 with hM
  obtain ⟨Q0, ⟨X₂, rfl⟩, hX₂⟩ := exists_rank_eq_crk (LinearMap.range qf)
  have hX₂' : 2 ≤ (q2 X₂).rank := by
    have h1 : (qf X₂).rank ≤ (q2 X₂).rank := by
      rw [← hq2fac X₂]; exact Matrix.rank_mul_le_right _ _
    rw [hX₂, hQc] at h1
    exact h1
  obtain ⟨X₀, hX₀2, hX₀1⟩ := exists_common_generic q2 rb X₂ X₃ hX₂' hX₃
  have hMr : ∀ X, (M X).rank ≤ 1 := by
    intro X
    refine rank_le_of_generic₂ M q2 rb X₀ hX₀2 hX₀1 (fun X h2 h1 => ?_) X
    have h0 : M X * q2 X = 0 := by
      rw [hM, fromRowsLin_apply, Matrix.fromRows_mul, hr5q X, hp1q X h1, Matrix.fromRows_zero]
    have := rank_add_rank_le_of_mul_eq_zero h0
    rw [Fintype.card_fin] at this
    omega
  have hMn : ncrk (LinearMap.range M) ≤ 1 := by
    refine ncrk_le_one_of_crk_le_one _ (crk_le_of_forall ?_)
    rintro _ ⟨X, rfl⟩
    exact hMr X
  obtain ⟨U', Y', hcM, hsizeM⟩ := exists_compression_eq_ncrk (LinearMap.range M)
  -- the lifted compression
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
      · simp)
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
  rw [Fintype.card_fin] at hsizeM
  rw [Fintype.card_sum, hι, hn', h2] at hcomp
  omega

end Six

end PaperIV
