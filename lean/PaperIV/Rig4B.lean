/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4A

/-!
# Rank-4 rigidity, part 2: the six-column case when `R` has a 2-dimensional common kernel

Setting (`main.tex` line 414): a normalised space of `(4 + ·) × (4 + 2)` matrices
`X = [[P(X), Q(X)], [R(X), 0]]` with `R Q = 0`, `R P Q = 0`, `crk Q = crk R = 2`, and no compression of
size `≤ 5`. `six_caseB2` treats the case where `R` has a common kernel `Z` of dimension 2 (Type `(0, 2)`).
Then `im Q(X) ⊆ Z` and `P(X) Z ⊆ Z` for every `X` (genericity), so `(Z × K², Z × 0)` is a compression of
size 4. Contradiction.
-/

open scoped BigOperators Matrix
open Module TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K]

/-- If `A` kills `N` and `v − G (Pm v) ∈ N` for every `v`, then `A = A G Pm`. -/
lemma eq_mul_mul_of_ker {m' ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℕ}
    {N : Submodule K (ι → K)} {G : Matrix ι (Fin c) K} {Pm : Matrix (Fin c) ι K}
    (hPm : ∀ v, v - G *ᵥ (Pm *ᵥ v) ∈ N) {A : Matrix m' ι K} (hA : ∀ n ∈ N, A *ᵥ n = 0) :
    A = A * G * Pm := by
  have h : A - A * G * Pm = 0 := eq_zero_of_mulVec_eq_zero fun v => by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub,
      hA _ (hPm v)]
  exact sub_eq_zero.mp h

section Six

variable [Infinite K] {P : Type*} [AddCommGroup P] [Module K P] {ι m' n' : Type} [Fintype ι]
  [Fintype m'] [Fintype n'] [DecidableEq ι] [DecidableEq m'] [DecidableEq n']

omit [DecidableEq m'] in
/-- **Type `(0, 2)`** (`main.tex` line 417): if `R` has a 2-dimensional common kernel, there is a
compression of size 4. -/
theorem six_caseB2 (pf : P →ₗ[K] Matrix ι ι K) (qf : P →ₗ[K] Matrix ι n' K)
    (rf : P →ₗ[K] Matrix m' ι K) (hι : Fintype.card ι = 4) (hn' : Fintype.card n' = 2)
    (hRQ : ∀ X, rf X * qf X = 0) (hRPQ : ∀ X, rf X * pf X * qf X = 0)
    (hQc : crk (LinearMap.range qf) = 2) (hRc : crk (LinearMap.range rf) = 2)
    (hN : ∀ (U : Submodule K (ι ⊕ n' → K)) (Y : Submodule K (ι ⊕ m' → K)),
      (∀ X, ∀ u ∈ U, Matrix.fromBlocks (pf X) (qf X) (rf X) 0 *ᵥ u ∈ Y) →
        6 ≤ finrank K Y + (Fintype.card (ι ⊕ n') - finrank K U))
    (Z : Submodule K (ι → K)) (hZ2 : finrank K Z = 2) (hZk : ∀ X, ∀ z ∈ Z, rf X *ᵥ z = 0) :
    False := by
  classical
  obtain ⟨c, G, Pm, hcN, hGk, -, hGN, hPm⟩ := exists_compl_mat (le_top : Z ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, hι, hZ2] at hcN
  have hc2 : c = 2 := by omega
  have hPm' : ∀ v, v - G *ᵥ (Pm *ᵥ v) ∈ Z := fun v => hPm v Submodule.mem_top
  have hRfac : ∀ X, rf X = rf X * G * Pm := fun X => eq_mul_mul_of_ker hPm' (hZk X)
  obtain ⟨R0, ⟨X1, rfl⟩, hX1⟩ := exists_rank_eq_crk (LinearMap.range rf)
  obtain ⟨Q0, ⟨X2, rfl⟩, hX2⟩ := exists_rank_eq_crk (LinearMap.range qf)
  have hX1' : 2 ≤ (rf X1).rank := le_of_eq (by rw [hX1, hRc])
  have hX2' : 2 ≤ (qf X2).rank := le_of_eq (by rw [hX2, hQc])
  have hrG : ∀ X, (rf X).rank ≤ (rf X * G).rank := fun X => by
    conv_lhs => rw [hRfac X]
    exact Matrix.rank_mul_le_left _ _
  -- `Pm Q(X) = 0`, i.e. `im Q(X) ⊆ Z`
  have hPQ : ∀ X, Pm * qf X = 0 := by
    intro X
    have hr : ((mulLeftLin Pm ∘ₗ qf) X).rank ≤ 0 := by
      refine rank_le_of_generic (mulLeftLin Pm ∘ₗ qf) rf X1 hX1' (fun X hX => ?_) X
      have h0 : (rf X * G) * (Pm * qf X) = 0 := by
        rw [← Matrix.mul_assoc, ← hRfac X, hRQ X]
      have h1 := rank_add_rank_le_of_mul_eq_zero h0
      rw [Fintype.card_fin] at h1
      have h2 := hrG X
      show (Pm * qf X).rank ≤ 0
      omega
    exact eq_zero_of_rank_eq_zero (Nat.le_zero.mp hr)
  have hQZ : ∀ X y, qf X *ᵥ y ∈ Z := by
    intro X y
    have := hPm' (qf X *ᵥ y)
    rwa [Matrix.mulVec_mulVec y Pm (qf X), hPQ X, Matrix.zero_mulVec, Matrix.mulVec_zero,
      sub_zero] at this
  -- `P(X) Z ⊆ Z`
  obtain ⟨EZ, hEZr, hEZk⟩ := exists_basisMat Z
  obtain ⟨X0, hX01, hX02⟩ := exists_common_generic rf qf X1 X2 hX1' hX2'
  have hPZ : ∀ X, Pm * (pf X * EZ) = 0 := by
    intro X
    have hr : ((mulLeftLin Pm ∘ₗ mulRightLin EZ ∘ₗ pf) X).rank ≤ 0 := by
      refine rank_le_of_generic₂ (mulLeftLin Pm ∘ₗ mulRightLin EZ ∘ₗ pf) rf qf X0 hX01 hX02
        (fun X h1 h2 => ?_) X
      have hQr : LinearMap.range (qf X).mulVecLin ≤ LinearMap.range EZ.mulVecLin := by
        rw [hEZr]
        rintro _ ⟨y, rfl⟩
        exact hQZ X y
      obtain ⟨Q'', hQ''⟩ := exists_mul_eq_of_range_le hQr
      have h0 : (rf X * G) * ((Pm * (pf X * EZ)) * Q'') = 0 := by
        have := hRPQ X
        rw [hRfac X, ← hQ''] at this
        simpa only [Matrix.mul_assoc] using this
      have h3 := rank_add_rank_le_of_mul_eq_zero h0
      rw [Fintype.card_fin] at h3
      have h4 := hrG X
      have h5 : (Pm * (pf X * EZ)) * Q'' = 0 :=
        eq_zero_of_rank_eq_zero (by omega)
      have h6 := rank_add_rank_le_of_mul_eq_zero h5
      rw [Fintype.card_fin] at h6
      have h7 : (qf X).rank ≤ Q''.rank := hQ'' ▸ Matrix.rank_mul_le_right EZ Q''
      show (Pm * (pf X * EZ)).rank ≤ 0
      omega
    exact eq_zero_of_rank_eq_zero (Nat.le_zero.mp hr)
  have hPZ' : ∀ X, ∀ z ∈ Z, pf X *ᵥ z ∈ Z := by
    intro X z hz
    obtain ⟨c', rfl⟩ := hEZr.ge hz
    have h1 := hPm' ((pf X * EZ) *ᵥ c')
    rw [Matrix.mulVec_mulVec c' Pm (pf X * EZ), hPZ X, Matrix.zero_mulVec, Matrix.mulVec_zero,
      sub_zero] at h1
    show pf X *ᵥ (EZ *ᵥ c') ∈ Z
    rw [Matrix.mulVec_mulVec]
    exact h1
  -- the compression `(Z × K², Z × 0)` has size 4
  have hcomp := hN (sumSub Z ⊤) (sumSub Z ⊥) (by
    intro X u hu
    rw [mem_sumSub] at hu ⊢
    rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    refine ⟨Z.add_mem (hPZ' X _ hu.1) (hQZ X _), ?_⟩
    rw [Matrix.zero_mulVec, add_zero, hZk X _ hu.1]
    exact Submodule.zero_mem _)
  rw [finrank_sumSub, finrank_sumSub, finrank_top, finrank_bot, Module.finrank_fintype_fun_eq_card,
    hZ2, Fintype.card_sum, hι, hn'] at hcomp
  omega

end Six

end PaperIV
