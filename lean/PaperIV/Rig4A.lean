/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4Gen

/-!
# Rank-4 rigidity, part 1: tools for the six-column case

* `rank_le_of_generic₂`: genericity with two simultaneous "rank ≥ k" conditions.
* `dQ_le_normal`: in a normalised space with `S ≡ 0`, `d_L ≤ r + d_{R(L)}`.
* `dQ_transport`: `d_Q` is invariant under `L ↦ P L Q` with `P`, `Q` invertible.
-/

open scoped BigOperators Matrix
open Polynomial Module TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **Genericity with two conditions.** -/
theorem rank_le_of_generic₂ [Infinite K] {p q p₁ q₁ p₂ q₂ : Type*} [Fintype p] [Fintype q]
    [Fintype p₁] [Fintype q₁] [Fintype p₂] [Fintype q₂] (f : V →ₗ[K] Matrix p q K)
    (g₁ : V →ₗ[K] Matrix p₁ q₁ K) (g₂ : V →ₗ[K] Matrix p₂ q₂ K) {k₁ k₂ j : ℕ} (X₀ : V)
    (h₁ : k₁ ≤ (g₁ X₀).rank) (h₂ : k₂ ≤ (g₂ X₀).rank)
    (h : ∀ X, k₁ ≤ (g₁ X).rank → k₂ ≤ (g₂ X).rank → (f X).rank ≤ j) (X : V) : (f X).rank ≤ j := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨I₁, J₁, hIJ₁⟩ := exists_submatrix_det_ne_zero (g₁ X₀)
  obtain ⟨I₂, J₂, hIJ₂⟩ := exists_submatrix_det_ne_zero (g₂ X₀)
  obtain ⟨I', J', hIJ'⟩ := exists_submatrix_det_ne_zero (f X)
  set P₁ := minorPoly (g₁ X₀) (g₁ X) I₁ J₁ with hP₁
  set P₂ := minorPoly (g₂ X₀) (g₂ X) I₂ J₂ with hP₂
  set Q := minorPoly (f X) (f X₀) I' J' with hQ
  have hP₁0 : P₁ ≠ 0 := minorPoly_ne_zero _ hIJ₁
  have hP₂0 : P₂ ≠ 0 := minorPoly_ne_zero _ hIJ₂
  have hQ0 : Q ≠ 0 := minorPoly_ne_zero _ hIJ'
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset
    ({0} ∪ P₁.roots.toFinset ∪ P₂.roots.toFinset ∪ Q.roots.toFinset.image (fun x => x⁻¹) : Finset K)
  simp only [Finset.mem_union, Finset.mem_singleton, Multiset.mem_toFinset, Finset.mem_image,
    not_or] at hu
  obtain ⟨⟨⟨hu0, huP₁⟩, huP₂⟩, huQ⟩ := hu
  have hP₁u : P₁.eval u ≠ 0 := fun h' => huP₁ ((mem_roots hP₁0).mpr h')
  have hP₂u : P₂.eval u ≠ 0 := fun h' => huP₂ ((mem_roots hP₂0).mpr h')
  have hQu : Q.eval u⁻¹ ≠ 0 := fun h' => huQ ⟨u⁻¹, (mem_roots hQ0).mpr h', inv_inv u⟩
  have hg₁ : k₁ ≤ (g₁ (X₀ + u • X)).rank := by
    refine h₁.trans (le_rank_of_submatrix_det_ne_zero _ I₁ J₁ ?_)
    rw [map_add, map_smul]
    rwa [hP₁, eval_minorPoly] at hP₁u
  have hg₂ : k₂ ≤ (g₂ (X₀ + u • X)).rank := by
    refine h₂.trans (le_rank_of_submatrix_det_ne_zero _ I₂ J₂ ?_)
    rw [map_add, map_smul]
    rwa [hP₂, eval_minorPoly] at hP₂u
  have hf : (f X).rank ≤ (f (X₀ + u • X)).rank := by
    refine le_rank_of_submatrix_det_ne_zero _ I' J' ?_
    have e : f (X₀ + u • X) = u • (f X + u⁻¹ • f X₀) := by
      rw [map_add, map_smul, smul_add, smul_smul, mul_inv_cancel₀ hu0, one_smul, add_comm]
    have e2 : (u • (f X + u⁻¹ • f X₀)).submatrix I' J' = u • (f X + u⁻¹ • f X₀).submatrix I' J' := rfl
    rw [e, e2, Matrix.det_smul]
    refine mul_ne_zero (pow_ne_zero _ hu0) ?_
    rwa [hQ, eval_minorPoly] at hQu
  have := h _ hg₁ hg₂
  omega

/-- In a normalised space with `S ≡ 0`, `span{im X}` lies in `K^r × span{im R(X)}`, so
`d_L ≤ r + d_{R(L)}`. -/
lemma dQ_le_normal {r : ℕ} {m' n' : Type*} [Fintype m'] [Fintype n']
    {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)} (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) :
    dQ L ≤ r + dQ (L.map blkR) := by
  have hle : imgSpan L ≤ sumSub ⊤ (imgSpan (L.map blkR)) := by
    show (⨆ A ∈ L, LinearMap.range A.mulVecLin) ≤ _
    refine iSup₂_le fun B hB => ?_
    rintro _ ⟨x, rfl⟩
    rw [mem_sumSub]
    refine ⟨Submodule.mem_top, ?_⟩
    have h0 : ∀ i j, B (Sum.inr i) (Sum.inr j) = 0 := fun i j => congrFun (congrFun (hS B hB) i) j
    have e : (B.mulVecLin x) ∘ Sum.inr = blkR B *ᵥ (x ∘ Sum.inl) := by
      funext i
      simp only [Function.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, h0, zero_mul, Finset.sum_const_zero, add_zero, blkR_apply]
      rfl
    rw [e]
    exact mulVec_mem_imgSpan (L := L.map blkR) (A := blkR B) ⟨B, hB, rfl⟩ _
  have := Submodule.finrank_mono hle
  rw [finrank_sumSub, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  exact this

/-- `d_Q` is invariant under `L ↦ P L Q` with `P`, `Q` invertible. -/
lemma dQ_transport {m n m₀ n₀ : Type*} [Fintype m] [Fintype n] [Fintype m₀] [Fintype n₀]
    [DecidableEq m] [DecidableEq n] [DecidableEq m₀] [DecidableEq n₀]
    {P : Matrix m₀ m K} {P' : Matrix m m₀ K} {Q : Matrix n n₀ K} {Q' : Matrix n₀ n K}
    (hP : P' * P = 1) (hQ : Q * Q' = 1) (L : Submodule K (Matrix m n K)) :
    dQ (transport P Q L) = dQ L := by
  have heq : imgSpan (transport P Q L) = (imgSpan L).map P.mulVecLin := by
    apply le_antisymm
    · show (⨆ A ∈ transport P Q L, LinearMap.range A.mulVecLin) ≤ _
      refine iSup₂_le fun X hX => ?_
      obtain ⟨B, hB, rfl⟩ := mem_transport.mp hX
      rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact Submodule.mem_map_of_mem (mulVec_mem_imgSpan hB _)
    · rw [Submodule.map_le_iff_le_comap]
      show (⨆ A ∈ L, LinearMap.range A.mulVecLin) ≤ _
      refine iSup₂_le fun B hB => ?_
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
      have e : P *ᵥ (B *ᵥ x) = (P * B * Q) *ᵥ (Q' *ᵥ x) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (P * B), hQ, Matrix.mul_one]
      rw [e]
      exact mulVec_mem_imgSpan (mem_transport.mpr ⟨B, hB, rfl⟩) _
  have hinj : Function.Injective P.mulVecLin := by
    intro x y hxy
    have := congrArg (fun v => P' *ᵥ v) hxy
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP] using this
  unfold dQ
  rw [heq]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

end PaperIV
