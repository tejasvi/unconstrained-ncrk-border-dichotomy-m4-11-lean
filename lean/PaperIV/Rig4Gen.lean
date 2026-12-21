/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4RPQ

/-!
# More generic-point tools for rank-4 rigidity

* `exists_common_generic`: two nonempty "rank ≥ k" conditions hold simultaneously at some point.
* `exists_leftInv_mat`: an injective matrix has a left inverse.
* `dQ_le_three`: a space with `crk ≤ 2` and `ncrk ≥ 3` has `d_Q ≤ 3`
  (`main.tex` line 427, "full `Alt₃` in a `3 × 3` block"). Proof: apply `rank2_structure` to the transposed
  corestriction to `span{im X}`.
-/

open scoped BigOperators Matrix
open Polynomial Module TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Two "rank ≥ k" conditions, each satisfied somewhere, are satisfied at a common point. -/
theorem exists_common_generic [Infinite K] {p q p' q' : Type*} [Fintype p] [Fintype q] [Fintype p']
    [Fintype q'] (g₁ : V →ₗ[K] Matrix p q K) (g₂ : V →ₗ[K] Matrix p' q' K) {k₁ k₂ : ℕ} (X₁ X₂ : V)
    (h₁ : k₁ ≤ (g₁ X₁).rank) (h₂ : k₂ ≤ (g₂ X₂).rank) :
    ∃ X, k₁ ≤ (g₁ X).rank ∧ k₂ ≤ (g₂ X).rank := by
  classical
  obtain ⟨I, J, hIJ⟩ := exists_submatrix_det_ne_zero (g₁ X₁)
  obtain ⟨I', J', hIJ'⟩ := exists_submatrix_det_ne_zero (g₂ X₂)
  set P := minorPoly (g₁ X₁) (g₁ X₂) I J with hP
  set Q := minorPoly (g₂ X₂) (g₂ X₁) I' J' with hQ
  have hP0 : P ≠ 0 := minorPoly_ne_zero _ hIJ
  have hQ0 : Q ≠ 0 := minorPoly_ne_zero _ hIJ'
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset
    ({0} ∪ P.roots.toFinset ∪ Q.roots.toFinset.image (fun x => x⁻¹) : Finset K)
  simp only [Finset.mem_union, Finset.mem_singleton, Multiset.mem_toFinset, Finset.mem_image,
    not_or] at hu
  obtain ⟨⟨hu0, huP⟩, huQ⟩ := hu
  have hPu : P.eval u ≠ 0 := fun h' => huP ((mem_roots hP0).mpr h')
  have hQu : Q.eval u⁻¹ ≠ 0 := fun h' => huQ ⟨u⁻¹, (mem_roots hQ0).mpr h', inv_inv u⟩
  refine ⟨X₁ + u • X₂, ?_, ?_⟩
  · refine h₁.trans (le_rank_of_submatrix_det_ne_zero _ I J ?_)
    rw [map_add, map_smul]
    rwa [hP, eval_minorPoly] at hPu
  · refine h₂.trans (le_rank_of_submatrix_det_ne_zero _ I' J' ?_)
    have e : g₂ (X₁ + u • X₂) = u • (g₂ X₂ + u⁻¹ • g₂ X₁) := by
      rw [map_add, map_smul, smul_add, smul_smul, mul_inv_cancel₀ hu0, one_smul, add_comm]
    have e2 : (u • (g₂ X₂ + u⁻¹ • g₂ X₁)).submatrix I' J' =
        u • (g₂ X₂ + u⁻¹ • g₂ X₁).submatrix I' J' := rfl
    rw [e, e2, Matrix.det_smul]
    refine mul_ne_zero (pow_ne_zero _ hu0) ?_
    rwa [hQ, eval_minorPoly] at hQu

/-- An injective matrix has a left inverse. -/
lemma exists_leftInv_mat {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    {E : Matrix p q K} (hE : LinearMap.ker E.mulVecLin = ⊥) : ∃ L : Matrix q p K, L * E = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective E.mulVecLin hE
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have h1 : LinearMap.toMatrix' (g ∘ₗ E.mulVecLin) = LinearMap.toMatrix' g * E := by
    rw [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  rw [← h1, hg, LinearMap.toMatrix'_id]

/-- **`d ≤ 3`**: a matrix space with `crk ≤ 2` and `ncrk ≥ 3` has image span of dimension `≤ 3`. -/
theorem dQ_le_three [Infinite K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Submodule K (Matrix m n K)) (hc : crk M ≤ 2) (hnc : 3 ≤ ncrk M) :
    dQ M ≤ 3 := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  set W := imgSpan M with hW
  obtain ⟨E, hEr, hEk⟩ := exists_basisMat W
  obtain ⟨LW, hLW⟩ := exists_leftInv_mat hEk
  have hdW : 4 ≤ finrank K W := hlt
  -- every `X ∈ M` factors as `E (LW X)`
  have hfac : ∀ X ∈ M, E * (LW * X) = X := by
    intro X hX
    have hXW : LinearMap.range X.mulVecLin ≤ LinearMap.range E.mulVecLin := by
      rw [hEr]
      rintro _ ⟨x, rfl⟩
      exact mulVec_mem_imgSpan hX x
    obtain ⟨X', hX'⟩ := exists_mul_eq_of_range_le hXW
    rw [← hX', ← Matrix.mul_assoc LW E X', hLW, Matrix.one_mul]
  set MW := M.map (mulLeftLin LW) with hMW
  have hcW : crk MW ≤ 2 := by
    apply crk_le_of_forall
    rintro _ ⟨X, hX, rfl⟩
    exact (Matrix.rank_mul_le_right LW X).trans ((rank_le_crk hX).trans hc)
  have hnW : 3 ≤ ncrk MW := by
    obtain ⟨U, Y, hcp, hsize⟩ := exists_compression_eq_ncrk MW
    have hcp' : IsCompression M U (Y.map E.mulVecLin) := by
      intro X hX u hu
      have := hcp (LW * X) ⟨X, hX, rfl⟩ u hu
      rw [← hfac X hX, ← Matrix.mulVec_mulVec]
      exact Submodule.mem_map_of_mem this
    have h1 := ncrk_le_of_compression hcp'
    have h2 := Submodule.finrank_map_le E.mulVecLin Y
    omega
  -- `span{im X : X ∈ MW}` is everything
  have htop : ∀ e : Fin (finrank K W) → K, e ∈ imgSpan MW := by
    intro e
    have hEe : E *ᵥ e ∈ W := hEr.le ⟨e, rfl⟩
    have hle : W.map LW.mulVecLin ≤ imgSpan MW := by
      rw [Submodule.map_le_iff_le_comap]
      show (⨆ A ∈ M, LinearMap.range A.mulVecLin) ≤ _
      refine iSup₂_le fun A hA => ?_
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      exact mulVec_mem_imgSpan (L := MW) (A := LW * A) ⟨A, hA, rfl⟩ x
    have := hle (Submodule.mem_map_of_mem hEe)
    rwa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hLW, Matrix.one_mulVec] at this
  -- a common kernel vector of the transpose annihilates every image
  have hcT : crk (trSp MW) ≤ 2 := by rw [crk_trSp]; exact hcW
  have hnT : ¬ ncrk (trSp MW) ≤ 2 := by rw [ncrk_trSp]; omega
  obtain ⟨-, hz, -⟩ := rank2_structure (trSp MW) hcT hnT
  obtain ⟨z, hz0, hzk⟩ := hz (by rw [Fintype.card_fin]; exact hdW)
  apply hz0
  set S : Submodule K (Fin (finrank K W) → K) :=
    { carrier := {v | z ⬝ᵥ v = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, dotProduct_add] at *
        rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c v hv => by
        simp only [Set.mem_ofPred_eq, dotProduct_smul] at *
        rw [hv, smul_zero] } with hS
  have hle : imgSpan MW ≤ S := by
    show (⨆ A ∈ MW, LinearMap.range A.mulVecLin) ≤ _
    refine iSup₂_le fun A hA => ?_
    rintro _ ⟨x, rfl⟩
    show z ⬝ᵥ (A *ᵥ x) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hzk Aᵀ (mem_trSp.mpr (by rwa [Matrix.transpose_transpose])), zero_dotProduct]
  funext i
  have := hle (htop (Pi.single i 1))
  change z ⬝ᵥ Pi.single i 1 = 0 at this
  simpa [dotProduct_single] using this

end PaperIV
