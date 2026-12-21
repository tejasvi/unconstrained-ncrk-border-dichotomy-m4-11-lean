/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4Dual

/-!
# Matrix linear-algebra helpers for rank-4 rigidity

* `rank_add_rank_le_of_mul_eq_zero`: `A B = 0 ⇒ rank A + rank B ≤ #(inner index)`.
* `exists_mul_eq_of_range_le`: if every column of `B` lies in the column space of `E`, then `B = E B'`.
* `exists_basisMat`: every subspace `V ⊆ K^ι` is the column space of an injective `ι × dim V` matrix.
-/

open scoped BigOperators Matrix
open Module TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K]

lemma rank_add_rank_le_of_mul_eq_zero {p q r : Type*} [Fintype q] [Fintype r] {A : Matrix p q K}
    {B : Matrix q r K} (h : A * B = 0) : A.rank + B.rank ≤ Fintype.card q := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 : LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h,
      Matrix.zero_mulVec]
  have h3 := Submodule.finrank_mono h2
  rw [Module.finrank_fintype_fun_eq_card] at h1
  unfold Matrix.rank
  omega

lemma exists_mul_eq_of_range_le {p q s : Type*} [Fintype q] [Fintype s] [DecidableEq s]
    {E : Matrix p q K} {B : Matrix p s K}
    (h : LinearMap.range B.mulVecLin ≤ LinearMap.range E.mulVecLin) : ∃ B' : Matrix q s K, E * B' = B := by
  have hc : ∀ k : s, ∃ c : q → K, E *ᵥ c = B *ᵥ Pi.single k 1 := fun k => by
    obtain ⟨c, hc⟩ := h (LinearMap.mem_range_self B.mulVecLin (Pi.single k 1))
    exact ⟨c, hc⟩
  choose c hc using hc
  refine ⟨Matrix.of fun j k => c k j, ?_⟩
  ext i k
  have := congrFun (hc k) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using this

lemma exists_basisMat {ι : Type*} [Fintype ι] (V : Submodule K (ι → K)) :
    ∃ E : Matrix ι (Fin (finrank K V)) K,
      LinearMap.range E.mulVecLin = V ∧ LinearMap.ker E.mulVecLin = ⊥ := by
  classical
  set f : (Fin (finrank K V) → K) →ₗ[K] (ι → K) :=
    V.subtype ∘ₗ (Module.finBasis K V).equivFun.symm.toLinearMap with hf
  have hE : (LinearMap.toMatrix' f).mulVecLin = f := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  refine ⟨LinearMap.toMatrix' f, ?_, ?_⟩
  · rw [hE, hf, LinearMap.range_comp, LinearEquiv.range, Submodule.map_subtype_top]
  · rw [hE, LinearMap.ker_eq_bot]
    exact (Submodule.injective_subtype V).comp (LinearEquiv.injective _)

end PaperIV
