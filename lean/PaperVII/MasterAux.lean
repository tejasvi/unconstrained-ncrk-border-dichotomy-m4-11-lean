/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.Laurent

/-!
# Auxiliary lemmas for Proposition 2.2

* `finrank_range_le_map_add`: `rank f ≤ dim f(S) + codim S`.
* `block_core_gen`: the block lemma ([Tom26c, Lemma 3.1(1)]) for an arbitrary finite index type of the identity
  block. If `diag(I, 0) ∈ Q₀` and `crk Q₀ ≤ |C|`, then every member has a zero bottom-right block and `R Q = 0`.
  It follows from `block_S_RQ` after reindexing `C ≃ Fin |C|`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVII

variable {K : Type*} [Field K]

/-- `rank f ≤ dim f(S) + codim S`. -/
lemma finrank_range_le_map_add {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (f : V →ₗ[K] W) (S : Submodule K V) :
    finrank K (LinearMap.range f) ≤ finrank K (S.map f) + (finrank K V - finrank K S) := by
  obtain ⟨C, hC⟩ := S.exists_isCompl
  have h1 : LinearMap.range f = S.map f ⊔ C.map f := by
    rw [LinearMap.range_eq_map, ← hC.sup_eq_top, Submodule.map_sup]
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (S.map f) (C.map f)
  have h3 := Submodule.finrank_map_le f C
  have h4 := Submodule.finrank_add_eq_of_isCompl hC
  rw [h1]
  omega

/-- **The block lemma for an arbitrary identity-block index type.** -/
theorem block_core_gen [Infinite K] {C R J : Type*} [Fintype C] [Fintype J] [DecidableEq C]
    {Q₀ : Submodule K (Matrix (C ⊕ R) (C ⊕ J) K)} (hB : Matrix.fromBlocks 1 0 0 0 ∈ Q₀)
    (hk : crk Q₀ ≤ Fintype.card C) {X : Matrix (C ⊕ R) (C ⊕ J) K} (hX : X ∈ Q₀) :
    X.toBlocks₂₂ = 0 ∧ X.toBlocks₂₁ * X.toBlocks₁₂ = 0 := by
  classical
  set e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm with he
  have h := block_S_RQ (K := K) (X.toBlocks₁₁.submatrix e e) (X.toBlocks₁₂.submatrix e id)
    (X.toBlocks₂₁.submatrix id e) X.toBlocks₂₂ ?_
  · refine ⟨h.1, ?_⟩
    have h2 := h.2
    rw [Matrix.submatrix_mul_equiv X.toBlocks₂₁ X.toBlocks₁₂ id e id] at h2
    simpa using h2
  · intro u
    have hmem : Matrix.fromBlocks 1 0 0 0 + u • X ∈ Q₀ := Q₀.add_mem hB (Q₀.smul_mem u hX)
    have heq : Matrix.fromBlocks 1 0 0 0 + u • Matrix.fromBlocks (X.toBlocks₁₁.submatrix e e)
        (X.toBlocks₁₂.submatrix e id) (X.toBlocks₂₁.submatrix id e) X.toBlocks₂₂ =
        (Matrix.fromBlocks 1 0 0 0 + u • X).submatrix (Equiv.sumCongr e (Equiv.refl R))
          (Equiv.sumCongr e (Equiv.refl J)) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
          Matrix.one_apply, e.injective.eq_iff]
    rw [heq, Matrix.rank_submatrix]
    exact (rank_le_crk hmem).trans hk

end PaperVII
