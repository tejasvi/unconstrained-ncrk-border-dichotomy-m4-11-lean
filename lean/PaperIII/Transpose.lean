module

public import PaperIII.Blocks
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Transposition of matrix spaces

* `perp U` — the orthogonal of `U ⊆ Kⁿ` for the dot product; `finrank_perp`.
* `ncrk_map_tr`, `crk_map_tr` — `ncrk` and `crk` are invariant under `L ↦ Lᵀ`: a compression
  `(U, Y)` of `L` gives the compression `(Y^⊥, U^⊥)` of `Lᵀ`, of the same size.
* For a space in normal form, `Lᵀ` is again in normal form, and its blocks `Q`, `R` are the transposes of
  the blocks `R`, `Q` of `L` (`map_blkQ_transpose`, `map_blkR_transpose`).
-/

@[expose] public section

namespace PaperIII

open Module Matrix

variable {K : Type*} [Field K]

section Perp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `y ↦ (u ↦ y ⬝ᵥ u)`. -/
def dotL : (n → K) →ₗ[K] Module.Dual K (n → K) :=
  LinearMap.mk₂ K (fun y u => y ⬝ᵥ u) (fun _ _ _ => add_dotProduct _ _ _)
    (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => dotProduct_add _ _ _)
    (fun _ _ _ => dotProduct_smul _ _ _)

omit [DecidableEq n] in
theorem dotL_apply (y u : n → K) : dotL y u = y ⬝ᵥ u := rfl

theorem dotL_injective : Function.Injective (dotL (K := K) (n := n)) := by
  intro y y' h
  funext i
  have := congrArg (fun φ => φ (Pi.single i 1)) h
  simpa [dotL_apply] using this

/-- `dotL` as a linear equivalence. -/
noncomputable def dotEquiv : (n → K) ≃ₗ[K] Module.Dual K (n → K) :=
  LinearEquiv.ofBijective dotL ⟨dotL_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
      dotL_injective⟩

/-- The orthogonal of `U` for the dot product. -/
noncomputable def perp (U : Submodule K (n → K)) : Submodule K (n → K) := U.dualAnnihilator.comap dotL

omit [DecidableEq n] in
theorem mem_perp {U : Submodule K (n → K)} {y : n → K} : y ∈ perp U ↔ ∀ u ∈ U, y ⬝ᵥ u = 0 := by
  rw [perp, Submodule.mem_comap, Submodule.mem_dualAnnihilator]; rfl

theorem finrank_perp (U : Submodule K (n → K)) : finrank K (perp U) + finrank K U = Fintype.card n := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have e : finrank K (perp U) = finrank K U.dualAnnihilator := by
    have hc := Submodule.comap_equiv_eq_map_symm (dotEquiv (K := K) (n := n)) U.dualAnnihilator
    change finrank K (U.dualAnnihilator.comap
      (dotEquiv (K := K) (n := n) : (n → K) →ₗ[K] Module.Dual K (n → K))) = _
    rw [hc, LinearEquiv.finrank_map_eq]
  rw [Module.finrank_fintype_fun_eq_card] at h
  omega

end Perp

section Transpose

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- `L ↦ Lᵀ`. -/
abbrev tr (m n : Type*) : Matrix m n K →ₗ[K] Matrix n m K :=
  (Matrix.transposeLinearEquiv m n K K).toLinearMap

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem map_tr_tr (L : Submodule K (Matrix m n K)) : (L.map (tr m n)).map (tr n m) = L := by
  ext A
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    simpa using hB
  · intro hA
    exact ⟨Aᵀ, ⟨A, hA, rfl⟩, by simp⟩

theorem ncrk_map_tr_le (L : Submodule K (Matrix m n K)) : ncrk (L.map (tr m n)) ≤ ncrk L := by
  obtain ⟨U, Y, hc, hsize⟩ := Nat.sInf_mem (s := {k | ∃ U Y, IsCompression L U Y ∧
      finrank K Y + (Fintype.card n - finrank K U) = k}) ⟨_, ⊤, ⊤, fun _ _ _ _ => trivial, rfl⟩
  have hcomp : IsCompression (L.map (tr m n)) (perp Y) (perp U) := by
    rintro _ ⟨A, hA, rfl⟩ y hy
    rw [mem_perp] at hy ⊢
    intro u hu
    show (Aᵀ *ᵥ y) ⬝ᵥ u = 0
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    exact hy _ (hc A hA u hu)
  have key : ncrk (L.map (tr m n)) ≤ finrank K (perp U) + (Fintype.card m - finrank K (perp Y)) :=
    Nat.sInf_le ⟨_, _, hcomp, rfl⟩
  have h1 := finrank_perp U
  have h2 := finrank_perp Y
  have hU : finrank K U ≤ Fintype.card n := by
    have := Submodule.finrank_le U; simpa using this
  have hY : finrank K Y ≤ Fintype.card m := by
    have := Submodule.finrank_le Y; simpa using this
  have hn : ncrk L = finrank K Y + (Fintype.card n - finrank K U) := hsize.symm
  omega

/-- **`ncrk Lᵀ = ncrk L`.** -/
theorem ncrk_map_tr (L : Submodule K (Matrix m n K)) : ncrk (L.map (tr m n)) = ncrk L := by
  refine le_antisymm (ncrk_map_tr_le L) ?_
  have := ncrk_map_tr_le (L.map (tr m n))
  rwa [map_tr_tr] at this

omit [DecidableEq m] [DecidableEq n] in
/-- **`crk Lᵀ = crk L`.** -/
theorem crk_map_tr (L : Submodule K (Matrix m n K)) : crk (L.map (tr m n)) = crk L := by
  unfold crk
  congr 1
  ext k
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe,
    Matrix.transposeLinearEquiv_apply]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨A, hA, (Matrix.rank_transpose A).symm⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, ⟨A, hA, rfl⟩, Matrix.rank_transpose A⟩

end Transpose

section NormalForm

variable {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem fromBlocks_one_tr :
    tr (Fin r ⊕ m) (Fin r ⊕ n) (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0) =
      Matrix.fromBlocks 1 0 0 0 := by
  simp [Matrix.fromBlocks_transpose]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem map_blkQ_transpose (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) :
    (L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))).map blkQ = (L.map blkR).map (tr m (Fin r)) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem map_blkR_transpose (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) :
    (L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))).map blkR = (L.map blkQ).map (tr (Fin r) n) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1

end NormalForm

end PaperIII

end
