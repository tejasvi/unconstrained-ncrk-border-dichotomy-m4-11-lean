import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Rank is multiplicative under `d`-fold Kronecker products

For matrices `A_i` over a field (`i : Fin d`), the `d`-fold Kronecker product has entries
`(⊗ A_i)((r_i), (c_i)) = ∏_i A_i(r_i, c_i)`. It is multiplicative, `(⊗ A_i)(⊗ B_i) = ⊗ (A_i B_i)`, so writing each
square `A_i = L_i D_i L'_i` with `D_i` diagonal and `L_i, L'_i` invertible (Gaussian elimination) gives
`rank (⊗ A_i) = #{(r_i) : ∏_i D_i(r_i) ≠ 0} = ∏_i rank A_i`. Matrices with equally many rows and columns reduce to
the square case by reindexing.
-/

namespace MLNC.TR

open Matrix Finset

variable {K : Type*} [Field K] {d : ℕ}

/-- The `d`-fold Kronecker product. -/
def kron {ρ κ : Fin d → Type*} (A : (i : Fin d) → Matrix (ρ i) (κ i) K) :
    Matrix ((i : Fin d) → ρ i) ((i : Fin d) → κ i) K :=
  Matrix.of fun r c => ∏ i, A i (r i) (c i)

theorem kron_mul {ρ κ τ : Fin d → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (A : (i : Fin d) → Matrix (ρ i) (κ i) K) (B : (i : Fin d) → Matrix (κ i) (τ i) K) :
    kron A * kron B = kron fun i => A i * B i := by
  ext r c
  simp only [kron, mul_apply, of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]

theorem kron_one {ι : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] :
    kron (fun i => (1 : Matrix (ι i) (ι i) K)) = 1 := by
  ext r c
  simp only [kron, of_apply, one_apply]
  by_cases h : r = c
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem kron_diagonal {ι : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (D : (i : Fin d) → ι i → K) :
    kron (fun i => diagonal (D i)) = diagonal fun r => ∏ i, D i (r i) := by
  ext r c
  simp only [kron, of_apply, diagonal_apply]
  by_cases h : r = c
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem isUnit_det_kron {ι : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (A : (i : Fin d) → Matrix (ι i) (ι i) K) (hA : ∀ i, IsUnit (A i).det) : IsUnit (kron A).det := by
  have h1 : (fun i => A i * (A i)⁻¹) = fun i => (1 : Matrix (ι i) (ι i) K) :=
    funext fun i => mul_nonsing_inv (A i) (hA i)
  have h : kron A * kron (fun i => (A i)⁻¹) = 1 := by
    rw [kron_mul, h1, kron_one]
  exact isUnit_det_of_right_inverse h

theorem card_prod_ne_zero {ι : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (D : (i : Fin d) → ι i → K) [DecidableEq K] :
    Fintype.card {r : (i : Fin d) → ι i // ∏ i, D i (r i) ≠ 0} = ∏ i, Fintype.card {x // D i x ≠ 0} := by
  rw [← Fintype.card_pi]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight fun r =>
    Finset.prod_ne_zero_iff.trans ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩).trans
      (Equiv.subtypePiEquivPi (p := fun i x => D i x ≠ 0)))

/-- **Multiplicativity of rank** for square factors. -/
theorem rank_kron_square {ι : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (A : (i : Fin d) → Matrix (ι i) (ι i) K) : (kron A).rank = ∏ i, (A i).rank := by
  classical
  have hfac : ∀ i, ∃ (L L' : Matrix (ι i) (ι i) K) (D : ι i → K), IsUnit L.det ∧ IsUnit L'.det ∧
      A i = L * diagonal D * L' := by
    intro i
    obtain ⟨L, L', D, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec (A i)
    refine ⟨_, _, D, ?_, ?_, h⟩
    · rw [TransvectionStruct.det_toMatrix_prod]; exact isUnit_one
    · rw [TransvectionStruct.det_toMatrix_prod]; exact isUnit_one
  choose L L' D hL hL' hA using hfac
  have hdiag : ∀ i, (A i).rank = Fintype.card {x // D i x ≠ 0} := by
    intro i
    rw [hA i, rank_mul_eq_left_of_isUnit_det _ _ (hL' i), rank_mul_eq_right_of_isUnit_det _ _ (hL i),
      rank_diagonal]
  have hk : kron A = kron L * diagonal (fun r => ∏ i, D i (r i)) * kron L' := by
    calc kron A = kron (fun i => L i * diagonal (D i) * L' i) := by
          congr 1
          funext i
          exact hA i
      _ = kron L * kron (fun i => diagonal (D i)) * kron L' := by rw [kron_mul, kron_mul]
      _ = kron L * diagonal (fun r => ∏ i, D i (r i)) * kron L' := by rw [kron_diagonal]
  rw [hk, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_kron L' hL'),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_kron L hL), rank_diagonal, card_prod_ne_zero]
  exact Finset.prod_congr rfl fun i _ => (hdiag i).symm

/-- **Multiplicativity of rank** when each factor has equally many rows and columns. -/
theorem rank_kron {ρ κ : Fin d → Type*} [∀ i, Fintype (ρ i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (ρ i)]
    [∀ i, DecidableEq (κ i)] (A : (i : Fin d) → Matrix (ρ i) (κ i) K)
    (h : ∀ i, Fintype.card (κ i) = Fintype.card (ρ i)) : (kron A).rank = ∏ i, (A i).rank := by
  let e : (i : Fin d) → κ i ≃ ρ i := fun i => Fintype.equivOfCardEq (h i)
  have hk : kron A = (kron fun i => (A i).submatrix (Equiv.refl _) (e i).symm).submatrix (Equiv.refl _)
      (Equiv.piCongrRight e) := by
    ext r c
    simp [kron, Equiv.piCongrRight_apply]
  rw [hk, rank_submatrix, rank_kron_square]
  exact Finset.prod_congr rfl fun i _ => rank_submatrix _ _ _

end MLNC.TR
