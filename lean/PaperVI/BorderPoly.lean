/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Matrix.Block

/-!
# Polynomial one-sided inverses and pencils with constant-rank borders

Tools for Theorem 1.3(1) of the paper (`main.tex` lines 130–141, proof lines 428–436 and 447), in the case `δ = 0`,
proved without sheaf cohomology. `K` is algebraically closed; a *pencil* is `s X₀ + r X₁`.

* `exists_poly_left_inv`, `exists_poly_right_inv`: a matrix over `K[X]` that is injective (its transpose injective)
  at every `c ∈ K` has a polynomial left (right) inverse. The maximal minors have no common root, so they generate the
  unit ideal of the principal ideal domain `K[X]`; Cramer's rule then gives the inverse.
* `ker_sub_range_of_rank_le`: if `B` is injective, `C` is surjective and `rank (P B; C 0) ≤ k_Q + k_R`, then
  `P (ker C) ⊆ im B` (the pointwise meaning of `δ = 0`).
* `pencil_unique`: for pencils `B`, `C` of constant full rank on `ℙ¹`, `A C + B W = 0` forces `A = 0`, `W = 0`.
* `pencil_exists`: for pencils `P`, `B`, `C` with `B`, `C` of constant full rank on `ℙ¹` and `P(ker C) ⊆ im B` on
  the chart `s = 1`, there are constant `A`, `W` with `P = A C + B W`. On the chart a polynomial decomposition comes
  from the one-sided inverses; its degree is then lowered step by step using the full rank of `B` and `C` at the
  point `(0 : 1)`.
-/

open Polynomial Matrix Module

namespace PaperVI

/-! ### Rank, injectivity and minors over a field -/

section Field

variable {K : Type*} [Field K] {m n : Type*}

lemma rank_eq_card_of_injective [Fintype n] (A : Matrix m n K) (hA : Function.Injective A.mulVec) :
    A.rank = Fintype.card n := by
  unfold Matrix.rank
  rw [LinearMap.finrank_range_of_inj (f := A.mulVecLin) hA, Module.finrank_fintype_fun_eq_card]

lemma injective_of_rank_eq_card [Fintype n] (A : Matrix m n K) (hA : A.rank = Fintype.card n) :
    Function.Injective A.mulVec := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  have hr : finrank K (LinearMap.range A.mulVecLin) = Fintype.card n := hA
  have hk : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [← Matrix.coe_mulVecLin]
  exact LinearMap.ker_eq_bot.mp hk

/-- An injective `m × n` matrix has a nonzero `n × n` minor on some rows. -/
lemma exists_rows_det_ne_zero [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n K) (hA : Function.Injective A.mulVec) :
    ∃ J : n → m, (A.submatrix J id).det ≠ 0 := by
  classical
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent K (Set.range A.row)
  have hbfin : b.Finite := (Set.finite_range A.row).subset hbs
  let _ : Fintype b := hbfin.fintype
  have hcard : Fintype.card b = Fintype.card n := by
    have h1 := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspan, ← Matrix.rank_eq_finrank_span_row,
      rank_eq_card_of_injective A hA] at h1
    exact h1.symm
  let e : n ≃ b := Fintype.equivOfCardEq hcard.symm
  have hmem : ∀ i, ∃ j, A.row j = (e i : n → K) := fun i => hbs (e i).2
  choose J hJ using hmem
  refine ⟨J, fun hdet => ?_⟩
  have hunit : IsUnit (A.submatrix J id) := by
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    have h2 : (A.submatrix J id).row = fun i => ((e i : b) : n → K) := by
      funext i
      exact hJ i
    rw [h2]
    exact hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero hdet

/-- The row selector `S_J`, with `S_J * M = M.submatrix J id`. -/
def rowPick {R : Type*} [Zero R] [One R] [DecidableEq m] (J : n → m) : Matrix n m R :=
  Matrix.of fun i k => if k = J i then 1 else 0

lemma rowPick_mul [Fintype m] {R : Type*} [CommRing R] [DecidableEq m] (J : n → m) (M : Matrix m n R) :
    rowPick J * M = M.submatrix J id := by
  ext i j
  simp [rowPick, Matrix.mul_apply]

lemma exists_left_inv [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n K)
    (hA : Function.Injective A.mulVec) : ∃ L : Matrix n m K, L * A = 1 := by
  obtain ⟨J, hJ⟩ := exists_rows_det_ne_zero A hA
  refine ⟨(A.submatrix J id).det⁻¹ • ((A.submatrix J id).adjugate * rowPick J), ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_assoc, rowPick_mul, Matrix.adjugate_mul, smul_smul,
    inv_mul_cancel₀ hJ, one_smul]

lemma exists_right_inv [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n K)
    (hA : Function.Injective Aᵀ.mulVec) : ∃ G : Matrix n m K, A * G = 1 := by
  obtain ⟨L, hL⟩ := exists_left_inv Aᵀ hA
  refine ⟨Lᵀ, ?_⟩
  have h := congrArg Matrix.transpose hL
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h

/-- An injective matrix can be cancelled on the left. -/
lemma eq_zero_of_mul_eq_zero [Fintype n] {o : Type*} [Fintype o] (B : Matrix m n K)
    (hB : Function.Injective B.mulVec) (N : Matrix n o K) (h : B * N = 0) : N = 0 := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  apply hB
  simp [Matrix.mulVec_mulVec, h]

end Field

/-! ### Polynomial one-sided inverses -/

section PolyInv

variable {K : Type*} [Field K] [IsAlgClosed K] {m n : Type*} [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- **Polynomial left inverse.** A matrix over `K[X]` that is injective at every point of `K` has a left inverse
over `K[X]`. -/
theorem exists_poly_left_inv (M : Matrix m n K[X])
    (hM : ∀ c : K, Function.Injective (M.map (evalRingHom c)).mulVec) :
    ∃ L : Matrix n m K[X], L * M = 1 := by
  classical
  have h1 : (1 : K[X]) ∈ Ideal.span (Set.range fun J : n → m => (M.submatrix J id).det) := by
    have hpr := IsPrincipalIdealRing.principal
      (Ideal.span (Set.range fun J : n → m => (M.submatrix J id).det))
    obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal
      (Ideal.span (Set.range fun J : n → m => (M.submatrix J id).det))
    have hunit : IsUnit g := by
      by_contra hgu
      have hdeg : g.degree ≠ 0 := fun h => hgu (Polynomial.isUnit_iff_degree_eq_zero.mpr h)
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root g hdeg
      obtain ⟨J, hJ⟩ := exists_rows_det_ne_zero (M.map (evalRingHom c)) (hM c)
      apply hJ
      have hDJ : (M.submatrix J id).det ∈
          Ideal.span (Set.range fun J : n → m => (M.submatrix J id).det) := Ideal.subset_span ⟨J, rfl⟩
      rw [hg] at hDJ
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hDJ
      have h2 : (evalRingHom c) (M.submatrix J id).det = 0 := by
        rw [← hq, smul_eq_mul, map_mul, coe_evalRingHom, hc.eq_zero, mul_zero]
      have h3 : (evalRingHom c) (M.submatrix J id).det = ((M.map (evalRingHom c)).submatrix J id).det := by
        rw [RingHom.map_det]
        rfl
      rw [← h3, h2]
    rw [hg]
    exact Submodule.mem_span_singleton.mpr ⟨↑hunit.unit⁻¹, by rw [smul_eq_mul, IsUnit.val_inv_mul]⟩
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp h1
  refine ⟨∑ J, lam J • ((M.submatrix J id).adjugate * rowPick J), ?_⟩
  rw [Matrix.sum_mul]
  have h4 : ∀ J : n → m, (lam J • ((M.submatrix J id).adjugate * rowPick J)) * M =
      (lam J * (M.submatrix J id).det) • (1 : Matrix n n K[X]) := by
    intro J
    rw [Matrix.smul_mul, Matrix.mul_assoc, rowPick_mul, Matrix.adjugate_mul, smul_smul]
  rw [Finset.sum_congr rfl (fun J _ => h4 J), ← Finset.sum_smul]
  simp only [smul_eq_mul] at hlam
  rw [hlam, one_smul]

/-- **Polynomial right inverse.** A matrix over `K[X]` whose transpose is injective at every point of `K` has a
right inverse over `K[X]`. -/
theorem exists_poly_right_inv (M : Matrix m n K[X])
    (hM : ∀ c : K, Function.Injective (M.map (evalRingHom c))ᵀ.mulVec) :
    ∃ G : Matrix n m K[X], M * G = 1 := by
  obtain ⟨L, hL⟩ := exists_poly_left_inv Mᵀ (fun c => by rw [Matrix.transpose_map]; exact hM c)
  refine ⟨Lᵀ, ?_⟩
  have h := congrArg Matrix.transpose hL
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h

end PolyInv

/-! ### Matrices over `K[X]`: evaluation and coefficients -/

section Chart

variable {K : Type*} [Field K] {m n k : Type*}

/-- Two matrices over `K[X]` (`K` infinite) that agree at every point are equal. -/
lemma polyMat_ext [Infinite K] {M N : Matrix m n K[X]}
    (h : ∀ c : K, M.map (evalRingHom c) = N.map (evalRingHom c)) : M = N := by
  refine Matrix.ext fun i j => Polynomial.funext fun c => ?_
  have h1 := congrFun (congrFun (h c) i) j
  simpa [Matrix.map_apply] using h1

lemma map_add_hom (f : K[X] →+* K) (M N : Matrix m n K[X]) : (M + N).map f = M.map f + N.map f :=
  Matrix.map_add f (map_add f) M N

lemma map_sub_hom (f : K[X] →+* K) (M N : Matrix m n K[X]) : (M - N).map f = M.map f - N.map f :=
  Matrix.map_sub f (map_sub f) M N

lemma map_one_hom [DecidableEq n] (f : K[X] →+* K) : (1 : Matrix n n K[X]).map f = 1 :=
  Matrix.map_one f (map_zero f) (map_one f)

lemma map_add_coeff (M N : Matrix m n K[X]) (N₀ : ℕ) :
    (M + N).map (fun p => p.coeff N₀) = M.map (fun p => p.coeff N₀) + N.map (fun p => p.coeff N₀) :=
  Matrix.map_add _ (fun a b => coeff_add a b N₀) M N

lemma map_sub_coeff (M N : Matrix m n K[X]) (N₀ : ℕ) :
    (M - N).map (fun p => p.coeff N₀) = M.map (fun p => p.coeff N₀) - N.map (fun p => p.coeff N₀) :=
  Matrix.map_sub _ (fun a b => coeff_sub a b N₀) M N

/-- `P₀ + X P₁` as a matrix over `K[X]` (the chart `s = 1` of the pencil `s P₀ + r P₁`). -/
noncomputable def chartMat (P₀ P₁ : Matrix m n K) : Matrix m n K[X] :=
  P₀.map C + (X : K[X]) • P₁.map C

lemma chartMat_apply (P₀ P₁ : Matrix m n K) (i : m) (j : n) :
    chartMat P₀ P₁ i j = C (P₀ i j) + X * C (P₁ i j) := by
  simp [chartMat]

lemma chartMat_eval (P₀ P₁ : Matrix m n K) (c : K) :
    (chartMat P₀ P₁).map (evalRingHom c) = P₀ + c • P₁ := by
  ext i j
  simp only [Matrix.map_apply, chartMat_apply, coe_evalRingHom, eval_add, eval_C, eval_mul, eval_X,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

lemma chartMat_coeff_zero (P₀ P₁ : Matrix m n K) :
    (chartMat P₀ P₁).map (fun p => p.coeff 0) = P₀ := by
  ext i j
  simp [chartMat_apply]

lemma chartMat_coeff_one (P₀ P₁ : Matrix m n K) :
    (chartMat P₀ P₁).map (fun p => p.coeff 1) = P₁ := by
  ext i j
  simp [chartMat_apply, coeff_C]

lemma chartMat_coeff_add_two (P₀ P₁ : Matrix m n K) (N : ℕ) :
    (chartMat P₀ P₁).map (fun p => p.coeff (N + 1 + 1)) = 0 := by
  ext i j
  simp [chartMat_apply]

lemma chartMat_add (X₀ X₁ Y₀ Y₁ : Matrix m n K) :
    chartMat X₀ X₁ + chartMat Y₀ Y₁ = chartMat (X₀ + Y₀) (X₁ + Y₁) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.add_apply, chartMat_apply, C_add, mul_add]
  abel

lemma chartMat_zero : chartMat (0 : Matrix m n K) 0 = 0 := by
  ext i j
  simp [chartMat_apply]

lemma mapC_coeff_succ (A : Matrix m n K) (N : ℕ) :
    (A.map C).map (fun p => p.coeff (N + 1)) = 0 := by
  ext i j
  simp

lemma coeff_mul_lin (p : K[X]) (a b : K) (N : ℕ) :
    (p * (C a + X * C b)).coeff (N + 1) = p.coeff (N + 1) * a + p.coeff N * b := by
  rw [mul_add, coeff_add, coeff_mul_C, ← mul_assoc, coeff_mul_C, coeff_mul_X]

lemma coeff_mul_lin_zero (p : K[X]) (a b : K) :
    (p * (C a + X * C b)).coeff 0 = p.coeff 0 * a := by
  rw [mul_add, coeff_add, coeff_mul_C, ← mul_assoc, coeff_mul_C, coeff_mul_X_zero, zero_mul, add_zero]

variable [Fintype k]

lemma coeff_mul_chart_succ (A : Matrix m k K[X]) (C₀ C₁ : Matrix k n K) (N : ℕ) :
    (A * chartMat C₀ C₁).map (fun p => p.coeff (N + 1)) =
      A.map (fun p => p.coeff (N + 1)) * C₀ + A.map (fun p => p.coeff N) * C₁ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, chartMat_apply, finsetSum_coeff, coeff_mul_lin,
    Matrix.add_apply, Finset.sum_add_distrib]

lemma coeff_mul_chart_zero (A : Matrix m k K[X]) (C₀ C₁ : Matrix k n K) :
    (A * chartMat C₀ C₁).map (fun p => p.coeff 0) = A.map (fun p => p.coeff 0) * C₀ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, chartMat_apply, finsetSum_coeff, coeff_mul_lin_zero]

lemma coeff_chart_mul_succ (B₀ B₁ : Matrix m k K) (W : Matrix k n K[X]) (N : ℕ) :
    (chartMat B₀ B₁ * W).map (fun p => p.coeff (N + 1)) =
      B₀ * W.map (fun p => p.coeff (N + 1)) + B₁ * W.map (fun p => p.coeff N) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, chartMat_apply, finsetSum_coeff, Matrix.add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, coeff_mul_lin, mul_comm (B₀ i l), mul_comm (B₁ i l)]

lemma coeff_chart_mul_zero (B₀ B₁ : Matrix m k K) (W : Matrix k n K[X]) :
    (chartMat B₀ B₁ * W).map (fun p => p.coeff 0) = B₀ * W.map (fun p => p.coeff 0) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, chartMat_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, coeff_mul_lin_zero, mul_comm]

lemma mapC_mul_chart (A : Matrix m k K) (C₀ C₁ : Matrix k n K) :
    A.map C * chartMat C₀ C₁ = chartMat (A * C₀) (A * C₁) := by
  rw [chartMat, chartMat, Matrix.mul_add, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul]

lemma chart_mul_mapC (B₀ B₁ : Matrix m k K) (W : Matrix k n K) :
    chartMat B₀ B₁ * W.map C = chartMat (B₀ * W) (B₁ * W) := by
  rw [chartMat, chartMat, Matrix.add_mul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul]

end Chart

section ChartPow

variable {K : Type*} [Field K] {m n : Type*}

lemma coeff_Xpow_chart_succ (Q₀ Q₁ : Matrix m n K) (D : ℕ) :
    ((X ^ D : K[X]) • chartMat Q₀ Q₁).map (fun p => p.coeff (D + 1)) = Q₁ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, chartMat_apply, smul_eq_mul]
  rw [mul_add, coeff_add, ← mul_assoc, ← pow_succ, mul_comm (X ^ D) (C _), mul_comm (X ^ (D + 1)) (C _),
    coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  simp

lemma coeff_Xpow_chart_gt (Q₀ Q₁ : Matrix m n K) (D N : ℕ) (h : D + 1 < N) :
    ((X ^ D : K[X]) • chartMat Q₀ Q₁).map (fun p => p.coeff N) = 0 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, chartMat_apply, smul_eq_mul, Matrix.zero_apply]
  rw [mul_add, coeff_add, ← mul_assoc, ← pow_succ, mul_comm (X ^ D) (C _), mul_comm (X ^ (D + 1)) (C _),
    coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  simp [show N ≠ D by omega, show N ≠ D + 1 by omega]

/-- A bound on the degrees of the entries. -/
lemma exists_coeff_bound [Fintype m] [Fintype n] (A : Matrix m n K[X]) :
    ∃ D, ∀ N, D < N → A.map (fun p => p.coeff N) = 0 := by
  refine ⟨Finset.univ.sup (fun ij : m × n => (A ij.1 ij.2).natDegree), fun N hN => ?_⟩
  ext i j
  simp only [Matrix.map_apply, Matrix.zero_apply]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt (Finset.le_sup (f := fun ij : m × n => (A ij.1 ij.2).natDegree)
    (Finset.mem_univ (i, j))) hN

lemma eq_zero_of_coeffs_zero {A : Matrix m n K[X]} (h : ∀ N, A.map (fun p => p.coeff N) = 0) : A = 0 := by
  ext i j N
  have h1 := congrFun (congrFun (h N) i) j
  simpa using h1

end ChartPow

/-! ### The pointwise meaning of `δ = 0` -/

section PointA

variable {K : Type*} [Field K] {pR pQ kR kQ : Type*} [Fintype pQ] [Fintype kR] [Fintype kQ]

/-- **`δ = 0` pointwise.** If `B` is injective, `C` is surjective and `rank (P B; C 0) ≤ k_Q + k_R`, then
`P (ker C) ⊆ im B`. -/
lemma ker_sub_range_of_rank_le (P : Matrix pR pQ K) (B : Matrix pR kR K) (C : Matrix kQ pQ K)
    (hB : Function.Injective B.mulVec) (hC : Function.Injective Cᵀ.mulVec)
    (hM : (Matrix.fromBlocks P B C (0 : Matrix kQ kR K)).rank ≤ Fintype.card kQ + Fintype.card kR)
    (v : pQ → K) (hv : C *ᵥ v = 0) : ∃ w, P *ᵥ v = B *ᵥ w := by
  classical
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨G, hG⟩ := exists_right_inv C hC
  let T : ((kQ → K) × (kR → K)) × K →ₗ[K] (pQ ⊕ kR → K) :=
    { toFun := fun x => Sum.elim (G *ᵥ x.1.1 + x.2 • v) x.1.2
      map_add' := by
        intro x y
        ext (i | i)
        · simp [Matrix.mulVec_add, add_smul]
          ring
        · simp
      map_smul' := by
        intro a x
        ext (i | i)
        · simp [Matrix.mulVec_smul, mul_add]
          ring
        · simp }
  let F := (Matrix.fromBlocks P B C (0 : Matrix kQ kR K)).mulVecLin ∘ₗ T
  have hFapp : ∀ x : ((kQ → K) × (kR → K)) × K, F x =
      Sum.elim (P *ᵥ (G *ᵥ x.1.1 + x.2 • v) + B *ᵥ x.1.2) x.1.1 := by
    intro x
    simp only [F, T, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
      Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, add_zero]
    congr 1
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hG, Matrix.one_mulVec, Matrix.mulVec_smul, hv,
      smul_zero, add_zero]
  have hFinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨a, b⟩, c⟩ hx
    rw [hFapp] at hx
    have ha : a = 0 := by
      funext k
      have := congrFun hx (Sum.inr k)
      simpa using this
    subst ha
    have hmain : c • (P *ᵥ v) + B *ᵥ b = 0 := by
      have h1 : ∀ i, (P *ᵥ (G *ᵥ 0 + c • v) + B *ᵥ b) i = 0 := fun i => by
        have := congrFun hx (Sum.inl i)
        simpa using this
      funext i
      have := h1 i
      simpa [Matrix.mulVec_smul] using this
    have hc : c = 0 := by
      by_contra hc
      apply hno (-(c⁻¹ • b))
      have h2 : P *ᵥ v = c⁻¹ • (-(B *ᵥ b)) := by
        rw [← eq_neg_of_add_eq_zero_left hmain, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [h2, Matrix.mulVec_neg, Matrix.mulVec_smul, smul_neg]
    subst hc
    have hb : b = 0 := by
      apply hB
      simpa using hmain
    subst hb
    rfl
  have hle : finrank K (LinearMap.range F) ≤
      (Matrix.fromBlocks P B C (0 : Matrix kQ kR K)).rank :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  rw [LinearMap.finrank_range_of_inj hFinj, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at hle
  omega

end PointA

/-! ### Pencils -/

section Pencil

variable {K : Type*} [Field K] {pR pQ kR kQ : Type*}

/-- **Uniqueness on a pencil.** If the pencils `B` and `C` have constant full rank on `ℙ¹`, then
`A C₀ + B₀ W = 0` and `A C₁ + B₁ W = 0` force `A = 0` and `W = 0`. -/
theorem pencil_unique [IsAlgClosed K] [Fintype pQ] [Fintype kR] [Fintype kQ] (B₀ B₁ : Matrix pR kR K) (C₀ C₁ : Matrix kQ pQ K)
    (hB : ∀ s r : K, (s ≠ 0 ∨ r ≠ 0) → Function.Injective (s • B₀ + r • B₁).mulVec)
    (hC : ∀ s r : K, (s ≠ 0 ∨ r ≠ 0) → Function.Injective (s • C₀ + r • C₁)ᵀ.mulVec)
    (A : Matrix pR kQ K) (W : Matrix kR pQ K)
    (h0 : A * C₀ + B₀ * W = 0) (h1 : A * C₁ + B₁ * W = 0) : A = 0 ∧ W = 0 := by
  classical
  obtain ⟨G, hG⟩ := exists_poly_right_inv (chartMat C₀ C₁) (fun c => by
    rw [chartMat_eval]
    simpa using hC 1 c (Or.inl one_ne_zero))
  have hB1 : Function.Injective B₁.mulVec := by simpa using hB 0 1 (Or.inr one_ne_zero)
  have hB0 : Function.Injective B₀.mulVec := by simpa using hB 1 0 (Or.inl one_ne_zero)
  have hid : A.map C * chartMat C₀ C₁ = -(chartMat B₀ B₁ * W.map C) := by
    rw [mapC_mul_chart, chart_mul_mapC, ← sub_eq_zero, sub_neg_eq_add, chartMat_add, h0, h1, chartMat_zero]
  set Y : Matrix kR kQ K[X] := -(W.map C * G) with hY
  have hAY : A.map C = chartMat B₀ B₁ * Y := by
    calc A.map C = A.map C * (chartMat C₀ C₁ * G) := by rw [hG, Matrix.mul_one]
      _ = (A.map C * chartMat C₀ C₁) * G := by rw [Matrix.mul_assoc]
      _ = chartMat B₀ B₁ * Y := by
        rw [hid, hY, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  obtain ⟨D₀, hD₀⟩ := exists_coeff_bound Y
  have key : ∀ k N, D₀ < N + k → Y.map (fun p => p.coeff N) = 0 := by
    intro k
    induction k with
    | zero => intro N hN; exact hD₀ N (by omega)
    | succ k ih =>
      intro N hN
      have hN1 : Y.map (fun p => p.coeff (N + 1)) = 0 := ih (N + 1) (by omega)
      have h3 := congrArg (fun M => M.map (fun p => p.coeff (N + 1))) hAY
      rw [coeff_chart_mul_succ, hN1, Matrix.mul_zero, zero_add, mapC_coeff_succ] at h3
      exact eq_zero_of_mul_eq_zero B₁ hB1 _ h3.symm
  have hY0 : Y = 0 := eq_zero_of_coeffs_zero (fun N => key (D₀ + 1) N (by omega))
  have hA0 : A = 0 := by
    rw [hY0, Matrix.mul_zero] at hAY
    ext i j
    have := congrFun (congrFun hAY i) j
    simpa using this
  refine ⟨hA0, ?_⟩
  rw [hA0, Matrix.zero_mul, zero_add] at h0
  exact eq_zero_of_mul_eq_zero B₀ hB0 _ h0

/-- The local decomposition `P = (P G) C + B (L P (1 - G C))` when `L B = 1`, `C G = 1` and `P (ker C) ⊆ im B`. -/
lemma local_decomp [Fintype pR] [Fintype pQ] [Fintype kR] [Fintype kQ] [DecidableEq pQ] [DecidableEq kR]
    [DecidableEq kQ] (P : Matrix pR pQ K) (B : Matrix pR kR K) (Cm : Matrix kQ pQ K)
    (L : Matrix kR pR K) (G : Matrix pQ kQ K) (hL : L * B = 1) (hG : Cm * G = 1)
    (hK : ∀ v, Cm *ᵥ v = 0 → ∃ w, P *ᵥ v = B *ᵥ w) :
    P = P * G * Cm + B * (L * P * (1 - G * Cm)) := by
  have h1 : B * (L * P * (1 - G * Cm)) = P * (1 - G * Cm) := by
    rw [Matrix.ext_iff_mulVec]
    intro x
    have hCv : Cm *ᵥ ((1 - G * Cm) *ᵥ x) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hG, Matrix.one_mul,
        sub_self, Matrix.zero_mulVec]
    obtain ⟨w, hw⟩ := hK _ hCv
    calc (B * (L * P * (1 - G * Cm))) *ᵥ x = B *ᵥ (L *ᵥ (P *ᵥ ((1 - G * Cm) *ᵥ x))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = B *ᵥ (L *ᵥ (B *ᵥ w)) := by rw [hw]
      _ = B *ᵥ w := by rw [Matrix.mulVec_mulVec w L B, hL, Matrix.one_mulVec]
      _ = P *ᵥ ((1 - G * Cm) *ᵥ x) := hw.symm
      _ = (P * (1 - G * Cm)) *ᵥ x := by rw [Matrix.mulVec_mulVec]
  rw [h1, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- One step of the degree reduction. -/
lemma reduce_step [Fintype pQ] [Fintype kR] [Fintype kQ] [DecidableEq kQ] (P₀ P₁ : Matrix pR pQ K) (B₀ B₁ : Matrix pR kR K) (C₀ C₁ : Matrix kQ pQ K)
    (hB1 : Function.Injective B₁.mulVec) (G₁ : Matrix pQ kQ K) (hG₁ : C₁ * G₁ = 1) (D : ℕ)
    (A : Matrix pR kQ K[X]) (W : Matrix kR pQ K[X])
    (hid : chartMat P₀ P₁ = A * chartMat C₀ C₁ + chartMat B₀ B₁ * W)
    (hA : ∀ N, D + 1 < N → A.map (fun p => p.coeff N) = 0)
    (hW : ∀ N, D + 1 < N → W.map (fun p => p.coeff N) = 0) :
    ∃ (A' : Matrix pR kQ K[X]) (W' : Matrix kR pQ K[X]),
      chartMat P₀ P₁ = A' * chartMat C₀ C₁ + chartMat B₀ B₁ * W' ∧
      (∀ N, D < N → A'.map (fun p => p.coeff N) = 0) ∧
      (∀ N, D < N → W'.map (fun p => p.coeff N) = 0) := by
  have hrel : A.map (fun p => p.coeff (D + 1)) * C₁ + B₁ * W.map (fun p => p.coeff (D + 1)) = 0 := by
    have h := congrArg (fun M => M.map (fun p => p.coeff (D + 1 + 1))) hid
    rw [chartMat_coeff_add_two, map_add_coeff, coeff_mul_chart_succ, coeff_chart_mul_succ,
      hA (D + 1 + 1) (by omega), hW (D + 1 + 1) (by omega), Matrix.zero_mul, Matrix.mul_zero, zero_add,
      zero_add] at h
    exact h.symm
  set At := A.map (fun p => p.coeff (D + 1)) with hAt
  set Wt := W.map (fun p => p.coeff (D + 1)) with hWt
  have hBW : B₁ * Wt = -(At * C₁) := by
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm]
    exact hrel
  set Y₀ : Matrix kR kQ K := Wt * G₁ with hY₀
  have hBY : B₁ * Y₀ = -At := by
    rw [hY₀, ← Matrix.mul_assoc, hBW, Matrix.neg_mul, Matrix.mul_assoc, hG₁, Matrix.mul_one]
  have hYC : Y₀ * C₁ = Wt := by
    have h2 : B₁ * (Wt - Y₀ * C₁) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hBY, hBW, Matrix.neg_mul, sub_self]
    exact (sub_eq_zero.mp (eq_zero_of_mul_eq_zero B₁ hB1 _ h2)).symm
  have hBYm : chartMat B₀ B₁ * ((X ^ D : K[X]) • Y₀.map C) =
      (X ^ D : K[X]) • chartMat (B₀ * Y₀) (B₁ * Y₀) := by
    rw [Matrix.mul_smul, chart_mul_mapC]
  have hYmC : ((X ^ D : K[X]) • Y₀.map C) * chartMat C₀ C₁ =
      (X ^ D : K[X]) • chartMat (Y₀ * C₀) (Y₀ * C₁) := by
    rw [Matrix.smul_mul, mapC_mul_chart]
  refine ⟨A + chartMat B₀ B₁ * ((X ^ D : K[X]) • Y₀.map C),
    W - ((X ^ D : K[X]) • Y₀.map C) * chartMat C₀ C₁, ?_, ?_, ?_⟩
  · rw [hid]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  · intro N hN
    rw [map_add_coeff, hBYm]
    rcases lt_or_ge (D + 1) N with h | h
    · rw [hA N h, coeff_Xpow_chart_gt _ _ D N h, add_zero]
    · have hN' : N = D + 1 := by omega
      subst hN'
      rw [coeff_Xpow_chart_succ, hBY]
      exact add_neg_cancel _
  · intro N hN
    rw [map_sub_coeff, hYmC]
    rcases lt_or_ge (D + 1) N with h | h
    · rw [hW N h, coeff_Xpow_chart_gt _ _ D N h, sub_zero]
    · have hN' : N = D + 1 := by omega
      subst hN'
      rw [coeff_Xpow_chart_succ, hYC]
      exact sub_self _

/-- Iterated degree reduction: down to constant matrices. -/
lemma reduce_all [Fintype pQ] [Fintype kR] [Fintype kQ] [DecidableEq kQ] (P₀ P₁ : Matrix pR pQ K) (B₀ B₁ : Matrix pR kR K) (C₀ C₁ : Matrix kQ pQ K)
    (hB1 : Function.Injective B₁.mulVec) (G₁ : Matrix pQ kQ K) (hG₁ : C₁ * G₁ = 1) :
    ∀ (D : ℕ) (A : Matrix pR kQ K[X]) (W : Matrix kR pQ K[X]),
      chartMat P₀ P₁ = A * chartMat C₀ C₁ + chartMat B₀ B₁ * W →
      (∀ N, D < N → A.map (fun p => p.coeff N) = 0) →
      (∀ N, D < N → W.map (fun p => p.coeff N) = 0) →
      ∃ (A₀ : Matrix pR kQ K) (W₀ : Matrix kR pQ K), P₀ = A₀ * C₀ + B₀ * W₀ ∧ P₁ = A₀ * C₁ + B₁ * W₀ := by
  intro D
  induction D with
  | zero =>
    intro A W hid hA hW
    refine ⟨A.map (fun p => p.coeff 0), W.map (fun p => p.coeff 0), ?_, ?_⟩
    · have h := congrArg (fun M => M.map (fun p => p.coeff 0)) hid
      rwa [chartMat_coeff_zero, map_add_coeff, coeff_mul_chart_zero, coeff_chart_mul_zero] at h
    · have h := congrArg (fun M => M.map (fun p => p.coeff (0 + 1))) hid
      rw [map_add_coeff, coeff_mul_chart_succ, coeff_chart_mul_succ, hA (0 + 1) (by omega),
        hW (0 + 1) (by omega), Matrix.zero_mul, Matrix.mul_zero] at h
      simp only [zero_add] at h
      rw [← h]
      exact (chartMat_coeff_one P₀ P₁).symm
  | succ D ih =>
    intro A W hid hA hW
    obtain ⟨A', W', hid', hA', hW'⟩ := reduce_step P₀ P₁ B₀ B₁ C₀ C₁ hB1 G₁ hG₁ D A W hid hA hW
    exact ih A' W' hid' hA' hW'

/-- **Existence on a pencil.** If `B`, `C` have constant full rank on `ℙ¹` and `P(ker C) ⊆ im B` on the chart
`s = 1`, then `P₀ = A C₀ + B₀ W` and `P₁ = A C₁ + B₁ W` for constant `A`, `W`. -/
theorem pencil_exists [IsAlgClosed K] [Fintype pR] [Fintype pQ] [Fintype kR] [Fintype kQ]
    (P₀ P₁ : Matrix pR pQ K) (B₀ B₁ : Matrix pR kR K) (C₀ C₁ : Matrix kQ pQ K)
    (hB : ∀ s r : K, (s ≠ 0 ∨ r ≠ 0) → Function.Injective (s • B₀ + r • B₁).mulVec)
    (hC : ∀ s r : K, (s ≠ 0 ∨ r ≠ 0) → Function.Injective (s • C₀ + r • C₁)ᵀ.mulVec)
    (hK : ∀ c : K, ∀ v : pQ → K, (C₀ + c • C₁) *ᵥ v = 0 → ∃ w, (P₀ + c • P₁) *ᵥ v = (B₀ + c • B₁) *ᵥ w) :
    ∃ (A : Matrix pR kQ K) (W : Matrix kR pQ K), P₀ = A * C₀ + B₀ * W ∧ P₁ = A * C₁ + B₁ * W := by
  classical
  obtain ⟨L, hL⟩ := exists_poly_left_inv (chartMat B₀ B₁) (fun c => by
    rw [chartMat_eval]
    simpa using hB 1 c (Or.inl one_ne_zero))
  obtain ⟨G, hG⟩ := exists_poly_right_inv (chartMat C₀ C₁) (fun c => by
    rw [chartMat_eval]
    simpa using hC 1 c (Or.inl one_ne_zero))
  have hB1 : Function.Injective B₁.mulVec := by simpa using hB 0 1 (Or.inr one_ne_zero)
  obtain ⟨G₁, hG₁⟩ := exists_right_inv C₁ (by simpa using hC 0 1 (Or.inr one_ne_zero))
  have hloc : chartMat P₀ P₁ = (chartMat P₀ P₁ * G) * chartMat C₀ C₁ +
      chartMat B₀ B₁ * (L * chartMat P₀ P₁ * (1 - G * chartMat C₀ C₁)) := by
    apply polyMat_ext
    intro c
    have hL' : L.map (evalRingHom c) * (chartMat B₀ B₁).map (evalRingHom c) = 1 := by
      rw [← Matrix.map_mul, hL, map_one_hom]
    have hG' : (chartMat C₀ C₁).map (evalRingHom c) * G.map (evalRingHom c) = 1 := by
      rw [← Matrix.map_mul, hG, map_one_hom]
    simp only [map_add_hom, map_sub_hom, map_one_hom, Matrix.map_mul]
    apply local_decomp _ _ _ _ _ hL' hG'
    intro v hv
    rw [chartMat_eval] at hv
    rw [chartMat_eval, chartMat_eval]
    exact hK c v hv
  obtain ⟨DA, hDA⟩ := exists_coeff_bound (chartMat P₀ P₁ * G)
  obtain ⟨DW, hDW⟩ := exists_coeff_bound (L * chartMat P₀ P₁ * (1 - G * chartMat C₀ C₁))
  exact reduce_all P₀ P₁ B₀ B₁ C₀ C₁ hB1 G₁ hG₁ (max DA DW) _ _ hloc
    (fun N hN => hDA N (lt_of_le_of_lt (le_max_left _ _) hN))
    (fun N hN => hDW N (lt_of_le_of_lt (le_max_right _ _) hN))

end Pencil

end PaperVI
