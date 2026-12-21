/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.RankMinor
import TensorRanksII.NcrkGBound

/-!
# Infrastructure for rank-4 rigidity (Paper IV Theorem 1.2)

* `rank_le_of_generic`: over an infinite field, if `rank f(X) ≤ j` whenever `rank g(X) ≥ k`, and
  `rank g(X₀) ≥ k` for one `X₀`, then `rank f(X) ≤ j` for every `X` (`f`, `g` linear in `X`). This is the
  "generic point" argument used throughout `main.tex` Section 3: the condition `rank g(X) ≥ k` holds on a
  nonempty Zariski-open set and `rank f(X) ≤ j` is Zariski-closed.
-/

open scoped BigOperators Matrix
open Polynomial

namespace PaperIV

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The determinant of a minor of `A + u • B` as a polynomial in `u`. -/
noncomputable def minorPoly {p q : Type*} {s : ℕ} (A B : Matrix p q K) (I : Fin s → p) (J : Fin s → q) :
    K[X] :=
  ((A.map C + (X : K[X]) • B.map C).submatrix I J).det

lemma eval_minorPoly {p q : Type*} {s : ℕ} (A B : Matrix p q K) (I : Fin s → p) (J : Fin s → q) (u : K) :
    (minorPoly A B I J).eval u = ((A + u • B).submatrix I J).det := by
  unfold minorPoly
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  refine Matrix.ext fun x y => ?_
  simp [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X, smul_eq_mul]
  ring

lemma minorPoly_ne_zero {p q : Type*} {s : ℕ} {A : Matrix p q K} (B : Matrix p q K) {I : Fin s → p}
    {J : Fin s → q} (h : (A.submatrix I J).det ≠ 0) : minorPoly A B I J ≠ 0 := by
  intro h0
  apply h
  have := eval_minorPoly A B I J 0
  rw [h0, eval_zero, zero_smul, add_zero] at this
  exact this.symm

/-- **Genericity.** Over an infinite field: if `rank f(X) ≤ j` whenever `rank g(X) ≥ k`, and
`rank g(X₀) ≥ k`, then `rank f(X) ≤ j` for all `X`. -/
theorem rank_le_of_generic [Infinite K] {p q p' q' : Type*} [Fintype p] [Fintype q] [Fintype p']
    [Fintype q'] (f : V →ₗ[K] Matrix p q K) (g : V →ₗ[K] Matrix p' q' K) {k j : ℕ} (X₀ : V)
    (h0 : k ≤ (g X₀).rank) (h : ∀ X, k ≤ (g X).rank → (f X).rank ≤ j) (X : V) : (f X).rank ≤ j := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨I, J, hIJ⟩ := exists_submatrix_det_ne_zero (g X₀)
  obtain ⟨I', J', hIJ'⟩ := exists_submatrix_det_ne_zero (f X)
  set P := minorPoly (g X₀) (g X) I J with hP
  set Q := minorPoly (f X) (f X₀) I' J' with hQ
  have hP0 : P ≠ 0 := minorPoly_ne_zero _ hIJ
  have hQ0 : Q ≠ 0 := minorPoly_ne_zero _ hIJ'
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset
    ({0} ∪ P.roots.toFinset ∪ Q.roots.toFinset.image (fun x => x⁻¹) : Finset K)
  simp only [Finset.mem_union, Finset.mem_singleton, Multiset.mem_toFinset, Finset.mem_image,
    not_or] at hu
  obtain ⟨⟨hu0, huP⟩, huQ⟩ := hu
  have hPu : P.eval u ≠ 0 := fun h' => huP ((mem_roots hP0).mpr h')
  have hQu : Q.eval u⁻¹ ≠ 0 := fun h' =>
    huQ ⟨u⁻¹, (mem_roots hQ0).mpr h', inv_inv u⟩
  -- `rank g(X₀ + u X) ≥ rank g(X₀) ≥ k`
  have hg : k ≤ (g (X₀ + u • X)).rank := by
    refine h0.trans (le_rank_of_submatrix_det_ne_zero _ I J ?_)
    rw [map_add, map_smul]
    rwa [hP, eval_minorPoly] at hPu
  -- `rank f(X₀ + u X) ≥ rank f(X) > j`
  have hf : (f X).rank ≤ (f (X₀ + u • X)).rank := by
    refine le_rank_of_submatrix_det_ne_zero _ I' J' ?_
    have e : f (X₀ + u • X) = u • (f X + u⁻¹ • f X₀) := by
      rw [map_add, map_smul, smul_add, smul_smul, mul_inv_cancel₀ hu0, one_smul, add_comm]
    have e2 : (u • (f X + u⁻¹ • f X₀)).submatrix I' J' = u • (f X + u⁻¹ • f X₀).submatrix I' J' := rfl
    rw [e, e2, Matrix.det_smul]
    refine mul_ne_zero (pow_ne_zero _ hu0) ?_
    rwa [hQ, eval_minorPoly] at hQu
  have := h _ hg
  omega

end PaperIV
