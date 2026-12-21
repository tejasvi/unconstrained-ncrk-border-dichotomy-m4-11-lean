/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.NcrkTransport
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Block

/-!
# The block lemma: `S ≡ 0` and `R Q ≡ 0` (`main.tex` lines 463–467)

Let `A = diag(I_r, 0)` and `B = [[P, Q], [R, S]]` with `rank(A + u B) ≤ r` for every `u` in an
infinite field `K` (for instance `A, B ∈ L` and `crk L = r`). Then `S = 0` and `R Q = 0`
(`main.tex` line 467; the paper reads off the `t^r`- and `t^{r-1}`-coefficients of an
`(r+1) × (r+1)` minor of `t A + B`).

Here the Schur complement of the invertible block `I + u P` gives `S = u R (I + uP)⁻¹ Q` for all but
finitely many `u` (`schur_of_rank_le`); multiplying by `det(I + uP)` gives polynomial identities in
`u` whose constant terms are `S = 0` and then `R Q = 0` (`block_S_RQ`).
-/

open scoped BigOperators Matrix Polynomial
open Module Polynomial

namespace TensorRanksII

section Schur

variable {K : Type*} [Field K] {r : ℕ} {m' n' : Type*} [Fintype m'] [Fintype n']

omit [Fintype m'] in
/-- **Schur step**: if `fromBlocks T B C D` has rank `≤ r` and the `r × r` block `T` is invertible,
then `D = C T⁻¹ B`. -/
lemma schur_of_rank_le (T : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) n' K)
    (C : Matrix m' (Fin r) K) (D : Matrix m' n' K) (hT : T.det ≠ 0)
    (hrank : (Matrix.fromBlocks T B C D).rank ≤ r) : D = C * T⁻¹ * B := by
  classical
  ext i j
  have hsub : Matrix.fromBlocks T (B.submatrix id fun _ : Unit => j)
      (C.submatrix (fun _ : Unit => i) id) (D.submatrix (fun _ : Unit => i) fun _ : Unit => j) =
      (Matrix.fromBlocks T B C D).submatrix (Sum.map id fun _ => i) (Sum.map id fun _ => j) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> rfl
  have hNr : (Matrix.fromBlocks T (B.submatrix id fun _ : Unit => j)
      (C.submatrix (fun _ : Unit => i) id)
      (D.submatrix (fun _ : Unit => i) fun _ : Unit => j)).rank ≤ r := by
    rw [hsub]; exact (Matrix.rank_submatrix_le _ _ _).trans hrank
  have hdetN : (Matrix.fromBlocks T (B.submatrix id fun _ : Unit => j)
      (C.submatrix (fun _ : Unit => i) id)
      (D.submatrix (fun _ : Unit => i) fun _ : Unit => j)).det = 0 := by
    by_contra h
    have h1 := Matrix.rank_of_det_ne_zero h
    rw [h1, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hNr
    omega
  have : Invertible T := Matrix.invertibleOfIsUnitDet T (isUnit_iff_ne_zero.mpr hT)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv] at hdetN
  rcases mul_eq_zero.mp hdetN with h | h
  · exact absurd h hT
  · rw [Matrix.det_unique, Matrix.sub_apply, sub_eq_zero] at h
    refine h.trans ?_
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]

end Schur

section Core

variable {K : Type*} [Field K] {r : ℕ} {m' n' : Type*} [Fintype m'] [Fintype n']

omit [Fintype m'] [Fintype n'] in
lemma map_one_add_X_smul (P : Matrix (Fin r) (Fin r) K) (u : K) :
    (1 + (X : K[X]) • P.map C).map (evalRingHom u) = 1 + u • P := by
  ext a b
  by_cases hab : a = b <;> simp [hab] <;> exact mul_comm _ _

omit [Fintype m'] [Fintype n'] in
lemma eval_det_one_add_X_smul (P : Matrix (Fin r) (Fin r) K) (u : K) :
    eval u (1 + (X : K[X]) • P.map C).det = (1 + u • P).det := by
  rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, map_one_add_X_smul]

omit [Fintype m'] [Fintype n'] in
lemma eval_adj_entry (P : Matrix (Fin r) (Fin r) K) (R : Matrix m' (Fin r) K)
    (Q : Matrix (Fin r) n' K) (u : K) (i : m') (j : n') :
    eval u ((R.map C * (1 + (X : K[X]) • P.map C).adjugate * Q.map C) i j) =
      (R * (1 + u • P).adjugate * Q) i j := by
  have hA : (1 + (X : K[X]) • P.map C).adjugate.map (evalRingHom u) = (1 + u • P).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply,
      map_one_add_X_smul]
  have hR : (R.map C).map (evalRingHom u) = R := by ext; simp
  have hQ : (Q.map C).map (evalRingHom u) = Q := by ext; simp
  have h1 : eval u ((R.map C * (1 + (X : K[X]) • P.map C).adjugate * Q.map C) i j) =
      ((R.map C * (1 + (X : K[X]) • P.map C).adjugate * Q.map C).map (evalRingHom u)) i j := by
    simp only [Matrix.map_apply, coe_evalRingHom]
  rw [h1, Matrix.map_mul, Matrix.map_mul, hR, hA, hQ]

omit [Fintype m'] [Fintype n'] in
lemma fromBlocks_one_add_smul (P : Matrix (Fin r) (Fin r) K) (Q : Matrix (Fin r) n' K)
    (R : Matrix m' (Fin r) K) (S : Matrix m' n' K) (u : K) :
    Matrix.fromBlocks 1 0 0 0 + u • Matrix.fromBlocks P Q R S =
      Matrix.fromBlocks (1 + u • P) (u • Q) (u • R) (u • S) := by
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_add, zero_add, zero_add, zero_add]

omit [Fintype m'] in
/-- **The block lemma** (`main.tex` line 467): if `rank(diag(I_r, 0) + u [[P, Q], [R, S]]) ≤ r` for
every `u` in an infinite field, then `S = 0` and `R Q = 0`. -/
theorem block_S_RQ [Infinite K] (P : Matrix (Fin r) (Fin r) K) (Q : Matrix (Fin r) n' K)
    (R : Matrix m' (Fin r) K) (S : Matrix m' n' K)
    (h : ∀ u : K, (Matrix.fromBlocks 1 0 0 0 + u • Matrix.fromBlocks P Q R S).rank ≤ r) :
    S = 0 ∧ R * Q = 0 := by
  classical
  set χ : K[X] := (1 + (X : K[X]) • P.map C).det with hχdef
  have hχ0 : eval 0 χ = 1 := by
    rw [hχdef, eval_det_one_add_X_smul, zero_smul, add_zero, Matrix.det_one]
  have hχ : χ ≠ 0 := fun h => by rw [h, eval_zero] at hχ0; exact zero_ne_one hχ0
  set G : Set K := {u | u ≠ 0 ∧ eval u χ ≠ 0} with hGdef
  have hG : G.Infinite := by
    have hfin : ({0} ∪ {x | IsRoot χ x} : Set K).Finite :=
      (Set.finite_singleton 0).union (finite_setOfPred_isRoot hχ)
    refine (hfin.infinite_compl).mono fun u hu => ?_
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      not_or, IsRoot.def] at hu
    exact ⟨hu.1, hu.2⟩
  have hdetG : ∀ u ∈ G, (1 + u • P).det ≠ 0 := fun u hu => by
    rw [← eval_det_one_add_X_smul]; exact hu.2
  -- for `u ∈ G`: `S = u • (R (1 + uP)⁻¹ Q)`
  have hkey : ∀ u ∈ G, S = u • (R * (1 + u • P)⁻¹ * Q) := fun u hu => by
    have hs := schur_of_rank_le (1 + u • P) (u • Q) (u • R) (u • S) (hdetG u hu)
      (by rw [← fromBlocks_one_add_smul]; exact h u)
    have e : u • R * (1 + u • P)⁻¹ * (u • Q) = u • (u • (R * (1 + u • P)⁻¹ * Q)) := by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
    rw [e] at hs
    exact smul_right_injective _ hu.1 hs
  -- inverse via adjugate
  have hinv : ∀ u : K, R * (1 + u • P)⁻¹ * Q =
      ((1 + u • P).det)⁻¹ • (R * (1 + u • P).adjugate * Q) := fun u => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul]
  have hS : S = 0 := by
    ext i j
    set φ : K[X] := (R.map C * (1 + (X : K[X]) • P.map C).adjugate * Q.map C) i j with hφ
    set ψ : K[X] := Polynomial.C (S i j) * χ - X * φ with hψ
    have hroots : G ⊆ {x | IsRoot ψ x} := by
      intro u hu
      have hdet := hdetG u hu
      have h1 := congrFun (congrFun (hkey u hu) i) j
      rw [hinv u] at h1
      simp only [Matrix.smul_apply, smul_eq_mul] at h1
      have e : u * (((1 + u • P).det)⁻¹ * (R * (1 + u • P).adjugate * Q) i j) *
          (1 + u • P).det = u * (R * (1 + u • P).adjugate * Q) i j := by
        rw [mul_assoc, mul_comm (((1 + u • P).det)⁻¹ * _) ((1 + u • P).det), ← mul_assoc
          ((1 + u • P).det), mul_inv_cancel₀ hdet, one_mul]
      show eval u ψ = 0
      rw [hψ, eval_sub, eval_mul, eval_mul, eval_C, eval_X, hφ, eval_adj_entry, hχdef,
        eval_det_one_add_X_smul, h1, e, sub_self]
    have hψ0 : ψ = 0 := eq_zero_of_infinite_isRoot ψ (hG.mono hroots)
    have h2 := congrArg (eval 0) hψ0
    rw [hψ, eval_sub, eval_mul, eval_C, hχ0, eval_mul, eval_X, zero_mul, sub_zero, mul_one,
      eval_zero] at h2
    simpa using h2
  refine ⟨hS, ?_⟩
  ext i j
  set φ : K[X] := (R.map C * (1 + (X : K[X]) • P.map C).adjugate * Q.map C) i j with hφ
  have hroots : G ⊆ {x | IsRoot φ x} := by
    intro u hu
    have hdet := hdetG u hu
    have h1 := congrFun (congrFun (hkey u hu) i) j
    rw [hinv u, hS] at h1
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h1
    show eval u φ = 0
    rw [hφ, eval_adj_entry]
    rcases mul_eq_zero.mp h1.symm with h3 | h3
    · exact absurd h3 hu.1
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd (inv_eq_zero.mp h4) hdet
      · exact h4
  have hφ0 : φ = 0 := eq_zero_of_infinite_isRoot φ (hG.mono hroots)
  have h2 := congrArg (eval 0) hφ0
  rw [hφ, eval_adj_entry, zero_smul, add_zero, Matrix.adjugate_one, Matrix.mul_one,
    eval_zero] at h2
  simpa using h2

end Core

end TensorRanksII
