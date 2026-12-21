/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.MultilinDefs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Rank and minors

* `exists_submatrix_det_ne_zero`: a matrix of rank `r` over a field has an `r × r` minor that is
  nonzero.
* `rank_map_ringHom`: rank is unchanged by a field extension (or any ring map between fields).
* `rankAt_le_CR`: specialisation does not increase rank, `rank_F M(p) ≤ CR(M)`; more generally
  `rank_F M(p) ≤ CR(M[p_S])` (`rankAt_le_CR_pevalM`).
* `CR_pevalM_univ`: `CR(M[p_{[d]}]) = rank_F M(p)`.
-/

open scoped BigOperators Matrix
open MvPolynomial Module

namespace PaperIV

section Generic

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- A nonzero `k × k` minor gives rank `≥ k`. -/
lemma le_rank_of_submatrix_det_ne_zero (A : Matrix m n K) {k : ℕ} (f : Fin k → m) (g : Fin k → n)
    (h : (A.submatrix f g).det ≠ 0) : k ≤ A.rank := by
  have h1 := Matrix.rank_of_det_ne_zero h
  rw [Fintype.card_fin] at h1
  rw [← h1]
  exact Matrix.rank_submatrix_le _ _ _

omit [DecidableEq m] [DecidableEq n] in
/-- **A rank-`r` matrix has a nonzero `r × r` minor.** -/
theorem exists_submatrix_det_ne_zero (A : Matrix m n K) :
    ∃ (f : Fin A.rank → m) (g : Fin A.rank → n), (A.submatrix f g).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  set B : Matrix m κ K := A.submatrix id a with hB
  have hBrank : B.rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have : B.col = A.col ∘ a := rfl
    rw [this, finrank_span_eq_card hli]
  obtain ⟨κ', b, hb, hspan', hli'⟩ := exists_linearIndependent' K B.row
  have : Finite κ' := Finite.of_injective b hb
  let _ : Fintype κ' := Fintype.ofFinite κ'
  have hcard' : Fintype.card κ' = A.rank := by
    rw [← hcard, ← hBrank, Matrix.rank_eq_finrank_span_row, ← hspan', finrank_span_eq_card hli']
  let e : Fin A.rank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let e' : Fin A.rank ≃ κ' := (Fintype.equivFinOfCardEq hcard').symm
  refine ⟨b ∘ e', a ∘ e, fun hdet => ?_⟩
  obtain ⟨v, hv, hvM⟩ := (Matrix.exists_vecMul_eq_zero_iff).mpr hdet
  -- `v` gives a vanishing combination of the independent rows `B (b i)`
  apply hv
  have hcomb : ∑ i, v (e'.symm i) • (B.row ∘ b) i = 0 := by
    funext x
    have := congrFun hvM (e.symm x)
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
      Pi.zero_apply, Equiv.apply_symm_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    refine Fintype.sum_equiv e'.symm _ _ fun i => ?_
    simp [hB, e']
  have := Fintype.linearIndependent_iff.mp hli' (fun i => v (e'.symm i)) hcomb
  funext j
  have h2 := this (e' j)
  simpa using h2

omit [DecidableEq m] [DecidableEq n] in
/-- Rank is unchanged by a ring map between fields. -/
theorem rank_map_ringHom {L : Type*} [Field L] (φ : K →+* L) (A : Matrix m n K) :
    (A.map φ).rank = A.rank := by
  apply le_antisymm
  · obtain ⟨f, g, h⟩ := exists_submatrix_det_ne_zero (A.map φ)
    refine le_rank_of_submatrix_det_ne_zero A f g fun h0 => h ?_
    have : (A.map φ).submatrix f g = (A.submatrix f g).map φ := rfl
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  · obtain ⟨f, g, h⟩ := exists_submatrix_det_ne_zero A
    refine le_rank_of_submatrix_det_ne_zero (A.map φ) f g ?_
    have : (A.map φ).submatrix f g = (A.submatrix f g).map φ := rfl
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero φ).mpr h

end Generic

section CR

variable {d : ℕ} {n : Fin d → ℕ} {F : Type*} [Field F] {a b : Type*} [Fintype a] [Fintype b]

/-- **Specialisation does not increase rank**: `rank_F M(p) ≤ CR(M)`. -/
theorem rankAt_le_CR (M : Matrix a b (MvPolynomial (Var n) F)) (p : Var n → F) :
    rankAt M p ≤ CR M := by
  obtain ⟨f, g, h⟩ := exists_submatrix_det_ne_zero (M.map (eval p))
  refine le_rank_of_submatrix_det_ne_zero _ f g ?_
  have h1 : ((M.map (eval p)).submatrix f g).det = eval p (M.submatrix f g).det := by
    rw [show (M.map (eval p)).submatrix f g = (M.submatrix f g).map (eval p) from rfl,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have h2 : (M.submatrix f g).det ≠ 0 := fun h0 => h (by rw [h1, h0, map_zero])
  change (((algebraMap (MvPolynomial (Var n) F) (FractionRing (MvPolynomial (Var n) F))).mapMatrix
    (M.submatrix f g)).det ≠ 0)
  rw [← RingHom.map_det]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr h2

/-- `rank_F M(p) ≤ CR(M[p_S])`. -/
theorem rankAt_le_CR_pevalM (M : Matrix a b (MvPolynomial (Var n) F)) (S : Finset (Fin d))
    (p : Var n → F) : rankAt M p ≤ CR (pevalM S p M) := by
  have : rankAt M p = rankAt (pevalM S p M) p := by
    unfold rankAt pevalM
    congr 1
    exact Matrix.ext fun x y => (eval_evalS S p (M x y)).symm
  rw [this]
  exact rankAt_le_CR _ p

/-- `CR(M[p_{[d]}]) = rank_F M(p)`. -/
theorem CR_pevalM_univ (M : Matrix a b (MvPolynomial (Var n) F)) (p : Var n → F) :
    CR (pevalM Finset.univ p M) = rankAt M p := by
  have h : (pevalM Finset.univ p M).map
      (algebraMap (MvPolynomial (Var n) F) (FractionRing (MvPolynomial (Var n) F))) =
      (M.map (eval p)).map ((algebraMap (MvPolynomial (Var n) F)
        (FractionRing (MvPolynomial (Var n) F))).comp C) := by
    refine Matrix.ext fun x y => ?_
    simp [pevalM, evalS_univ]
  unfold CR rankAt
  rw [h, rank_map_ringHom]

end CR

end PaperIV
