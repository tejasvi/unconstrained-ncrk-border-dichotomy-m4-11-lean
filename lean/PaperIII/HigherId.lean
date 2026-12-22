module

public import PaperIII.Defs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Higher-order identities `R Pᵏ Q ≡ 0` (Lemma 3.1 (1))

Let `B = (P Q; R S)` with `P` of size `r × r`, and suppose `rank (diag(I_r, 0) + u B) ≤ r` for every
`u` in an infinite field `K` (for instance `B` and `A = diag(I_r, 0)` lie in a matrix space of
commutative rank `r`). Then `S = 0` and `R Pᵏ Q = 0` for every `k ≥ 0`.

Proof: for each row `i` and column `j` of the bottom-left / top-right blocks, the bordered
`(r + 1) × (r + 1)` minor of `diag(I_r, 0) + u B` vanishes for every `u`, hence as a polynomial in
`u`, hence over `K⟦X⟧`. There `I + X P` is invertible with inverse `∑ₖ (−X)ᵏ Pᵏ`, and the Schur
complement gives `S_{ij} = X ∑ₖ (−1)ᵏ Xᵏ (R Pᵏ Q)_{ij}`; comparing coefficients gives the claim.
(The paper extracts the same coefficients from the adjugate of `t I + P`.)

* `block_S_RPkQ` — the matrix statement; with `k = 0` it contains `S = 0 ∧ R Q = 0`.
* `higher_id` — Lemma 3.1 (1) for a subspace `L` with `diag(I_r, 0) ∈ L` and `crk L = r`.
-/

@[expose] public section

namespace PaperIII

open Matrix Polynomial

variable {K : Type*} [Field K] {r : ℕ} {m' n' : Type*} [Fintype n']

/-- Rows `1, …, r` and row `i` of the bottom block. -/
def rowSel (i : m') : Fin r ⊕ Unit → Fin r ⊕ m' := Sum.elim Sum.inl (fun _ => Sum.inr i)

/-- Columns `1, …, r` and column `j` of the right block. -/
def colSel (j : n') : Fin r ⊕ Unit → Fin r ⊕ n' := Sum.elim Sum.inl (fun _ => Sum.inr j)

/-- The bordered minors vanish. -/
theorem det_bordered_eq_zero (P : Matrix (Fin r) (Fin r) K) (Q : Matrix (Fin r) n' K)
    (R : Matrix m' (Fin r) K) (S : Matrix m' n' K)
    (h : ∀ u : K, (Matrix.fromBlocks 1 0 0 0 + u • Matrix.fromBlocks P Q R S).rank ≤ r)
    (i : m') (j : n') (u : K) :
    ((Matrix.fromBlocks 1 0 0 0 + u • Matrix.fromBlocks P Q R S).submatrix (rowSel i)
      (colSel j)).det = 0 := by
  by_contra hne
  have h1 := rank_submatrix_le (Matrix.fromBlocks 1 0 0 0 + u • Matrix.fromBlocks P Q R S)
    (rowSel (r := r) i) (colSel j)
  have h2 := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  rw [h2] at h1
  have h3 := h u
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1
  omega

/-- The bordered matrix with the parameter as an indeterminate. -/
noncomputable def bordPoly (P : Matrix (Fin r) (Fin r) K) (Q : Matrix (Fin r) n' K)
    (R : Matrix m' (Fin r) K) (S : Matrix m' n' K) (i : m') (j : n') :
    Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) K[X] :=
  Matrix.fromBlocks (Matrix.of fun a b => (if a = b then 1 else 0) + X * C (P a b))
    (Matrix.of fun a _ => X * C (Q a j)) (Matrix.of fun _ b => X * C (R i b))
    (Matrix.of fun _ _ => X * C (S i j))

omit [Fintype n'] in
theorem bordPoly_eval (P : Matrix (Fin r) (Fin r) K) (Q : Matrix (Fin r) n' K)
    (R : Matrix m' (Fin r) K) (S : Matrix m' n' K) (i : m') (j : n') (u : K) :
    (bordPoly P Q R S i j).map (eval u) =
      (Matrix.fromBlocks 1 0 0 0 + u • Matrix.fromBlocks P Q R S).submatrix (rowSel i)
        (colSel j) := by
  refine Matrix.ext fun a b => ?_
  rcases a with a | a <;> rcases b with b | b <;>
    simp [bordPoly, rowSel, colSel, Matrix.one_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, apply_ite (eval u)] <;>
    ring

theorem det_bordPoly (P : Matrix (Fin r) (Fin r) K) (Q : Matrix (Fin r) n' K)
    (R : Matrix m' (Fin r) K) (S : Matrix m' n' K) [Infinite K]
    (h : ∀ u : K, (Matrix.fromBlocks 1 0 0 0 + u • Matrix.fromBlocks P Q R S).rank ≤ r)
    (i : m') (j : n') : (bordPoly P Q R S i j).det = 0 := by
  refine Polynomial.funext fun u => ?_
  rw [eval_zero, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, coe_evalRingHom,
    bordPoly_eval]
  exact det_bordered_eq_zero P Q R S h i j u

/-- `I + X P` over `K⟦X⟧`. -/
noncomputable def onePX (P : Matrix (Fin r) (Fin r) K) : Matrix (Fin r) (Fin r) (PowerSeries K) :=
  1 + (PowerSeries.X : PowerSeries K) • P.map PowerSeries.C

/-- The column block `X Q_{·j}` over `K⟦X⟧`. -/
noncomputable def colQ (Q : Matrix (Fin r) n' K) (j : n') : Matrix (Fin r) Unit (PowerSeries K) :=
  Matrix.of fun a _ => (PowerSeries.X : PowerSeries K) * PowerSeries.C (Q a j)

/-- The row block `X R_{i·}` over `K⟦X⟧`. -/
noncomputable def rowR (R : Matrix m' (Fin r) K) (i : m') : Matrix Unit (Fin r) (PowerSeries K) :=
  Matrix.of fun _ b => (PowerSeries.X : PowerSeries K) * PowerSeries.C (R i b)

/-- The corner `X S_{ij}` over `K⟦X⟧`. -/
noncomputable def cornS (S : Matrix m' n' K) (i : m') (j : n') : Matrix Unit Unit (PowerSeries K) :=
  Matrix.of fun _ _ => (PowerSeries.X : PowerSeries K) * PowerSeries.C (S i j)

/-- The bordered matrix over `K⟦X⟧`. -/
noncomputable def bordPS (P : Matrix (Fin r) (Fin r) K) (Q : Matrix (Fin r) n' K)
    (R : Matrix m' (Fin r) K) (S : Matrix m' n' K) (i : m') (j : n') :
    Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) (PowerSeries K) :=
  Matrix.fromBlocks (onePX P) (colQ Q j) (rowR R i) (cornS S i j)

theorem det_bordPS (P : Matrix (Fin r) (Fin r) K) (Q : Matrix (Fin r) n' K)
    (R : Matrix m' (Fin r) K) (S : Matrix m' n' K) [Infinite K]
    (h : ∀ u : K, (Matrix.fromBlocks 1 0 0 0 + u • Matrix.fromBlocks P Q R S).rank ≤ r)
    (i : m') (j : n') : (bordPS P Q R S i j).det = 0 := by
  have e : bordPS P Q R S i j =
      (Polynomial.coeToPowerSeries.ringHom (R := K)).mapMatrix (bordPoly P Q R S i j) := by
    refine Matrix.ext fun a b => ?_
    rcases a with a | a <;> rcases b with b | b <;>
      simp [bordPS, bordPoly, onePX, colQ, rowR, cornS, Matrix.one_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        apply_ite (fun p : K[X] => (p : PowerSeries K)), Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_one, Polynomial.coe_zero] <;>
      ring
  rw [e, ← RingHom.map_det, det_bordPoly P Q R S h i j, map_zero]

/-- The inverse of `I + X P`: the matrix with entries `∑ₖ ((−P)ᵏ)_{ab} Xᵏ`. -/
noncomputable def neumann (P : Matrix (Fin r) (Fin r) K) : Matrix (Fin r) (Fin r) (PowerSeries K) :=
  fun a b => PowerSeries.mk fun k => ((-P) ^ k) a b

theorem one_add_mul_neumann (P : Matrix (Fin r) (Fin r) K) :
    (onePX P) * neumann P = 1 := by
  refine Matrix.ext fun a b => ?_
  refine PowerSeries.ext fun k => ?_
  rw [onePX, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, map_add, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply]
  rcases k with _ | k
  · simp [neumann, Matrix.one_apply]
  · have h1 : PowerSeries.coeff (k + 1) ((1 : Matrix (Fin r) (Fin r) (PowerSeries K)) a b) = 0 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp [PowerSeries.coeff_one]
    rw [h1, PowerSeries.coeff_succ_X_mul, map_sum]
    simp only [Matrix.map_apply, PowerSeries.coeff_C_mul, neumann, PowerSeries.coeff_mk]
    rw [pow_succ', Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply]
    simp

theorem invOf_eq_neumann (P : Matrix (Fin r) (Fin r) K)
    [Invertible (onePX P)] :
    ⅟(onePX P) = neumann P :=
  invOf_eq_right_inv (one_add_mul_neumann P)

theorem isUnit_det_one_add (P : Matrix (Fin r) (Fin r) K) :
    IsUnit (onePX P).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have e : PowerSeries.coeff 0 (onePX P).det =
      ((PowerSeries.constantCoeff (R := K)).mapMatrix (onePX P)).det := by
    rw [← RingHom.map_det, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [e]
  have e2 : (PowerSeries.constantCoeff (R := K)).mapMatrix (onePX P) = 1 := by
    refine Matrix.ext fun a b => ?_
    simp [onePX, Matrix.one_apply, apply_ite (PowerSeries.constantCoeff (R := K))]
  rw [e2, det_one]
  exact isUnit_one

/-- **The matrix form of Lemma 3.1 (1).** -/
theorem block_S_RPkQ [Infinite K] (P : Matrix (Fin r) (Fin r) K) (Q : Matrix (Fin r) n' K)
    (R : Matrix m' (Fin r) K) (S : Matrix m' n' K)
    (h : ∀ u : K, (Matrix.fromBlocks 1 0 0 0 + u • Matrix.fromBlocks P Q R S).rank ≤ r) :
    S = 0 ∧ ∀ k : ℕ, R * P ^ k * Q = 0 := by
  -- for each `i`, `j`: `S i j = 0` and `(R * (-P)^k * Q) i j = 0`
  have key : ∀ i j, S i j = 0 ∧ ∀ k : ℕ, (R * (-P) ^ k * Q) i j = 0 := by
    intro i j
    have hdet := det_bordPS P Q R S h i j
    have hu := isUnit_det_one_add P
    let _inst : Invertible (onePX P) := Matrix.invertibleOfIsUnitDet _ hu
    rw [bordPS, det_fromBlocks₁₁, invOf_eq_neumann, det_unique (n := Unit)] at hdet
    have hs := (mul_eq_zero.mp hdet).resolve_left hu.ne_zero
    simp only [Matrix.sub_apply, Matrix.mul_apply, colQ, rowR, cornS, Matrix.of_apply] at hs
    set E : PowerSeries K :=
      ∑ a, ∑ c, PowerSeries.C (R i c) * neumann P c a * PowerSeries.C (Q a j) with hE
    have hsum : (∑ a, (∑ c, (PowerSeries.X : PowerSeries K) * PowerSeries.C (R i c) * neumann P c a) *
        ((PowerSeries.X : PowerSeries K) * PowerSeries.C (Q a j))) =
        (PowerSeries.X : PowerSeries K) * PowerSeries.X * E := by
      rw [hE, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hsum] at hs
    have hs' : (PowerSeries.X : PowerSeries K) * (PowerSeries.C (S i j) - PowerSeries.X * E) = 0 := by
      linear_combination hs
    have hX := (mul_eq_zero.mp hs').resolve_left PowerSeries.X_ne_zero
    have hCE : PowerSeries.C (S i j) = PowerSeries.X * E := sub_eq_zero.mp hX
    have hk : ∀ k : ℕ, PowerSeries.coeff k E = (R * (-P) ^ k * Q) i j := by
      intro k
      simp only [hE, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, neumann,
        PowerSeries.coeff_mk, Matrix.mul_apply, Finset.sum_mul]
    refine ⟨?_, fun k => ?_⟩
    · have := congrArg (PowerSeries.coeff 0) hCE
      rwa [PowerSeries.coeff_C, ite_eq_left rfl, PowerSeries.coeff_zero_X_mul] at this
    · have := congrArg (PowerSeries.coeff (k + 1)) hCE
      rw [PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero k), PowerSeries.coeff_succ_X_mul, hk] at this
      exact this.symm
  refine ⟨Matrix.ext fun i j => (key i j).1, fun k => ?_⟩
  ext i j
  rcases Nat.even_or_odd k with hk | hk
  · have := (key i j).2 k
    rwa [hk.neg_pow] at this
  · have := (key i j).2 k
    rw [hk.neg_pow, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, neg_eq_zero] at this
    simpa using this

variable {m n : Type*} [Fintype n]

/-- **Lemma 3.1 (1).** If `diag(I_r, 0) ∈ L` and `crk L = r` over an infinite field, then every `B ∈ L`
has `S(B) = 0` and `R(B) P(B)ᵏ Q(B) = 0` for all `k ≥ 0`. -/
theorem higher_id [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K}
    (hB : B ∈ L) :
    B.toBlocks₂₂ = 0 ∧ ∀ k : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ k * B.toBlocks₁₂ = 0 := by
  refine block_S_RPkQ _ _ _ _ fun u => ?_
  rw [Matrix.fromBlocks_toBlocks]
  exact (rank_le_crk L (L.add_mem hA (L.smul_mem u hB))).trans hcrk.le

end PaperIII

end
