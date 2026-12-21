import MLNC.Spec4
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Roots

/-!
# Lemma 3.1(1): the block identities `S(B) = 0` and `R(B) P(B)^k Q(B) = 0`

Fix `B ∈ L`, a row `i` of `R(B)` and a column `j` of `Q(B)`. For every `u ∈ K`, `A + uB ∈ L` has rank `≤ r`, so its
`(r+1)`-minor on rows `{1, …, r, r+i}` and columns `{1, …, r, r+j}` vanishes. This minor is a polynomial in `u`
with infinitely many roots, hence zero, and so is its image in `K⟦u⟧`, the determinant of
`(1 + uP, u q; u ρ, u s)`. In `K⟦u⟧` the block `1 + uP` is invertible (its determinant has constant term `1`), and
the Schur complement gives `u (s − u ρ (1 + uP)⁻¹ q) = 0`. Hence `s = 0` (constant term) and
`ρ (1 + uP)⁻¹ q = 0`; since `(1 + uP)⁻¹ q` has coefficients `(−1)^k P^k q`, this gives `ρ P^k q = 0` for every
`k`.
-/

namespace MLNC

open Matrix

namespace HigherId

variable {K : Type} [Field K] {r : ℕ}

theorem sum_one_mul (v : Fin r → PowerSeries K) (a : Fin r) :
    ∑ c, PowerSeries.C ((1 : Matrix (Fin r) (Fin r) K) a c) * v c = v a := by
  rw [Finset.sum_eq_single a]
  · rw [Matrix.one_apply_eq, map_one, one_mul]
  · intro c _ hc
    rw [Matrix.one_apply_ne (Ne.symm hc), map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The coefficients of `v` with `(1 + uP) v = q` (constant `q`) are `(−1)^k P^k q`. -/
theorem coeff_solution (P : Matrix (Fin r) (Fin r) K) (q : Fin r → K) (v : Fin r → PowerSeries K)
    (hv : ∀ a, v a + PowerSeries.X * ∑ c, PowerSeries.C (P a c) * v c = PowerSeries.C (q a)) :
    ∀ k, (fun a => PowerSeries.coeff k (v a)) = (-1 : K) ^ k • ((P ^ k) *ᵥ q) := by
  intro k
  induction k with
  | zero =>
    funext a
    have h := congrArg (PowerSeries.coeff 0) (hv a)
    rw [map_add, PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_zero_C] at h
    simp [h]
  | succ k ih =>
    funext a
    have h := congrArg (PowerSeries.coeff (k + 1)) (hv a)
    rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero k)] at h
    have hsum : PowerSeries.coeff k (∑ c, PowerSeries.C (P a c) * v c) =
        ∑ c, P a c * PowerSeries.coeff k (v c) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun c _ => PowerSeries.coeff_C_mul _ _ _
    have e : ∀ c, PowerSeries.coeff k (v c) = (-1 : K) ^ k * (P ^ k *ᵥ q) c := fun c => by
      have := congrFun ih c
      simpa using this
    rw [hsum] at h
    simp only [e] at h
    have e2 : ∑ c, P a c * ((-1 : K) ^ k * (P ^ k *ᵥ q) c) = (-1 : K) ^ k * (P *ᵥ (P ^ k *ᵥ q)) a := by
      show _ = (-1 : K) ^ k * ∑ c, P a c * (P ^ k *ᵥ q) c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [e2] at h
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show P ^ (k + 1) = P * P ^ k from pow_succ' P k, ← Matrix.mulVec_mulVec, pow_succ]
    linear_combination h

/-- The identities for one row `i` of `R(B)` and one column `j` of `Q(B)`. -/
theorem key [Infinite K] {c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrank : ∀ M ∈ L, M.rank ≤ r)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) (i : Fin c) (j : Fin b) :
    B (Sum.inr i) (Sum.inr j) = 0 ∧ ∀ k : ℕ,
      (fun a => B (Sum.inr i) (Sum.inl a)) ⬝ᵥ ((B.toBlocks₁₁ ^ k) *ᵥ fun a => B (Sum.inl a) (Sum.inr j)) = 0 := by
  set A0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K := Matrix.fromBlocks 1 0 0 0 with hA0
  let f : Fin r ⊕ Unit → Fin r ⊕ Fin c := Sum.elim Sum.inl (fun _ => Sum.inr i)
  let g : Fin r ⊕ Unit → Fin r ⊕ Fin b := Sum.elim Sum.inl (fun _ => Sum.inr j)
  set P := B.toBlocks₁₁ with hP
  set q : Fin r → K := fun a => B (Sum.inl a) (Sum.inr j) with hq
  set ρ : Fin r → K := fun a => B (Sum.inr i) (Sum.inl a) with hρ
  set s := B (Sum.inr i) (Sum.inr j) with hs
  -- the minors vanish
  have h1 : ∀ u : K, ((A0 + u • B).submatrix f g).det = 0 := by
    intro u
    have hmem : A0 + u • B ∈ L := L.add_mem hA (L.smul_mem u hB)
    have hr := (rank_submatrix_le (A0 + u • B) f g).trans (hrank _ hmem)
    by_contra hdet
    have hu : IsUnit ((A0 + u • B).submatrix f g) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have := rank_of_isUnit _ hu
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at this
    omega
  -- as a polynomial in `u`
  let Mp : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) (Polynomial K) :=
    (A0.map (Polynomial.C : K →+* Polynomial K) + (Polynomial.X : Polynomial K) •
      B.map (Polynomial.C : K →+* Polynomial K)).submatrix f g
  have hev : ∀ u, Mp.map (Polynomial.eval u) = (A0 + u • B).submatrix f g := by
    intro u
    ext x y
    simp [Mp]
    ring
  have hdp : Mp.det = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have e : {x | Polynomial.IsRoot Mp.det x} = Set.univ := Set.eq_univ_of_forall fun u => by
      show Polynomial.eval u Mp.det = 0
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom,
        hev, h1]
    rw [e]
    exact Set.infinite_univ
  -- in `K⟦u⟧`
  let Ms : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) (PowerSeries K) := Mp.map Polynomial.coeToPowerSeries.ringHom
  have hds : Ms.det = 0 := by
    rw [show Ms = (Polynomial.coeToPowerSeries.ringHom).mapMatrix Mp from rfl, ← RingHom.map_det, hdp, map_zero]
  let A' : Matrix (Fin r) (Fin r) (PowerSeries K) := fun a b' =>
    PowerSeries.C ((1 : Matrix (Fin r) (Fin r) K) a b') + PowerSeries.X * PowerSeries.C (P a b')
  let Qc : Matrix (Fin r) Unit (PowerSeries K) := fun a _ => PowerSeries.C (q a)
  let Rr : Matrix Unit (Fin r) (PowerSeries K) := fun _ a => PowerSeries.C (ρ a)
  let Dc : Matrix Unit Unit (PowerSeries K) := fun _ _ => PowerSeries.C s
  have hMs : Ms = Matrix.fromBlocks A' ((PowerSeries.X : PowerSeries K) • Qc)
      ((PowerSeries.X : PowerSeries K) • Rr) ((PowerSeries.X : PowerSeries K) • Dc) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with b' | _
    · show ((Polynomial.C ((1 : Matrix (Fin r) (Fin r) K) a b') + Polynomial.X * Polynomial.C (P a b') :
          Polynomial K) : PowerSeries K) =
          PowerSeries.C ((1 : Matrix (Fin r) (Fin r) K) a b') + PowerSeries.X * PowerSeries.C (P a b')
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    · show ((Polynomial.C ((0 : Matrix (Fin r) (Fin b) K) a j) + Polynomial.X * Polynomial.C (q a) :
          Polynomial K) : PowerSeries K) = PowerSeries.X * PowerSeries.C (q a)
      simp only [Matrix.zero_apply, map_zero, zero_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    · show ((Polynomial.C ((0 : Matrix (Fin c) (Fin r) K) i b') + Polynomial.X * Polynomial.C (ρ b') :
          Polynomial K) : PowerSeries K) = PowerSeries.X * PowerSeries.C (ρ b')
      simp only [Matrix.zero_apply, map_zero, zero_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    · show ((Polynomial.C ((0 : Matrix (Fin c) (Fin b) K) i j) + Polynomial.X * Polynomial.C s :
          Polynomial K) : PowerSeries K) = PowerSeries.X * PowerSeries.C s
      simp only [Matrix.zero_apply, map_zero, zero_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  have hconst : A'.map PowerSeries.constantCoeff = 1 := by
    refine Matrix.ext fun a b' => ?_
    show PowerSeries.constantCoeff (PowerSeries.C ((1 : Matrix (Fin r) (Fin r) K) a b') +
      PowerSeries.X * PowerSeries.C (P a b')) = (1 : Matrix (Fin r) (Fin r) K) a b'
    rw [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, zero_mul, add_zero]
  have hunit : IsUnit A'.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, hconst, det_one]
    exact isUnit_one
  let _inst : Invertible A' := Matrix.invertibleOfIsUnitDet A' hunit
  rw [hMs, Matrix.det_fromBlocks₁₁] at hds
  have hX : (PowerSeries.X : PowerSeries K) ≠ 0 := PowerSeries.X_ne_zero
  have hschur := (mul_eq_zero.mp hds).resolve_left hunit.ne_zero
  rw [Matrix.det_unique] at hschur
  let v : Fin r → PowerSeries K := fun a => (⅟A' * Qc) a ()
  have hw : (Rr * ⅟A' * Qc) () () = ∑ a, PowerSeries.C (ρ a) * v a := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
  have e1 : ((PowerSeries.X : PowerSeries K) • Dc -
      (PowerSeries.X : PowerSeries K) • Rr * ⅟A' * (PowerSeries.X : PowerSeries K) • Qc) default default =
      PowerSeries.X * (PowerSeries.C s - PowerSeries.X * (Rr * ⅟A' * Qc) default default) := by
    have hD : ((PowerSeries.X : PowerSeries K) • Dc) default default = PowerSeries.X * PowerSeries.C s := rfl
    rw [Matrix.sub_apply, hD]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e1] at hschur
  have h2 := (mul_eq_zero.mp hschur).resolve_left hX
  have hs0 : s = 0 := by
    have := congrArg PowerSeries.constantCoeff h2
    simpa using this
  refine ⟨hs0, fun k => ?_⟩
  have hw0 : (Rr * ⅟A' * Qc) () () = 0 := by
    rw [hs0, map_zero, zero_sub, neg_eq_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hX
  have hAv : ∀ a, v a + PowerSeries.X * ∑ c', PowerSeries.C (P a c') * v c' = PowerSeries.C (q a) := by
    intro a
    have e := congrFun (congrFun (show A' * (⅟A' * Qc) = Qc by
      rw [← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul]) a) ()
    rw [Matrix.mul_apply] at e
    rw [← sum_one_mul v a, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ e
    refine Finset.sum_congr rfl fun c' _ => ?_
    show _ = (PowerSeries.C ((1 : Matrix (Fin r) (Fin r) K) a c') + PowerSeries.X * PowerSeries.C (P a c')) * v c'
    ring
  have hcoef := coeff_solution P q v hAv k
  have hc := congrArg (PowerSeries.coeff k) hw0
  rw [hw, map_zero, map_sum] at hc
  have e3 : ∑ a, PowerSeries.coeff k (PowerSeries.C (ρ a) * v a) =
      (-1 : K) ^ k * (ρ ⬝ᵥ ((P ^ k) *ᵥ q)) := by
    simp only [PowerSeries.coeff_C_mul]
    have e4 : ∀ a, PowerSeries.coeff k (v a) = ((-1 : K) ^ k • ((P ^ k) *ᵥ q)) a := fun a => congrFun hcoef a
    simp only [e4, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [e3] at hc
  exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

end HigherId

open HigherId

/-- **Lemma 3.1(1)**. -/
theorem lem_higher_id : stmt_lem_higher_id := by
  intro K _ _ r c b L hA hrank B hB
  refine ⟨?_, fun k => ?_⟩
  · ext i j
    exact (key hA hrank hB i j).1
  · ext i j
    have e : (B.toBlocks₂₁ * B.toBlocks₁₁ ^ k * B.toBlocks₁₂) i j =
        (fun a => B (Sum.inr i) (Sum.inl a)) ⬝ᵥ ((B.toBlocks₁₁ ^ k) *ᵥ fun a => B (Sum.inl a) (Sum.inr j)) := by
      rw [Matrix.dotProduct_mulVec, Matrix.mul_apply]
      rfl
    rw [e]
    exact (key hA hrank hB i j).2 k

end MLNC
