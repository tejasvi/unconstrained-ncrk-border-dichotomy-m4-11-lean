import MLNC.PrIface
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Auxiliary facts for the polynomial decomposition

We grade `F[x]` by the number of variables from each mode through the ring homomorphism
`τ : F[x] → F[x][[t_1, …, t_d]]`, `x_{i,k} ↦ x_{i,k} t_i` (`tau`). Every monomial of an `S`-multilinear polynomial
`polyS S A` contains exactly one variable from each mode in `S`, so `τ(polyS S A) = polyS S A · t^{1_S}`
(`tau_polyS`, with `1_S = ind S`), and the coefficient of `t^e` in `τ(N_{ab})` is the component `N_S` if `e = 1_S`
and `0` otherwise (`coeff_tau_shift`). The `∅`-component of `M(p + x)` is the constant matrix `M(p)` (`polyS_empty`,
`compS_empty`).
-/

namespace MLNC
namespace PrUb

open Matrix Finset

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ}

/-- The indicator multidegree `1_S`. -/
noncomputable def ind (S : Finset (Fin d)) : Fin d →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

theorem ind_apply (S : Finset (Fin d)) (j : Fin d) : ind S j = if j ∈ S then 1 else 0 := by
  unfold ind
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [sum_ite_eq']

theorem ind_empty : ind (∅ : Finset (Fin d)) = 0 := by
  unfold ind
  rw [sum_empty]

theorem ind_insert {a : Fin d} {s : Finset (Fin d)} (ha : a ∉ s) : ind (insert a s) = Finsupp.single a 1 + ind s := by
  unfold ind
  rw [sum_insert ha]

theorem ind_inj {S T : Finset (Fin d)} (h : ind S = ind T) : S = T := by
  ext j
  have h2 := congrArg (fun f => f j) h
  simp only [ind_apply] at h2
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp_all

theorem ind_eq_zero_iff {S : Finset (Fin d)} : ind S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    exact ind_inj (h.trans ind_empty.symm)
  · rintro rfl
    exact ind_empty

theorem ind_le_iff {S T : Finset (Fin d)} : ind S + ind T ≤ ind univ ↔ Disjoint S T := by
  rw [Finsupp.le_def, disjoint_left]
  constructor
  · intro h j hjS hjT
    have := h j
    rw [Finsupp.add_apply, ind_apply, ind_apply, ind_apply, ite_eq_left hjS, ite_eq_left hjT,
      ite_eq_left (mem_univ j)] at this
    omega
  · intro h j
    simp only [Finsupp.add_apply, ind_apply, mem_univ]
    by_cases hjS : j ∈ S
    · simp [hjS, h hjS]
    · by_cases hjT : j ∈ T <;> simp [hjS, hjT]

theorem ind_erase_add (i : Fin d) : ind (univ.erase i) + ind {i} = ind univ := by
  ext j
  simp only [Finsupp.add_apply, ind_apply, mem_erase, mem_univ, and_true, mem_singleton]
  by_cases h : j = i <;> simp [h]

theorem ind_two (i : Fin d) : ind {i} + ind {i} = 2 • Finsupp.single i 1 := by
  rw [two_nsmul]
  unfold ind
  rw [sum_singleton]

/-- If `1_S + 1_T ≤ 2 e_i` with `S, T` nonempty, then `S = T = {i}`. -/
theorem ind_le_two {S T : Finset (Fin d)} {i : Fin d} (h : ind S + ind T ≤ 2 • Finsupp.single i 1)
    (hS : S ≠ ∅) (hT : T ≠ ∅) : S = {i} ∧ T = {i} := by
  rw [Finsupp.le_def] at h
  have key : ∀ j, j ∈ S ∨ j ∈ T → j = i := by
    intro j hj
    have := h j
    simp only [Finsupp.add_apply, ind_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at this
    by_contra hji
    rw [ite_eq_right (Ne.symm hji)] at this
    rcases hj with hj | hj <;> simp [hj] at this
  have hS' : S = {i} := by
    obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hS
    refine eq_singleton_iff_unique_mem.mpr ⟨?_, fun x hx => key x (Or.inl hx)⟩
    rw [← key j (Or.inl hj)]
    exact hj
  have hT' : T = {i} := by
    obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hT
    refine eq_singleton_iff_unique_mem.mpr ⟨?_, fun x hx => key x (Or.inr hx)⟩
    rw [← key j (Or.inr hj)]
    exact hj
  exact ⟨hS', hT'⟩

theorem ind_ne_two (S : Finset (Fin d)) (i : Fin d) : 2 • Finsupp.single i 1 ≠ ind S := by
  intro h
  have := congrArg (fun f => f i) h
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, ind_apply] at this
  split_ifs at this
  omega

/-- The grading homomorphism `x_{i,k} ↦ x_{i,k} t_i`. -/
noncomputable def tau :
    MvPolynomial ((i : Fin d) × Fin (n i)) F →+* MvPowerSeries (Fin d) (MvPolynomial ((i : Fin d) × Fin (n i)) F) :=
  MvPolynomial.eval₂Hom ((MvPowerSeries.C).comp MvPolynomial.C)
    fun v => MvPowerSeries.C (MvPolynomial.X v) * MvPowerSeries.X v.1

theorem prod_X {R : Type} [CommSemiring R] (S : Finset (Fin d)) :
    ∏ i : {i // i ∈ S}, (MvPowerSeries.X i.1 : MvPowerSeries (Fin d) R) = MvPowerSeries.monomial (ind S) 1 := by
  rw [Finset.prod_coe_sort S (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin d) R))]
  refine Finset.induction_on S ?_ ?_
  · rw [prod_empty, ind_empty, MvPowerSeries.monomial_zero_eq_C_apply, map_one]
  · intro a s ha ih
    rw [prod_insert ha, ih, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one, ind_insert ha]

theorem tau_polyS (S : Finset (Fin d)) (A : ((i : {i // i ∈ S}) → Fin (n i)) → F) :
    tau (polyS S A) = MvPowerSeries.monomial (ind S) (polyS S A) := by
  unfold polyS
  rw [map_sum, map_sum]
  refine sum_congr rfl fun js _ => ?_
  rw [map_mul, map_prod]
  simp only [tau, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
  rw [prod_mul_distrib, ← map_prod (MvPowerSeries.C), prod_X, ← mul_assoc, ← map_mul,
    ← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]

theorem tau_shift {α β : Type} [Fintype α] [Fintype β] (M : MdMatrix F n α β) (p : (i : Fin d) → Fin (n i) → F)
    (a : α) (b : β) :
    tau (shiftPoly M p a b) = ∑ S, MvPowerSeries.monomial (ind S) (polyS S (compS M p S a b)) := by
  unfold shiftPoly
  rw [map_sum]
  exact sum_congr rfl fun S _ => tau_polyS _ _

theorem coeff_tau_shift {α β : Type} [Fintype α] [Fintype β] (M : MdMatrix F n α β)
    (p : (i : Fin d) → Fin (n i) → F) (a : α) (b : β) (e : Fin d →₀ ℕ) :
    MvPowerSeries.coeff e (tau (shiftPoly M p a b)) = ∑ S, if e = ind S then polyS S (compS M p S a b) else 0 := by
  classical
  rw [tau_shift, map_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [MvPowerSeries.coeff_monomial]

theorem polyS_empty (A : ((i : {i // i ∈ (∅ : Finset (Fin d))}) → Fin (n i)) → F)
    (js₀ : (i : {i // i ∈ (∅ : Finset (Fin d))}) → Fin (n i)) : polyS ∅ A = MvPolynomial.C (A js₀) := by
  have : Subsingleton ((i : {i // i ∈ (∅ : Finset (Fin d))}) → Fin (n i)) :=
    ⟨fun f g => funext fun i => absurd i.2 (notMem_empty _)⟩
  have : IsEmpty {i // i ∈ (∅ : Finset (Fin d))} := ⟨fun i => notMem_empty _ i.2⟩
  unfold polyS
  rw [Fintype.sum_subsingleton _ js₀, Fintype.prod_empty, mul_one]

theorem compS_empty {α β : Type} (M : MdMatrix F n α β) (p : (i : Fin d) → Fin (n i) → F) (a : α) (b : β)
    (js : (i : {i // i ∈ (∅ : Finset (Fin d))}) → Fin (n i)) : compS M p ∅ a b js = evalAt M p a b := by
  unfold compS evalAt
  refine sum_congr rfl fun j _ => ?_
  rw [ite_eq_left (fun i => absurd i.2 (notMem_empty _)), filter_true_of_mem fun i _ => notMem_empty i]

/-- The `∅`-component of `M(p + x)` is `M(p)`. -/
theorem comp_empty {α β : Type} (M : MdMatrix F n α β) (p : (i : Fin d) → Fin (n i) → F) (a : α) (b : β) :
    polyS ∅ (compS M p ∅ a b) = MvPolynomial.C (evalAt M p a b) := by
  rw [polyS_empty _ (fun i => absurd i.2 (notMem_empty _)), compS_empty]

end PrUb
end MLNC
