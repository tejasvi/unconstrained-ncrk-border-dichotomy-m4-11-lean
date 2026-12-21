import MLNC.Spec4
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic.LinearCombination

/-!
# Auxiliary results for Theorem 1.3(1): divisibility and multihomogeneity in `F[x]`

* In `F[x]`, a common divisor `g` of a family `(x_a)` of maximal total degree leaves quotients with no common
  prime factor, and then `c ∣ x_a y` for all `a` implies `c ∣ y` (induction on prime factors).
* For the variables `x_{i,k}` grouped into modes `i`, the substitution `ψ_i : x_{i,k} ↦ t x_{i,k}` into `F[x][t]`
  detects mode-`i` homogeneity: `p` is homogeneous of mode-`i` degree `e` iff `ψ_i p = p t^e`. If a nonzero
  product is homogeneous then so are both factors (compare the degree and the trailing degree in `t`).
* Monomials of multilinear polynomials: `x^j = ∏_i x_{i, j_i}` and its parts over a set of modes; a splitting
  `x^j = x^{m₁} x^{m₂}` with prescribed mode degrees is forced.
-/

namespace MLNC.CR

open MvPolynomial Finset

variable {F : Type} [Field F]

/-! ### Divisibility -/

section Divisibility

variable {σ : Type*}

theorem totalDegree_pos_of_not_isUnit {c : MvPolynomial σ F} (hc : c ≠ 0) (hu : ¬IsUnit c) :
    0 < c.totalDegree := by
  refine Nat.pos_of_ne_zero fun h => hu ?_
  rw [totalDegree_eq_zero_iff_eq_C] at h
  have hr : c.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, C_0] at h
    exact hc h
  rw [h]
  exact isUnit_iff_eq_C_of_isReduced.2 ⟨_, isUnit_iff_ne_zero.2 hr, rfl⟩

/-- If the `x_a` have no common prime factor, `c ∣ x_a y` for all `a` implies `c ∣ y`. -/
theorem dvd_of_forall_dvd_mul {ι : Type*} (x : ι → MvPolynomial σ F) (i0 : ι) (hx0 : x i0 ≠ 0)
    (hcop : ∀ p : MvPolynomial σ F, Prime p → ∃ i, ¬p ∣ x i) (c : MvPolynomial σ F) :
    ∀ y, (∀ i, c ∣ x i * y) → c ∣ y := by
  refine UniqueFactorizationMonoid.induction_on_prime c ?_ ?_ ?_
  · intro y h
    have h0 := h i0
    rw [zero_dvd_iff, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 hx0
    · simp [h0]
  · intro c hc y _
    exact hc.dvd
  · intro a p _ hp ih y h
    have hp' : ∀ i, p ∣ x i * y := fun i => dvd_trans (dvd_mul_right p a) (h i)
    obtain ⟨i1, hi1⟩ := hcop p hp
    obtain ⟨y', rfl⟩ := (hp.dvd_or_dvd (hp' i1)).resolve_left hi1
    have ha : ∀ i, a ∣ x i * y' := by
      intro i
      have := h i
      rw [show x i * (p * y') = p * (x i * y') by ring] at this
      exact (mul_dvd_mul_iff_left hp.ne_zero).1 this
    exact mul_dvd_mul_left p (ih y' ha)

/-- A common divisor of maximal total degree. -/
theorem exists_maxDvd {ι : Type*} (x : ι → MvPolynomial σ F) (i0 : ι) (hx0 : x i0 ≠ 0) :
    ∃ g, (∀ i, g ∣ x i) ∧ ∀ p : MvPolynomial σ F, Prime p → ∃ i, ¬p * g ∣ x i := by
  classical
  let Pk : ℕ → Prop := fun k => ∃ g : MvPolynomial σ F, (∀ i, g ∣ x i) ∧ g.totalDegree = k
  have h0 : Pk 0 := ⟨1, fun i => one_dvd _, totalDegree_one⟩
  obtain ⟨g, hg, hgk⟩ := Nat.findGreatest_spec (P := Pk) (Nat.zero_le (x i0).totalDegree) h0
  refine ⟨g, hg, fun p hp => ?_⟩
  by_contra hcon
  have hall : ∀ i, p * g ∣ x i := fun i => not_not.1 fun h => hcon ⟨i, h⟩
  have hpg : p * g ≠ 0 := ne_zero_of_dvd_ne_zero hx0 (hall i0)
  have hg0 : g ≠ 0 := fun h => hpg (by rw [h, mul_zero])
  have hdeg := totalDegree_mul_of_isDomain hp.ne_zero hg0
  have hpos := totalDegree_pos_of_not_isUnit hp.ne_zero hp.not_isUnit
  have hle := totalDegree_le_of_dvd_of_isDomain (hall i0) hx0
  have := Nat.le_findGreatest (P := Pk) hle ⟨p * g, hall, rfl⟩
  omega

end Divisibility

/-! ### Mode-wise homogeneity -/

variable {d : ℕ} {n : Fin d → ℕ}

/-- The variables `x_{i,k}`. -/
abbrev Var (n : Fin d → ℕ) := (i : Fin d) × Fin (n i)

/-- The mode-`i` degree of a monomial. -/
def degI (i : Fin d) (m : Var n →₀ ℕ) : ℕ := ∑ v : Var n, if v.1 = i then m v else 0

theorem degI_eq_sum (i : Fin d) (m : Var n →₀ ℕ) : degI i m = ∑ k : Fin (n i), m ⟨i, k⟩ := by
  rw [degI, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun k _ => ite_eq_right hb
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The substitution `x_{i,k} ↦ t x_{i,k}` (other variables fixed). -/
noncomputable def psi (i : Fin d) : MvPolynomial (Var n) F →ₐ[F] Polynomial (MvPolynomial (Var n) F) :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ (if v.1 = i then 1 else 0)

theorem psi_monomial (i : Fin d) (m : Var n →₀ ℕ) (c : F) :
    psi i (monomial m c) = Polynomial.C (monomial m c) * Polynomial.X ^ degI i m := by
  rw [psi, aeval_monomial, Finsupp.prod_fintype _ _ fun v => pow_zero _, monomial_eq,
    Finsupp.prod_fintype _ _ fun v => pow_zero _]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
    map_pow, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, degI, ite_mul, one_mul, zero_mul]
  ring

theorem eval_one_psi (i : Fin d) (p : MvPolynomial (Var n) F) : (psi i p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [psi]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.eval_mul, hp]
    congr 1
    simp only [psi, aeval_X]
    split_ifs <;> simp

/-- `p` is homogeneous of mode-`i` degree `e`. -/
def HomDeg (i : Fin d) (e : ℕ) (p : MvPolynomial (Var n) F) : Prop :=
  psi i p = Polynomial.C p * Polynomial.X ^ e

theorem homDeg_zero (i : Fin d) (e : ℕ) : HomDeg i e (0 : MvPolynomial (Var n) F) := by
  simp [HomDeg]

theorem psi_eq_sum (i : Fin d) (p : MvPolynomial (Var n) F) :
    psi i p = ∑ m ∈ p.support, Polynomial.C (monomial m (p.coeff m)) * Polynomial.X ^ degI i m := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  simp only [psi_monomial]

theorem homDeg_of_coeff {i : Fin d} {e : ℕ} {p : MvPolynomial (Var n) F}
    (h : ∀ m, p.coeff m ≠ 0 → degI i m = e) : HomDeg i e p := by
  unfold HomDeg
  rw [psi_eq_sum, Finset.sum_congr rfl (g := fun m => Polynomial.C (monomial m (p.coeff m)) * Polynomial.X ^ e)
    fun m hm => by rw [h m (mem_support_iff.1 hm)], ← Finset.sum_mul, ← map_sum, ← as_sum]

theorem coeff_psi (i : Fin d) (p : MvPolynomial (Var n) F) (m : Var n →₀ ℕ) (k : ℕ) :
    ((psi i p).coeff k).coeff m = if k = degI i m then p.coeff m else 0 := by
  classical
  rw [psi_eq_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m]
  · split_ifs <;> simp [coeff_monomial]
  · intro b _ hb
    split_ifs <;> simp [coeff_monomial, hb]
  · intro hm
    rw [notMem_support_iff.1 hm]
    split_ifs <;> simp

theorem coeff_eq_zero_of_homDeg {i : Fin d} {e : ℕ} {p : MvPolynomial (Var n) F} (h : HomDeg i e p)
    {m : Var n →₀ ℕ} (hm : degI i m ≠ e) : p.coeff m = 0 := by
  have h1 := coeff_psi i p m (degI i m)
  have h2 : ((Polynomial.C p * Polynomial.X ^ e).coeff (degI i m)).coeff m = 0 := by
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hm]
    simp
  rw [h, h2, ite_eq_left rfl] at h1
  exact h1.symm

theorem homDeg_mul {i : Fin d} {e₁ e₂ : ℕ} {p q : MvPolynomial (Var n) F} (hp : HomDeg i e₁ p)
    (hq : HomDeg i e₂ q) : HomDeg i (e₁ + e₂) (p * q) := by
  unfold HomDeg at *
  rw [map_mul, hp, hq, Polynomial.C_mul, pow_add]
  ring

theorem eq_C_mul_X_pow_of_trailing {R : Type*} [CommRing R] (f : Polynomial R)
    (h : f.natTrailingDegree = f.natDegree) :
    f = Polynomial.C (f.coeff f.natDegree) * Polynomial.X ^ f.natDegree := by
  ext k
  rw [Polynomial.coeff_C_mul_X_pow]
  rcases lt_trichotomy k f.natDegree with hk | hk | hk
  · rw [ite_eq_right hk.ne, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (h ▸ hk)]
  · rw [ite_eq_left hk, hk]
  · rw [ite_eq_right hk.ne', Polynomial.coeff_eq_zero_of_natDegree_lt hk]

theorem homDeg_of_psi_trailing (i : Fin d) (p : MvPolynomial (Var n) F)
    (h : (psi i p).natTrailingDegree = (psi i p).natDegree) : HomDeg i (psi i p).natDegree p := by
  have he := eq_C_mul_X_pow_of_trailing _ h
  have hc : (psi i p).coeff (psi i p).natDegree = p := by
    have := eval_one_psi i p
    rw [he] at this
    simpa using this
  unfold HomDeg
  rw [hc] at he
  exact he

theorem psi_ne_zero (i : Fin d) {p : MvPolynomial (Var n) F} (hp : p ≠ 0) : psi i p ≠ 0 := by
  intro h
  apply hp
  rw [← eval_one_psi i p, h, Polynomial.eval_zero]

/-- Factors of a nonzero mode-homogeneous product are mode-homogeneous. -/
theorem homDeg_of_mul {i : Fin d} {e : ℕ} {p q : MvPolynomial (Var n) F} (hpq : p * q ≠ 0)
    (h : HomDeg i e (p * q)) : ∃ e₁, e₁ ≤ e ∧ HomDeg i e₁ p ∧ HomDeg i (e - e₁) q := by
  have hp : p ≠ 0 := left_ne_zero_of_mul hpq
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq
  have hf := psi_ne_zero i hp
  have hg := psi_ne_zero i hq
  have hfg : psi i p * psi i q = Polynomial.C (p * q) * Polynomial.X ^ e := by
    rw [← map_mul]
    exact h
  have h1 : (psi i p).natDegree + (psi i q).natDegree = e := by
    rw [← Polynomial.natDegree_mul hf hg, hfg, Polynomial.natDegree_C_mul_X_pow _ _ hpq]
  have h2 : (psi i p).natTrailingDegree + (psi i q).natTrailingDegree = e := by
    rw [← Polynomial.natTrailingDegree_mul hf hg, hfg, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.natTrailingDegree_monomial hpq]
  have t1 := Polynomial.natTrailingDegree_le_natDegree (psi i p)
  have t2 := Polynomial.natTrailingDegree_le_natDegree (psi i q)
  refine ⟨(psi i p).natDegree, by omega, homDeg_of_psi_trailing i p (by omega), ?_⟩
  have := homDeg_of_psi_trailing i q (by omega)
  rwa [show e - (psi i p).natDegree = (psi i q).natDegree by omega]

/-- Cancelling a mode-homogeneous factor. -/
theorem homDeg_cancel {i : Fin d} {e₁ e : ℕ} {r s : MvPolynomial (Var n) F} (hr : r ≠ 0) (h₁ : HomDeg i e₁ r)
    (h : HomDeg i e (r * s)) (hle : e₁ ≤ e) : HomDeg i (e - e₁) s := by
  unfold HomDeg at *
  rw [map_mul, h₁] at h
  have hne : Polynomial.C r * Polynomial.X ^ e₁ ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.2 hr) (pow_ne_zero _ Polynomial.X_ne_zero)
  refine mul_left_cancel₀ hne ?_
  have hX : (Polynomial.X : Polynomial (MvPolynomial (Var n) F)) ^ e =
      Polynomial.X ^ e₁ * Polynomial.X ^ (e - e₁) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [h, Polynomial.C_mul, hX]
  ring

/-! ### Monomials of multilinear polynomials -/

/-- The monomial `x^j = ∏_i x_{i, j_i}`. -/
noncomputable def mono (j : (i : Fin d) → Fin (n i)) : Var n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => if v.2 = j v.1 then 1 else 0

/-- The part `∏_{i : P i} x_{i, j_i}` of a monomial. -/
noncomputable def monoP (P : Fin d → Prop) [DecidablePred P] (js : (i : {i // P i}) → Fin (n i)) : Var n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => if h : P v.1 then (if v.2 = js ⟨v.1, h⟩ then 1 else 0) else 0

theorem mono_apply (j : (i : Fin d) → Fin (n i)) (v : Var n) : mono j v = if v.2 = j v.1 then 1 else 0 := rfl

theorem monoP_apply (P : Fin d → Prop) [DecidablePred P] (js : (i : {i // P i}) → Fin (n i)) (v : Var n) :
    monoP P js v = if h : P v.1 then (if v.2 = js ⟨v.1, h⟩ then 1 else 0) else 0 := rfl

theorem monomial_mono (j : (i : Fin d) → Fin (n i)) (c : F) :
    C c * ∏ i, X ⟨i, j i⟩ = monomial (mono j) c := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun v => pow_zero _, Fintype.prod_sigma]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_eq_single (j i)]
  · simp [mono_apply]
  · intro k _ hk
    simp [mono_apply, hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mono_injective : Function.Injective (mono (n := n)) := by
  intro j j' h
  funext i
  by_contra hne
  have := congrArg (fun m => m ⟨i, j i⟩) h
  simp [mono_apply, hne] at this

theorem degI_mono (i : Fin d) (j : (i : Fin d) → Fin (n i)) : degI i (mono j) = 1 := by
  rw [degI_eq_sum, Finset.sum_eq_single (j i)]
  · simp [mono_apply]
  · intro k _ hk
    simp [mono_apply, hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem monoP_add_monoP (P : Fin d → Prop) [DecidablePred P] (j : (i : Fin d) → Fin (n i)) :
    monoP P (fun i => j i.1) + monoP (fun i => ¬P i) (fun i => j i.1) = mono j := by
  ext v
  simp only [Finsupp.add_apply, monoP_apply, mono_apply]
  by_cases h : P v.1 <;> simp [h]

/-- A splitting of `x^j` with mode degrees `[P i]` in the first factor is the restriction to `P`. -/
theorem eq_monoP_of_add (P : Fin d → Prop) [DecidablePred P] (j : (i : Fin d) → Fin (n i))
    (m₁ m₂ : Var n →₀ ℕ) (h : m₁ + m₂ = mono j) (hd : ∀ i, degI i m₁ = if P i then 1 else 0) :
    m₁ = monoP P (fun i => j i.1) := by
  have hle : ∀ v, m₁ v ≤ mono j v := fun v => by
    rw [← h, Finsupp.add_apply]
    exact Nat.le_add_right _ _
  ext ⟨i, k⟩
  rw [monoP_apply]
  by_cases hk : k = j i
  · subst hk
    have hsum := hd i
    rw [degI_eq_sum, Finset.sum_eq_single (j i)] at hsum
    · simp only at hsum ⊢
      rw [hsum]
      split_ifs <;> simp
    · intro k _ hk
      have := hle ⟨i, k⟩
      rw [mono_apply, ite_eq_right hk] at this
      omega
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · have := hle ⟨i, k⟩
    rw [mono_apply, ite_eq_right hk] at this
    simp only
    rw [Nat.le_zero.1 this]
    split_ifs <;> simp_all

end MLNC.CR
