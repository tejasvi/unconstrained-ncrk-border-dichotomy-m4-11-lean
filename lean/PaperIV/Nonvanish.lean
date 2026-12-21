/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.RankMinor
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.Basic

/-!
# Nonvanishing of multihomogeneous polynomials of degree `≤ q` over `F_q` (`main.tex` line 476)

`exists_eval_ne_zero_of_modeHomog`: over a finite field `F` with `q` elements, a nonzero polynomial that is
homogeneous of degree `k ≤ q` in each tuple `x_i` takes a nonzero value at some `p ∈ ∏ F^{n_i}`.

The paper proves the one-tuple case by induction on the number of variables and chooses the points
`p_1, …, p_d` one tuple at a time. Here we argue differently: replacing each factor `x_v^q` by `x_v`
(a monomial of degree `k ≤ q` in a tuple can only contain `x_v^q` as `x_v^k` with `k = q`) gives a
polynomial with the same values on `F^{Var}`, still nonzero, with all exponents `< q`; the
Combinatorial Nullstellensatz (`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`) finishes.
-/

open scoped BigOperators
open MvPolynomial

namespace PaperIV

variable {d : ℕ} {n : Fin d → ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma sum_modeWt (s : Var n →₀ ℕ) (i : Fin d) :
    Finsupp.weight (modeWt i) s = ∑ w : Var n, s w * modeWt i w := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rfl

/-- **Nonvanishing lemma** (`main.tex` line 476): a nonzero polynomial homogeneous of degree `k ≤ q` in
each tuple has a nonzero value on `∏ F_q^{n_i}`. -/
theorem exists_eval_ne_zero_of_modeHomog (f : MvPolynomial (Var n) F) (hf0 : f ≠ 0) {k : ℕ}
    (hk : k ≤ Fintype.card F) (hf : ∀ i, IsWeightedHomogeneous (modeWt i) f k) :
    ∃ p : Var n → F, eval p f ≠ 0 := by
  classical
  set q := Fintype.card F with hq
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  -- the reduction `x_v^q ↦ x_v` on exponents
  let g : ℕ → ℕ := fun e => if e = q then 1 else e
  have hg0 : g 0 = 0 := by simp only [g]; split_ifs <;> omega
  have hgpos : ∀ e, g e = 0 ↔ e = 0 := by
    intro e
    by_cases h : e = q
    · have h1 : g e = 1 := by simp [g, h]
      rw [h1]
      constructor <;> intro h2 <;> omega
    · have h1 : g e = e := by simp [g, h]
      rw [h1]
  let red : (Var n →₀ ℕ) → (Var n →₀ ℕ) := fun s => s.mapRange g hg0
  have hred : ∀ s v, red s v = g (s v) := fun s v => Finsupp.mapRange_apply
  -- weights
  have hmv : ∀ v : Var n, modeWt v.1 v = 1 := fun v => by simp [modeWt]
  have hwt : ∀ s ∈ f.support, ∀ i, ∑ w : Var n, s w * modeWt i w = k := fun s hs i => by
    rw [← sum_modeWt]; exact hf i (mem_support_iff.mp hs)
  have hbound : ∀ s ∈ f.support, ∀ v, s v ≤ k := by
    intro s hs v
    have h := hwt s hs v.1
    have : s v * modeWt v.1 v ≤ ∑ w : Var n, s w * modeWt v.1 w :=
      Finset.single_le_sum (f := fun w => s w * modeWt v.1 w) (fun w _ => Nat.zero_le _)
        (Finset.mem_univ v)
    rw [hmv, mul_one] at this
    omega
  -- `red` is injective on the support
  have aux : ∀ s ∈ f.support, ∀ t ∈ f.support, ∀ v, s v = q → t v = 1 → red s ≠ red t := by
    intro s hs t ht v hsv htv hst
    have hs' := hwt s hs v.1
    have ht' := hwt t ht v.1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hs' ht'
    rw [hmv, mul_one] at hs' ht'
    have hk' : k = q := le_antisymm hk (hsv ▸ hbound s hs v)
    have hrest_s : ∑ w ∈ Finset.univ.erase v, s w * modeWt v.1 w = 0 := by omega
    have hrest_t : ∑ w ∈ Finset.univ.erase v, t w * modeWt v.1 w ≠ 0 := by omega
    obtain ⟨w, hw, hw0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrest_t
    have hwmode : modeWt v.1 w ≠ 0 := fun h => hw0 (by rw [h, mul_zero])
    have htw : t w ≠ 0 := fun h => hw0 (by rw [h, zero_mul])
    have hsw : s w = 0 := by
      have := (Finset.sum_eq_zero_iff.mp hrest_s) w hw
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hwmode
    have := congrArg (fun r => r w) hst
    simp only [hred, hsw, hg0] at this
    exact htw ((hgpos _).mp this.symm)
  have hinj : ∀ s ∈ f.support, ∀ t ∈ f.support, red s = red t → s = t := by
    intro s hs t ht hst
    ext v
    by_contra hne
    have hv := congrArg (fun r => r v) hst
    simp only [hred, g] at hv
    split_ifs at hv with h1 h2 h2
    · exact hne (h1.trans h2.symm)
    · exact aux s hs t ht v h1 hv.symm hst
    · exact aux t ht s hs v h2 hv hst.symm
    · exact hne hv
  -- the reduced polynomial
  set f' : MvPolynomial (Var n) F := ∑ s ∈ f.support, monomial (red s) (f.coeff s) with hf'
  have hcoeff : ∀ s₀ ∈ f.support, f'.coeff (red s₀) = f.coeff s₀ := by
    intro s₀ hs₀
    rw [hf', coeff_sum]
    rw [Finset.sum_eq_single s₀]
    · rw [coeff_monomial]; exact ite_eq_left rfl
    · intro s hs hne
      rw [coeff_monomial]
      exact ite_eq_right fun h => hne (hinj s hs s₀ hs₀ h)
    · intro h; exact absurd hs₀ h
  have hf'0 : f' ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := ne_zero_iff.mp hf0
    intro h
    have := hcoeff s₀ (mem_support_iff.mpr hs₀)
    have h0 : f'.coeff (red s₀) = 0 := by rw [h]; rfl
    exact hs₀ (this.symm.trans h0)
  have heval : ∀ p : Var n → F, eval p f' = eval p f := by
    intro p
    rw [hf', map_sum, eval_eq' p f]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hred]
    simp only [g]
    split_ifs with h
    · rw [h, pow_one, FiniteField.pow_card]
    · rfl
  have hdeg : ∀ v, degreeOf v f' < q := by
    intro v
    rw [degreeOf_lt_iff (by omega)]
    intro m hm
    have hm' := support_sum hm
    rw [Finset.mem_biUnion] at hm'
    obtain ⟨s, hs, hms⟩ := hm'
    have := support_monomial_subset hms
    rw [Finset.mem_singleton] at this
    subst this
    rw [hred]
    simp only [g]
    have := hbound s hs v
    split_ifs with h <;> omega
  by_contra hall
  push Not at hall
  apply hf'0
  refine eq_zero_of_eval_zero_at_prod_finset f' (fun _ => Finset.univ) (fun v => ?_) (fun x _ => ?_)
  · rw [Finset.card_univ]; exact hdeg v
  · rw [heval]; exact hall x

end PaperIV
