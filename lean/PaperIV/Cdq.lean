/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# The constants `D_d(q)`, `C_d(q)` (`main.tex` lines 144–156, 520–546)

* `Dd d q = 2^d (q−1)^d + q^d − (2q−1)^d`, `Cdq d q = 2^d (q−1)^d / D_d(q)`.
* `CMZ d q = 2^d (q−1)^d / ((2^d−1)(q−1)^d − (2^d−2) q^d)`, the constant of [MZ26, Lemma 5.6].
* `Cdq_one`: `C_1(q) = 2`; `Dd_two`: `D_2(q) = (q−1)(q−3)`; `Cdq_two`: `C_2(q) = 4(q−1)/(q−3) = 4 + 8/(q−3)`
  for `q ≥ 4`.
* `tendsto_Cdq`, `tendsto_CMZ`: `q (C_d(q) − 2^d) → d 2^{d−1}(2^d − 2)` and
  `q (C^{MZ}_d(q) − 2^d) → d 2^d (2^d − 2)` as `q → ∞`; `leading_coeff_half`: the first is half the second
  (`main.tex` line 156). These are the exact leading `1/q` coefficients; the `O_d(q^{-2})` form of the
  remainder in line 156 is recorded only as `o(q^{-1})`.
* `table2`: the `d = 2` values of Table 2 (`main.tex` lines 527–546). The `d = 3, 4` rows, the minimality
  of `e` in each extension row and MZ's `q ≥ 6` threshold are in `PaperIV.Table2`.
-/

open Filter Topology

namespace PaperIV

/-- `D_d(q) = 2^d (q−1)^d + q^d − (2q−1)^d` (`main.tex` line 146). -/
def Dd (d q : ℕ) : ℝ := 2 ^ d * ((q : ℝ) - 1) ^ d + (q : ℝ) ^ d - (2 * (q : ℝ) - 1) ^ d

/-- `C_d(q) = 2^d (q−1)^d / D_d(q)` (`main.tex` line 150). -/
noncomputable def Cdq (d q : ℕ) : ℝ := 2 ^ d * ((q : ℝ) - 1) ^ d / Dd d q

/-- The constant of [MZ26, Lemma 5.6]: `2^d (q−1)^d / ((2^d−1)(q−1)^d − (2^d−2) q^d)`. -/
noncomputable def CMZ (d q : ℕ) : ℝ :=
  2 ^ d * ((q : ℝ) - 1) ^ d / ((2 ^ d - 1) * ((q : ℝ) - 1) ^ d - (2 ^ d - 2) * (q : ℝ) ^ d)

lemma Dd_one (q : ℕ) : Dd 1 q = q - 1 := by simp only [Dd]; ring

/-- `C_1(q) = 2` for every `q ≥ 2` (`main.tex` line 152). -/
lemma Cdq_one {q : ℕ} (hq : 2 ≤ q) : Cdq 1 q = 2 := by
  have hq' : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [Cdq, Dd_one]
  field_simp

/-- `D_2(q) = (q−1)(q−3)` (`main.tex` line 152). -/
lemma Dd_two (q : ℕ) : Dd 2 q = ((q : ℝ) - 1) * ((q : ℝ) - 3) := by simp only [Dd]; ring

lemma Dd_two_pos {q : ℕ} (hq : 4 ≤ q) : 0 < Dd 2 q := by
  rw [Dd_two]
  have : (4 : ℝ) ≤ q := by exact_mod_cast hq
  exact mul_pos (by linarith) (by linarith)

/-- `C_2(q) = 4(q−1)/(q−3) = 4 + 8/(q−3)` for `q ≥ 4` (`main.tex` lines 152–154). -/
lemma Cdq_two {q : ℕ} (hq : 4 ≤ q) :
    Cdq 2 q = 4 * ((q : ℝ) - 1) / ((q : ℝ) - 3) ∧ Cdq 2 q = 4 + 8 / ((q : ℝ) - 3) := by
  have h4 : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (q : ℝ) - 3 ≠ 0 := by linarith
  have e : Cdq 2 q = 4 * ((q : ℝ) - 1) / ((q : ℝ) - 3) := by
    rw [Cdq, Dd_two]
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [e]
  field_simp
  ring

lemma Cdq_pos {d q : ℕ} (hq : 2 ≤ q) (hD : 0 < Dd d q) : 0 < Cdq d q := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact div_pos (mul_pos (by positivity) (pow_pos (by linarith) _)) hD

/-- The binomial identity of `main.tex` lines 502–507: with `t = q/(q−1)`,
`2^d − (1 + t)^d + t^d = D_d(q)/(q−1)^d`. -/
lemma binom_Dd (d : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    (2 : ℝ) ^ d - (1 + (q : ℝ) / ((q : ℝ) - 1)) ^ d + ((q : ℝ) / ((q : ℝ) - 1)) ^ d =
      Dd d q / ((q : ℝ) - 1) ^ d := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have e : 1 + (q : ℝ) / ((q : ℝ) - 1) = (2 * (q : ℝ) - 1) / ((q : ℝ) - 1) := by
    field_simp; ring
  rw [e, div_pow, div_pow, Dd]
  field_simp
  ring

/-! ### Asymptotics -/

/-- If `g` has `g(0) = 1` and derivative `g'` at `0`, then `q (2^d/g(1/(q−1)) − 2^d) → −2^d g'`. -/
lemma tendsto_aux (d : ℕ) {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0) (hg0 : g 0 = 1) :
    Tendsto (fun q : ℕ => (q : ℝ) * (2 ^ d / g ((q : ℝ) - 1)⁻¹ - 2 ^ d)) atTop
      (𝓝 (-(2 ^ d * g'))) := by
  have hu0 : Tendsto (fun q : ℕ => ((q : ℝ) - 1)⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun q : ℕ => (q : ℝ) - 1) atTop atTop := by
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ)))
      exact h.congr fun q => by ring
    exact tendsto_inv_atTop_zero.comp this
  have hevent : ∀ᶠ q : ℕ in atTop, 2 ≤ q := eventually_ge_atTop 2
  have hu : Tendsto (fun q : ℕ => ((q : ℝ) - 1)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hu0, hevent.mono fun q hq => ?_⟩
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    exact inv_ne_zero (by linarith)
  -- slope of `g` at `0`
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hg).comp hu
  have hgcont : Tendsto (fun q : ℕ => g ((q : ℝ) - 1)⁻¹) atTop (𝓝 1) := by
    have := (hg.continuousAt.tendsto).comp hu0
    rwa [hg0] at this
  have hqu : Tendsto (fun q : ℕ => (q : ℝ) * ((q : ℝ) - 1)⁻¹) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hu0
    rw [add_zero] at h
    refine h.congr' (hevent.mono fun q hq => ?_)
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hlim : Tendsto (fun q : ℕ => 2 ^ d * ((q : ℝ) * ((q : ℝ) - 1)⁻¹) *
      (-(slope g 0 ((q : ℝ) - 1)⁻¹)) / g ((q : ℝ) - 1)⁻¹) atTop (𝓝 (2 ^ d * 1 * (-g') / 1)) :=
    ((tendsto_const_nhds.mul hqu).mul hslope.neg).div hgcont one_ne_zero
  rw [mul_one, div_one] at hlim
  have hgne : ∀ᶠ q : ℕ in atTop, g ((q : ℝ) - 1)⁻¹ ≠ 0 :=
    hgcont.eventually (isOpen_ne.mem_nhds one_ne_zero)
  refine (hlim.congr' ((hevent.and hgne).mono fun q ⟨hq, hgq⟩ => ?_)).trans ?_
  · have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have hu1 : ((q : ℝ) - 1)⁻¹ ≠ 0 := inv_ne_zero h1
    rw [slope_def_field, hg0, sub_zero]
    generalize ((q : ℝ) - 1)⁻¹ = u at hu1 hgq ⊢
    generalize g u = G at hgq ⊢
    field_simp
    ring
  · rw [neg_mul_eq_mul_neg]

/-- `D_d(q)/(q−1)^d = 2^d + (1+u)^d − (2+u)^d` with `u = 1/(q−1)`. -/
lemma Cdq_eq (d : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    Cdq d q = 2 ^ d / (2 ^ d + (1 + ((q : ℝ) - 1)⁻¹) ^ d - (2 + ((q : ℝ) - 1)⁻¹) ^ d) := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have e1 : 1 + ((q : ℝ) - 1)⁻¹ = (q : ℝ) / ((q : ℝ) - 1) := by field_simp; ring
  have e2 : 2 + ((q : ℝ) - 1)⁻¹ = (2 * (q : ℝ) - 1) / ((q : ℝ) - 1) := by field_simp; ring
  rw [e1, e2, div_pow, div_pow, Cdq, Dd]
  rw [show (2 : ℝ) ^ d + (q : ℝ) ^ d / ((q : ℝ) - 1) ^ d - (2 * (q : ℝ) - 1) ^ d / ((q : ℝ) - 1) ^ d
      = (2 ^ d * ((q : ℝ) - 1) ^ d + (q : ℝ) ^ d - (2 * (q : ℝ) - 1) ^ d) / ((q : ℝ) - 1) ^ d by
    field_simp]
  rw [div_div_eq_mul_div]

lemma CMZ_eq (d : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    CMZ d q = 2 ^ d / ((2 ^ d - 1) - (2 ^ d - 2) * (1 + ((q : ℝ) - 1)⁻¹) ^ d) := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have e1 : 1 + ((q : ℝ) - 1)⁻¹ = (q : ℝ) / ((q : ℝ) - 1) := by field_simp; ring
  rw [e1, div_pow, CMZ]
  rw [show (2 ^ d - 1 : ℝ) - (2 ^ d - 2) * ((q : ℝ) ^ d / ((q : ℝ) - 1) ^ d)
      = ((2 ^ d - 1) * ((q : ℝ) - 1) ^ d - (2 ^ d - 2) * (q : ℝ) ^ d) / ((q : ℝ) - 1) ^ d by
    field_simp]
  rw [div_div_eq_mul_div]

/-- **Leading coefficient of `C_d(q)`** (`main.tex` line 156):
`q (C_d(q) − 2^d) → d 2^{d−1}(2^d − 2)`. -/
theorem tendsto_Cdq (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun q : ℕ => (q : ℝ) * (Cdq d q - 2 ^ d)) atTop
      (𝓝 (d * 2 ^ (d - 1) * (2 ^ d - 2))) := by
  have hg : HasDerivAt (fun u : ℝ => 2 ^ d + (1 + u) ^ d - (2 + u) ^ d)
      (0 + d * (1 + 0) ^ (d - 1) * 1 - d * (2 + 0) ^ (d - 1) * 1) 0 :=
    ((hasDerivAt_const _ _).add ((hasDerivAt_id 0).const_add 1 |>.pow d)).sub
      ((hasDerivAt_id 0).const_add 2 |>.pow d)
  have h := tendsto_aux d hg (by simp)
  have hval : (-(2 ^ d * (0 + d * (1 + 0) ^ (d - 1) * 1 - d * (2 + 0) ^ (d - 1) * 1)) : ℝ) =
      d * 2 ^ (d - 1) * (2 ^ d - 2) := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [add_tsub_cancel_right, pow_succ, add_zero, one_pow, mul_one, zero_add]
    ring
  rw [hval] at h
  exact h.congr' ((eventually_ge_atTop 2).mono fun q hq => by beta_reduce; rw [Cdq_eq d hq])

/-- **Leading coefficient of [MZ26, Lemma 5.6]** (`main.tex` line 156):
`q (C^{MZ}_d(q) − 2^d) → d 2^d (2^d − 2)`. -/
theorem tendsto_CMZ (d : ℕ) :
    Tendsto (fun q : ℕ => (q : ℝ) * (CMZ d q - 2 ^ d)) atTop (𝓝 (d * 2 ^ d * (2 ^ d - 2))) := by
  have hg : HasDerivAt (fun u : ℝ => (2 ^ d - 1) - (2 ^ d - 2) * (1 + u) ^ d)
      (0 - (2 ^ d - 2) * (d * (1 + 0) ^ (d - 1) * 1)) 0 :=
    (hasDerivAt_const _ _).sub (HasDerivAt.const_mul (2 ^ d - 2)
      (((hasDerivAt_id 0).const_add 1).pow d))
  have h := tendsto_aux d hg (by simp only [add_zero, one_pow, mul_one]; ring)
  have hval : (-(2 ^ d * (0 - (2 ^ d - 2) * (d * (1 + 0) ^ (d - 1) * 1))) : ℝ) =
      d * 2 ^ d * (2 ^ d - 2) := by
    simp only [add_zero, one_pow, mul_one, zero_sub]
    ring
  rw [hval] at h
  exact h.congr' ((eventually_ge_atTop 2).mono fun q hq => by beta_reduce; rw [CMZ_eq d hq])

/-- **Halving** (`main.tex` line 156): the leading `1/q` coefficient of `C_d(q)` is half that of
[MZ26, Lemma 5.6], for every `d ≥ 1`. -/
theorem leading_coeff_half (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) * 2 ^ (d - 1) * (2 ^ d - 2) = (d * 2 ^ d * (2 ^ d - 2)) / 2 := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [add_tsub_cancel_right, pow_succ]
  ring

/-- The `d = 2` entries of Table 2 (`main.tex` lines 536–541): `C_2(4) = 12`, `C_2(5) = 8`,
`C_2(7) = 6`, `C_2(8) = 28/5`; `C^{MZ}_2(7) = 72/5`, `C^{MZ}_2(8) = 196/19`; the extension values
`3 C_2(8) = 84/5`, `2 C_2(9) = 32/3`, `4 C^{MZ}_2(16) = 3600/163`, `3 C^{MZ}_2(27) = 1352/95`; and the
denominator of `C^{MZ}_2(q)` is negative at `q = 4, 5`. -/
theorem table2 :
    Cdq 2 4 = 12 ∧ Cdq 2 5 = 8 ∧ Cdq 2 7 = 6 ∧ Cdq 2 8 = 28 / 5 ∧ CMZ 2 7 = 72 / 5 ∧
      CMZ 2 8 = 196 / 19 ∧ 3 * Cdq 2 8 = 84 / 5 ∧ 2 * Cdq 2 9 = 32 / 3 ∧
      4 * CMZ 2 16 = 3600 / 163 ∧ 3 * CMZ 2 27 = 1352 / 95 ∧
      (2 ^ 2 - 1 : ℝ) * ((4 : ℕ) - 1 : ℝ) ^ 2 - (2 ^ 2 - 2) * ((4 : ℕ) : ℝ) ^ 2 < 0 ∧
      (2 ^ 2 - 1 : ℝ) * ((5 : ℕ) - 1 : ℝ) ^ 2 - (2 ^ 2 - 2) * ((5 : ℕ) : ℝ) ^ 2 < 0 := by
  simp only [Cdq, CMZ, Dd]
  norm_num

end PaperIV
