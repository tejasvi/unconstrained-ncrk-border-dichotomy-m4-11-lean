/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Cdq
import Mathlib.Tactic.IntervalCases

/-!
# Table 2: thresholds, extension rows and their minimality (`main.tex` lines 160, 527–546)

* `DMZ d q = (2^d−1)(q−1)^d − (2^d−2) q^d`, the denominator of [MZ26, Lemma 5.6]'s constant `CMZ`.
* `DMZ_two_pos_iff`: for `q ≥ 1`, `D^{MZ}_2(q) > 0 ↔ q ≥ 6`. This is the "`q ≥ 4` vs. `q ≥ 6`" note of
  Table 2; compare `Dd_two_pos` (`D_2(q) > 0` for `q ≥ 4`).
* `two_pow_le_Cdq`, `two_pow_le_CMZ`: both constants are at least `2^d` wherever their denominators are
  positive, for `q ≥ 1` (and `d ≥ 1` for `CMZ`; the bound fails at `q = 0`, e.g. `C_2(0) = 4/3`).
* The extension rows of Table 2. Each theorem first identifies the value as `e · C(q^e)` at the table's `e`;
  then, for each `(d, q)` row, `IsLeast` states that the given value is the
  minimum of `e · C_d(q^e)` over all `e ≥ 1` with `D_d(q^e) > 0` (resp. of `e · C^{MZ}_d(q^e)` over all
  `e ≥ 1` with `D^{MZ}_d(q^e) > 0`), attained at the `e` printed in the table. The exact values are
  `84/5`, `3600/163` (`d = 2, q = 2`), `32/3`, `1352/95` (`d = 2, q = 3`), `63504/1133`,
  `114709448/1755769` (`d = 3, q = 2`) and `2122416000/14756081`, `1402645919472/8669996473`
  (`d = 4, q = 2`). `table2_decimals` checks the printed three-decimal roundings.

Not formalized: the partition-rank inequalities `PR_{F_2}(M) ≤ (84/5) CR(M)` and
`PR_{F_3}(M) ≤ (32/3) CR(M)` themselves (`main.tex` line 160). Those combine `PR_le_Cdq` over `F_{q^e}` with
the extension-field argument of [MZ26, Lemma 5.7] and the invariance of `CR` under field extension;
only the constants are verified here.
-/

namespace PaperIV

/-- The denominator of [MZ26, Lemma 5.6]'s constant: `(2^d−1)(q−1)^d − (2^d−2) q^d`. -/
def DMZ (d q : ℕ) : ℝ := (2 ^ d - 1) * ((q : ℝ) - 1) ^ d - (2 ^ d - 2) * (q : ℝ) ^ d

lemma CMZ_eq_div_DMZ (d q : ℕ) : CMZ d q = 2 ^ d * ((q : ℝ) - 1) ^ d / DMZ d q := rfl

lemma DMZ_two (q : ℕ) : DMZ 2 q = (q : ℝ) ^ 2 - 6 * q + 3 := by unfold DMZ; ring

/-- **MZ's `d = 2` threshold** (Table 2 notes, "`q ≥ 4` vs. `q ≥ 6`"): for `q ≥ 1`,
`D^{MZ}_2(q) > 0` exactly when `q ≥ 6`. -/
theorem DMZ_two_pos_iff {q : ℕ} (hq : 1 ≤ q) : 0 < DMZ 2 q ↔ 6 ≤ q := by
  rw [DMZ_two]
  constructor
  · intro h
    rcases Nat.lt_or_ge q 6 with hlt | hge
    · interval_cases q <;> norm_num at h
    · exact hge
  · intro h
    have : (6 : ℝ) ≤ q := by exact_mod_cast h
    nlinarith

/-- `(2^d − 1) t^d + (t + 1)^d ≤ (2t + 1)^d` for `t ≥ 0` (compare the binomial expansions term by term). -/
lemma binom_ineq (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (2 ^ d - 1) * t ^ d + (t + 1) ^ d ≤ (2 * t + 1) ^ d := by
  have hnn : ∀ k ∈ Finset.range (d + 1), (0 : ℝ) ≤
      (2 * t) ^ k * 1 ^ (d - k) * (d.choose k : ℝ) - t ^ k * 1 ^ (d - k) * (d.choose k : ℝ) := by
    intro k _
    have hk : t ^ k ≤ (2 * t) ^ k := pow_le_pow_left₀ ht (by linarith) k
    have hc : (0 : ℝ) ≤ d.choose k := Nat.cast_nonneg _
    simp only [one_pow, mul_one]
    nlinarith
  have hle := Finset.single_le_sum hnn (Finset.self_mem_range_succ d)
  rw [Finset.sum_sub_distrib] at hle
  have hterm : (2 * t) ^ d * 1 ^ (d - d) * (d.choose d : ℝ) - t ^ d * 1 ^ (d - d) * (d.choose d : ℝ) =
      (2 * t) ^ d - t ^ d := by simp
  rw [hterm] at hle
  rw [add_pow (2 * t) 1 d, add_pow t 1 d]
  have e : (2 ^ d - 1) * t ^ d = (2 * t) ^ d - t ^ d := by rw [mul_pow]; ring
  linarith

/-- `C_d(q) ≥ 2^d` whenever `D_d(q) > 0` and `q ≥ 1`. -/
lemma two_pow_le_Cdq {d q : ℕ} (hq : 1 ≤ q) (hD : 0 < Dd d q) : (2 : ℝ) ^ d ≤ Cdq d q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hb := binom_ineq d (t := (q : ℝ) - 1) (by linarith)
  have e1 : (q : ℝ) - 1 + 1 = q := by ring
  have e2 : 2 * ((q : ℝ) - 1) + 1 = 2 * q - 1 := by ring
  rw [e1, e2] at hb
  have hle : Dd d q ≤ ((q : ℝ) - 1) ^ d := by
    unfold Dd
    linarith
  rw [Cdq, le_div_iff₀ hD]
  have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 ^ d)
  linarith

/-- `C^{MZ}_d(q) ≥ 2^d` whenever `D^{MZ}_d(q) > 0`, `d ≥ 1` and `q ≥ 1`. -/
lemma two_pow_le_CMZ {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hD : 0 < DMZ d q) :
    (2 : ℝ) ^ d ≤ CMZ d q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (2 : ℝ) ≤ 2 ^ d := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hp : ((q : ℝ) - 1) ^ d ≤ (q : ℝ) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
  have hm := mul_le_mul_of_nonneg_left hp (by linarith : (0 : ℝ) ≤ 2 ^ d - 2)
  have hle : DMZ d q ≤ ((q : ℝ) - 1) ^ d := by
    unfold DMZ
    linarith
  rw [CMZ_eq_div_DMZ, le_div_iff₀ hD]
  have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 ^ d)
  linarith

/-- Reduction of `min_e e · c(e)` to finitely many `e`: if `c(e) ≥ 2^d` for admissible `e` and
`v ≤ e₀ 2^d`, only `e < e₀` need checking. -/
lemma ext_min_aux {d e₀ : ℕ} {v : ℝ} {c D : ℕ → ℝ} (hc : ∀ e, 0 < D e → (2 : ℝ) ^ d ≤ c e)
    (hbig : v ≤ e₀ * 2 ^ d) (hsmall : ∀ e, 1 ≤ e → e < e₀ → 0 < D e → v ≤ e * c e) :
    ∀ e, 1 ≤ e → 0 < D e → v ≤ e * c e := by
  intro e he hD
  rcases Nat.lt_or_ge e e₀ with h | h
  · exact hsmall e he h hD
  · have h1 : (e₀ : ℝ) ≤ e := by exact_mod_cast h
    have h2 := hc e hD
    have : (e₀ : ℝ) * 2 ^ d ≤ e * c e := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith

lemma one_le_pow_aux (q e : ℕ) (hq : 1 ≤ q) : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq

/-- Table 2, `d = 2`, `q = 2` (Theorem 1.3(2) column): `min_e e C_2(2^e) = 3 C_2(8) = 84/5`. -/
theorem table2_d2q2_ours :
    (84 / 5 : ℝ) = 3 * Cdq 2 (2 ^ 3) ∧
    IsLeast {x : ℝ | ∃ e : ℕ, 1 ≤ e ∧ 0 < Dd 2 (2 ^ e) ∧ x = e * Cdq 2 (2 ^ e)} (84 / 5) := by
  refine ⟨by norm_num [Cdq, Dd], ⟨3, by norm_num, by norm_num [Dd], by norm_num [Cdq, Dd]⟩, ?_⟩
  rintro x ⟨e, he, hD, rfl⟩
  refine ext_min_aux (d := 2) (e₀ := 5) (c := fun e => Cdq 2 (2 ^ e)) (D := fun e => Dd 2 (2 ^ e))
    (fun e hD => two_pow_le_Cdq (one_le_pow_aux 2 e (by norm_num)) hD) (by norm_num) ?_ e he hD
  intro e he1 he2 hD
  revert hD
  interval_cases e <;> norm_num [Cdq, Dd]

/-- Table 2, `d = 2`, `q = 2` ([MZ26, Lemma 5.6] column): `min_e e C^{MZ}_2(2^e) = 4 C^{MZ}_2(16) = 3600/163`. -/
theorem table2_d2q2_MZ :
    (3600 / 163 : ℝ) = 4 * CMZ 2 (2 ^ 4) ∧
    IsLeast {x : ℝ | ∃ e : ℕ, 1 ≤ e ∧ 0 < DMZ 2 (2 ^ e) ∧ x = e * CMZ 2 (2 ^ e)} (3600 / 163) := by
  refine ⟨by norm_num [CMZ], ⟨4, by norm_num, by norm_num [DMZ], by norm_num [CMZ]⟩, ?_⟩
  rintro x ⟨e, he, hD, rfl⟩
  refine ext_min_aux (d := 2) (e₀ := 6) (c := fun e => CMZ 2 (2 ^ e)) (D := fun e => DMZ 2 (2 ^ e))
    (fun e hD => two_pow_le_CMZ (by norm_num) (one_le_pow_aux 2 e (by norm_num)) hD) (by norm_num) ?_ e he hD
  intro e he1 he2 hD
  revert hD
  interval_cases e <;> norm_num [CMZ, DMZ]

/-- Table 2, `d = 2`, `q = 3` (Theorem 1.3(2) column): `min_e e C_2(3^e) = 2 C_2(9) = 32/3`. -/
theorem table2_d2q3_ours :
    (32 / 3 : ℝ) = 2 * Cdq 2 (3 ^ 2) ∧
    IsLeast {x : ℝ | ∃ e : ℕ, 1 ≤ e ∧ 0 < Dd 2 (3 ^ e) ∧ x = e * Cdq 2 (3 ^ e)} (32 / 3) := by
  refine ⟨by norm_num [Cdq, Dd], ⟨2, by norm_num, by norm_num [Dd], by norm_num [Cdq, Dd]⟩, ?_⟩
  rintro x ⟨e, he, hD, rfl⟩
  refine ext_min_aux (d := 2) (e₀ := 3) (c := fun e => Cdq 2 (3 ^ e)) (D := fun e => Dd 2 (3 ^ e))
    (fun e hD => two_pow_le_Cdq (one_le_pow_aux 3 e (by norm_num)) hD) (by norm_num) ?_ e he hD
  intro e he1 he2 hD
  revert hD
  interval_cases e <;> norm_num [Cdq, Dd]

/-- Table 2, `d = 2`, `q = 3` ([MZ26, Lemma 5.6] column): `min_e e C^{MZ}_2(3^e) = 3 C^{MZ}_2(27) = 1352/95`. -/
theorem table2_d2q3_MZ :
    (1352 / 95 : ℝ) = 3 * CMZ 2 (3 ^ 3) ∧
    IsLeast {x : ℝ | ∃ e : ℕ, 1 ≤ e ∧ 0 < DMZ 2 (3 ^ e) ∧ x = e * CMZ 2 (3 ^ e)} (1352 / 95) := by
  refine ⟨by norm_num [CMZ], ⟨3, by norm_num, by norm_num [DMZ], by norm_num [CMZ]⟩, ?_⟩
  rintro x ⟨e, he, hD, rfl⟩
  refine ext_min_aux (d := 2) (e₀ := 4) (c := fun e => CMZ 2 (3 ^ e)) (D := fun e => DMZ 2 (3 ^ e))
    (fun e hD => two_pow_le_CMZ (by norm_num) (one_le_pow_aux 3 e (by norm_num)) hD) (by norm_num) ?_ e he hD
  intro e he1 he2 hD
  revert hD
  interval_cases e <;> norm_num [CMZ, DMZ]

/-- Table 2, `d = 3`, `q = 2` (Theorem 1.3(2) column): `min_e e C_3(2^e) = 6 C_3(64) = 63504/1133`. -/
theorem table2_d3q2_ours :
    (63504 / 1133 : ℝ) = 6 * Cdq 3 (2 ^ 6) ∧
    IsLeast {x : ℝ | ∃ e : ℕ, 1 ≤ e ∧ 0 < Dd 3 (2 ^ e) ∧ x = e * Cdq 3 (2 ^ e)} (63504 / 1133) := by
  refine ⟨by norm_num [Cdq, Dd], ⟨6, by norm_num, by norm_num [Dd], by norm_num [Cdq, Dd]⟩, ?_⟩
  rintro x ⟨e, he, hD, rfl⟩
  refine ext_min_aux (d := 3) (e₀ := 8) (c := fun e => Cdq 3 (2 ^ e)) (D := fun e => Dd 3 (2 ^ e))
    (fun e hD => two_pow_le_Cdq (one_le_pow_aux 2 e (by norm_num)) hD) (by norm_num) ?_ e he hD
  intro e he1 he2 hD
  revert hD
  interval_cases e <;> norm_num [Cdq, Dd]

/-- Table 2, `d = 3`, `q = 2` ([MZ26, Lemma 5.6] column):
`min_e e C^{MZ}_3(2^e) = 7 C^{MZ}_3(128) = 114709448/1755769`. -/
theorem table2_d3q2_MZ :
    (114709448 / 1755769 : ℝ) = 7 * CMZ 3 (2 ^ 7) ∧
    IsLeast {x : ℝ | ∃ e : ℕ, 1 ≤ e ∧ 0 < DMZ 3 (2 ^ e) ∧ x = e * CMZ 3 (2 ^ e)}
      (114709448 / 1755769) := by
  refine ⟨by norm_num [CMZ], ⟨7, by norm_num, by norm_num [DMZ], by norm_num [CMZ]⟩, ?_⟩
  rintro x ⟨e, he, hD, rfl⟩
  refine ext_min_aux (d := 3) (e₀ := 9) (c := fun e => CMZ 3 (2 ^ e)) (D := fun e => DMZ 3 (2 ^ e))
    (fun e hD => two_pow_le_CMZ (by norm_num) (one_le_pow_aux 2 e (by norm_num)) hD) (by norm_num) ?_ e he hD
  intro e he1 he2 hD
  revert hD
  interval_cases e <;> norm_num [CMZ, DMZ]

/-- Table 2, `d = 4`, `q = 2` (Theorem 1.3(2) column):
`min_e e C_4(2^e) = 8 C_4(256) = 2122416000/14756081`. -/
theorem table2_d4q2_ours :
    (2122416000 / 14756081 : ℝ) = 8 * Cdq 4 (2 ^ 8) ∧
    IsLeast {x : ℝ | ∃ e : ℕ, 1 ≤ e ∧ 0 < Dd 4 (2 ^ e) ∧ x = e * Cdq 4 (2 ^ e)}
      (2122416000 / 14756081) := by
  refine ⟨by norm_num [Cdq, Dd], ⟨8, by norm_num, by norm_num [Dd], by norm_num [Cdq, Dd]⟩, ?_⟩
  rintro x ⟨e, he, hD, rfl⟩
  refine ext_min_aux (d := 4) (e₀ := 9) (c := fun e => Cdq 4 (2 ^ e)) (D := fun e => Dd 4 (2 ^ e))
    (fun e hD => two_pow_le_Cdq (one_le_pow_aux 2 e (by norm_num)) hD) (by norm_num) ?_ e he hD
  intro e he1 he2 hD
  revert hD
  interval_cases e <;> norm_num [Cdq, Dd]

/-- Table 2, `d = 4`, `q = 2` ([MZ26, Lemma 5.6] column):
`min_e e C^{MZ}_4(2^e) = 9 C^{MZ}_4(512) = 1402645919472/8669996473`. -/
theorem table2_d4q2_MZ :
    (1402645919472 / 8669996473 : ℝ) = 9 * CMZ 4 (2 ^ 9) ∧
    IsLeast {x : ℝ | ∃ e : ℕ, 1 ≤ e ∧ 0 < DMZ 4 (2 ^ e) ∧ x = e * CMZ 4 (2 ^ e)}
      (1402645919472 / 8669996473) := by
  refine ⟨by norm_num [CMZ], ⟨9, by norm_num, by norm_num [DMZ], by norm_num [CMZ]⟩, ?_⟩
  rintro x ⟨e, he, hD, rfl⟩
  refine ext_min_aux (d := 4) (e₀ := 11) (c := fun e => CMZ 4 (2 ^ e)) (D := fun e => DMZ 4 (2 ^ e))
    (fun e hD => two_pow_le_CMZ (by norm_num) (one_le_pow_aux 2 e (by norm_num)) hD) (by norm_num) ?_ e he hD
  intro e he1 he2 hD
  revert hD
  interval_cases e <;> norm_num [CMZ, DMZ]

/-- The printed roundings of Table 2: `22.086`, `14.232`, `56.049`, `65.333`, `143.833`, `161.782`
(and `84/5 = 16.800`, `32/3 ≈ 10.667`, `C^{MZ}_2(7) = 72/5 = 14.400`, `C^{MZ}_2(8) = 196/19 ≈ 10.316`). -/
theorem table2_decimals :
    |(3600 / 163 : ℝ) - 22.086| < 0.0005 ∧ |(1352 / 95 : ℝ) - 14.232| < 0.0005 ∧
    |(63504 / 1133 : ℝ) - 56.049| < 0.0005 ∧ |(114709448 / 1755769 : ℝ) - 65.333| < 0.0005 ∧
    |(2122416000 / 14756081 : ℝ) - 143.833| < 0.0005 ∧
    |(1402645919472 / 8669996473 : ℝ) - 161.782| < 0.0005 ∧
    (84 / 5 : ℝ) = 16.8 ∧ |(32 / 3 : ℝ) - 10.667| < 0.0005 ∧ (72 / 5 : ℝ) = 14.4 ∧
    |(196 / 19 : ℝ) - 10.316| < 0.0005 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [abs_lt]

end PaperIV
