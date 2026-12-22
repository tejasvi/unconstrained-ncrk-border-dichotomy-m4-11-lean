/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.Step2

/-!
# The bound of Theorem 1.2 and its arithmetic

`Ulog r = Usmall r` for `r ≤ 15` and `Ulog r = 2r − ⌊log₂ r⌋` for `r ≥ 16`, where `Usmall r` is Paper VI's
`H*_17(r)` except at `r = 10, 11`, where it is `17, 18` (one more): the bound `M(10) ≤ 16` is not used. This module
proves:
* `Ulog` is strictly increasing;
* the doubling identities `Ulog(2k + 1) = 2k + 1 + Ulog k` and `Ulog(2k) + 1 = 2k + Ulog k` for `k ≥ 16`;
* the lower bounds on the defect `2t − Ulog t` used in the case analysis.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

/-- The values of the bound below rank `16`: Paper VI's `H*_17(r)`, except `17` at `r = 10` and `18` at `r = 11`. -/
def Usmall (t : ℕ) : ℕ := if t = 10 then 17 else if t = 11 then 18 else H17s t

/-- The bound of Theorem 1.2: `Usmall r` for `r ≤ 15`, and `2r − ⌊log₂ r⌋` for `r ≥ 16`. -/
def Ulog (t : ℕ) : ℕ := if t < 16 then Usmall t else 2 * t - Nat.log 2 t

lemma Ulog_of_lt {t : ℕ} (h : t < 16) : Ulog t = Usmall t := by simp [Ulog, h]

lemma Ulog_of_ge {t : ℕ} (h : 16 ≤ t) : Ulog t = 2 * t - Nat.log 2 t := by
  simp [Ulog, show ¬ t < 16 by omega]

lemma log_lt_self {t : ℕ} (ht : 1 ≤ t) : Nat.log 2 t < t :=
  (Nat.lt_two_pow_self).trans_le (Nat.pow_log_le_self 2 (by omega))

lemma four_le_log {t : ℕ} (ht : 16 ≤ t) : 4 ≤ Nat.log 2 t :=
  Nat.le_log_of_pow_le (by norm_num) (by simpa using ht)

lemma log_succ_le (t : ℕ) (ht : 1 ≤ t) : Nat.log 2 (t + 1) ≤ Nat.log 2 t + 1 := by
  calc Nat.log 2 (t + 1) ≤ Nat.log 2 (t * 2) := Nat.log_mono_right (by omega)
    _ = Nat.log 2 t + 1 := Nat.log_mul_base (by norm_num) (by omega)

lemma log_double {k : ℕ} (hk : 1 ≤ k) : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
  rw [mul_comm]; exact Nat.log_mul_base (by norm_num) (by omega)

lemma log_double_succ {k : ℕ} (hk : 1 ≤ k) : Nat.log 2 (2 * k + 1) = Nat.log 2 k + 1 := by
  rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega)]
  congr 2
  omega

lemma H17s_values_0_31 : H17s 0 = 0 ∧ H17s 26 = 47 ∧ H17s 27 = 48 ∧ H17s 28 = 52 ∧ H17s 29 = 53 ∧
    H17s 30 = 56 ∧ H17s 31 = 57 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [H17s]

lemma Ulog_small : Ulog 0 = 0 ∧ Ulog 1 = 1 ∧ Ulog 2 = 3 ∧ Ulog 3 = 4 ∧ Ulog 4 = 6 ∧ Ulog 5 = 7 ∧
    Ulog 6 = 10 ∧ Ulog 7 = 11 ∧ Ulog 8 = 13 ∧ Ulog 9 = 14 ∧ Ulog 10 = 17 ∧ Ulog 11 = 18 ∧
    Ulog 12 = 20 ∧ Ulog 13 = 21 ∧ Ulog 14 = 24 ∧ Ulog 15 = 26 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, h14, h15, -⟩ := H17s_values_1_25
  have h0 := H17s_values_0_31.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Ulog, Usmall, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, h14, h15]

lemma Ulog_lt_succ (t : ℕ) : Ulog t < Ulog (t + 1) := by
  rcases Nat.lt_or_ge (t + 1) 16 with h | h
  · have hs := Ulog_small
    have ht : t < 15 := by omega
    interval_cases t <;> (try simp only [Nat.reduceAdd]) <;> omega
  rcases Nat.lt_or_ge t 16 with h' | h'
  · have ht : t = 15 := by omega
    subst ht
    rw [Ulog_small.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, Ulog_of_ge (by norm_num)]
    have : Nat.log 2 (15 + 1) = 4 := by
      rw [Nat.log_eq_iff (by norm_num)]; norm_num
    omega
  · rw [Ulog_of_ge h', Ulog_of_ge h]
    have h1 := log_succ_le t (by omega)
    have h2 := log_lt_self (t := t) (by omega)
    omega

theorem Ulog_strictMono : StrictMono Ulog := strictMono_nat_of_lt_succ Ulog_lt_succ

lemma Ulog_le_iff {s t : ℕ} : Ulog s ≤ Ulog t ↔ s ≤ t := Ulog_strictMono.le_iff_le

lemma Ulog_lt_iff {s t : ℕ} : Ulog s < Ulog t ↔ s < t := Ulog_strictMono.lt_iff_lt

lemma Ulog_double_succ {k : ℕ} (hk : 16 ≤ k) : Ulog (2 * k + 1) = 2 * k + 1 + Ulog k := by
  rw [Ulog_of_ge (by omega), Ulog_of_ge hk, log_double_succ (by omega)]
  have := log_lt_self (t := k) (by omega)
  omega

lemma Ulog_double {k : ℕ} (hk : 16 ≤ k) : Ulog (2 * k) + 1 = 2 * k + Ulog k := by
  rw [Ulog_of_ge (by omega), Ulog_of_ge hk, log_double (by omega)]
  have := log_lt_self (t := k) (by omega)
  omega

/-- `Ulog t ≤ 2t`, and the defect `2t − Ulog t` is `≥ 1` for `t ≥ 1`, `≥ 2` for `t ≥ 4`, `≥ 3` for `t ≥ 7`,
`≥ 4` for `t ≥ 9` other than `t = 10`, and `≥ j` whenever `2^j ≤ t` with `j ≥ 4`. -/
lemma Ulog_le_two_mul (t : ℕ) : Ulog t ≤ 2 * t := by
  rcases Nat.lt_or_ge t 16 with h | h
  · have := Ulog_small
    interval_cases t <;> omega
  · rw [Ulog_of_ge h]; omega

lemma Ulog_def_ge {t j : ℕ} (hj : 4 ≤ j) (ht : 2 ^ j ≤ t) : Ulog t + j ≤ 2 * t := by
  have h16 : 16 ≤ t := le_trans (by simpa using Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) hj) ht
  rw [Ulog_of_ge h16]
  have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) ht
  have := log_lt_self (t := t) (by omega)
  omega

lemma Ulog_def_small {t : ℕ} :
    (1 ≤ t → Ulog t + 1 ≤ 2 * t) ∧ (4 ≤ t → Ulog t + 2 ≤ 2 * t) ∧ (7 ≤ t → Ulog t + 3 ≤ 2 * t) ∧
      (9 ≤ t → t ≠ 10 → Ulog t + 4 ≤ 2 * t) := by
  rcases Nat.lt_or_ge t 16 with h | h
  · have := Ulog_small
    interval_cases t <;> omega
  · have := Ulog_def_ge (j := 4) le_rfl (by simpa using h)
    omega

lemma Ulog_values : Ulog 31 = 58 ∧ Ulog 33 = 61 ∧ Ulog 16 = 28 := by
  have l31 : Nat.log 2 31 = 4 := by
    rw [Nat.log_eq_iff (by norm_num)]; norm_num
  have l33 : Nat.log 2 33 = 5 := by
    rw [Nat.log_eq_iff (by norm_num)]; norm_num
  have l16 : Nat.log 2 16 = 4 := by
    rw [Nat.log_eq_iff (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [Ulog_of_ge (by norm_num), l31]
  · rw [Ulog_of_ge (by norm_num), l33]
  · rw [Ulog_of_ge (by norm_num), l16]

lemma two_mul_lt_two_pow {m : ℕ} (hm : 3 ≤ m) : 2 * m < 2 ^ m := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · have hn : n = 2 := by omega
      subst hn
      norm_num
    · have := ih h
      rw [pow_succ]
      omega

end PaperVII
