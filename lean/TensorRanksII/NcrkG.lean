/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.NcrkDefs

/-!
# The function `g` of Theorem 1.4(2)

`g(0) = 0`, `g(4) = 6`, and `g(r) = r + g(⌊r/2⌋)` for `r ∉ {0, 4}` (`main.tex` line 180). We prove
the closed form `g(r) = 2r − s₂(r) − 1_{∃ t ≥ 0, 4·2^t ≤ r < 5·2^t}` (`main.tex` line 182),
`g ≤ f = 2r − s₂(r)`, strict monotonicity (`main.tex` line 484) and the values
`g(0), g(1), g(2), g(3), g(4), g(6) = 0, 1, 3, 4, 6, 10` (`main.tex` line 184).
-/

namespace TensorRanksII

/-- `g(0) = 0`, `g(4) = 6`, `g(r) = r + g(⌊r/2⌋)` for `r ∉ {0, 4}` (`main.tex` line 180). -/
def gfun : ℕ → ℕ
  | 0 => 0
  | (r + 1) => if r + 1 = 4 then 6 else (r + 1) + gfun ((r + 1) / 2)
decreasing_by omega

lemma gfun_zero : gfun 0 = 0 := by rw [gfun]

lemma gfun_four : gfun 4 = 6 := by
  rw [gfun]
  rfl

lemma gfun_of_ne {r : ℕ} (h0 : r ≠ 0) (h4 : r ≠ 4) : gfun r = r + gfun (r / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [gfun]
  simp only [h4, ↓reduceIte]

/-- The indicator condition `∃ t ≥ 0, 4·2^t ≤ r < 5·2^t` of `main.tex` line 182. -/
def InFourFive (r : ℕ) : Prop := ∃ t : ℕ, 4 * 2 ^ t ≤ r ∧ r < 5 * 2 ^ t

lemma inFourFive_iff_half {r : ℕ} (h4 : r ≠ 4) : InFourFive r ↔ InFourFive (r / 2) := by
  constructor
  · rintro ⟨t, h1, h2⟩
    cases t with
    | zero =>
      rw [pow_zero] at h1 h2
      omega
    | succ t =>
      rw [pow_succ] at h1 h2
      exact ⟨t, by omega, by omega⟩
  · rintro ⟨t, h1, h2⟩
    refine ⟨t + 1, ?_, ?_⟩ <;> rw [pow_succ] <;> omega

lemma not_inFourFive_zero : ¬ InFourFive 0 := by
  rintro ⟨t, h1, -⟩
  have := Nat.one_le_two_pow (n := t)
  omega

lemma inFourFive_four : InFourFive 4 := ⟨0, by norm_num, by norm_num⟩

lemma fpc_four : fpc 4 = 7 := by
  rw [fpc_of_pos (by norm_num), show (4 : ℕ) / 2 = 2 from rfl, fpc_of_pos (by norm_num),
    show (2 : ℕ) / 2 = 1 from rfl, fpc_of_pos (by norm_num), show (1 : ℕ) / 2 = 0 from rfl,
    fpc_zero]

open Classical in
/-- `g(r) + 1_{4·2^t ≤ r < 5·2^t} = f(r)`. -/
lemma gfun_add_ind (r : ℕ) : gfun r + (if InFourFive r then 1 else 0) = fpc r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    rw [gfun_zero, fpc_zero, ite_eq_right not_inFourFive_zero]
  by_cases h4 : r = 4
  · subst h4
    rw [gfun_four, fpc_four, ite_eq_left inFourFive_four]
  have h := ih (r / 2) (by omega)
  rw [gfun_of_ne (by omega) h4, fpc_of_pos hpos, ← h]
  have hiff := inFourFive_iff_half h4
  by_cases hi : InFourFive r
  · rw [ite_eq_left hi, ite_eq_left (hiff.mp hi)]
    omega
  · rw [ite_eq_right hi, ite_eq_right (fun h' => hi (hiff.mpr h'))]
    omega

open Classical in
/-- **Closed form** (`main.tex` line 182): `g(r) = 2r − s₂(r) − 1_{∃ t ≥ 0, 4·2^t ≤ r < 5·2^t}`. -/
theorem gfun_eq (r : ℕ) :
    gfun r = 2 * r - (Nat.digits 2 r).sum - (if InFourFive r then 1 else 0) := by
  have h := gfun_add_ind r
  rw [fpc_eq] at h
  change gfun r = 2 * r - popc r - _
  omega

lemma gfun_le_fpc (r : ℕ) : gfun r ≤ fpc r := by
  classical
  have h := gfun_add_ind r
  omega

/-- `g` is strictly increasing (`main.tex` line 484). -/
lemma gfun_lt_succ (r : ℕ) : gfun r < gfun (r + 1) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    rw [gfun_zero, gfun_of_ne (by norm_num) (by norm_num), show (0 + 1 : ℕ) / 2 = 0 from rfl,
      gfun_zero]
    norm_num
  by_cases h3 : r = 3
  · subst h3
    rw [gfun_of_ne (by norm_num) (by norm_num), show (3 : ℕ) / 2 = 1 from rfl,
      gfun_of_ne (by norm_num) (by norm_num), show (1 : ℕ) / 2 = 0 from rfl, gfun_zero,
      show (3 + 1 : ℕ) = 4 from rfl, gfun_four]
    norm_num
  by_cases h4 : r = 4
  · subst h4
    rw [gfun_four, gfun_of_ne (by norm_num) (by norm_num), show (4 + 1 : ℕ) / 2 = 2 from rfl,
      gfun_of_ne (by norm_num) (by norm_num), show (2 : ℕ) / 2 = 1 from rfl,
      gfun_of_ne (by norm_num) (by norm_num), show (1 : ℕ) / 2 = 0 from rfl, gfun_zero]
    norm_num
  rw [gfun_of_ne (r := r) (by omega) h4, gfun_of_ne (r := r + 1) (by omega) (by omega)]
  rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- `r = 2m`: `(r + 1) / 2 = r / 2 = m`
    have e1 : (r + 1) / 2 = m := by omega
    have e2 : r / 2 = m := by omega
    rw [e1, e2]
    omega
  · -- `r = 2m + 1`: `(r + 1) / 2 = m + 1`, `r / 2 = m`, and `g(m) < g(m + 1)` by induction
    have e1 : (r + 1) / 2 = m + 1 := by omega
    have e2 : r / 2 = m := by omega
    rw [e1, e2]
    have := ih m (by omega)
    omega

lemma gfun_strictMono : StrictMono gfun := strictMono_nat_of_lt_succ gfun_lt_succ

lemma gfun_mono : Monotone gfun := gfun_strictMono.monotone

/-- The values `g(0), g(1), g(2), g(3), g(4), g(6) = 0, 1, 3, 4, 6, 10` listed at `main.tex` line 184.
Tightness for `r ≤ 4` is proved in `NcrkTight.lean`; `r = 6` is not formalized. -/
lemma gfun_values :
    gfun 0 = 0 ∧ gfun 1 = 1 ∧ gfun 2 = 3 ∧ gfun 3 = 4 ∧ gfun 4 = 6 ∧ gfun 6 = 10 := by
  have g1 : gfun 1 = 1 := by
    rw [gfun_of_ne (by norm_num) (by norm_num), show (1 : ℕ) / 2 = 0 from rfl, gfun_zero]
  have g2 : gfun 2 = 3 := by
    rw [gfun_of_ne (by norm_num) (by norm_num), show (2 : ℕ) / 2 = 1 from rfl, g1]
  have g3 : gfun 3 = 4 := by
    rw [gfun_of_ne (by norm_num) (by norm_num), show (3 : ℕ) / 2 = 1 from rfl, g1]
  have g6 : gfun 6 = 10 := by
    rw [gfun_of_ne (by norm_num) (by norm_num), show (6 : ℕ) / 2 = 3 from rfl, g3]
  exact ⟨gfun_zero, g1, g2, g3, gfun_four, g6⟩

end TensorRanksII
