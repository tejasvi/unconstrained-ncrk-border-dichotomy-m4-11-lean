module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith

/-!
# The recursive upper bound `H₁₂` (Theorem 1.2 (1))

`H₁₂(0) = 0`, `H₁₂(4) = 6`, `H₁₂(5) = 7`, `H₁₂(8) = 13`, `H₁₂(12) = 21`, and `H₁₂(r) = r + H₁₂(⌊r/2⌋)`
otherwise.

* `H12_rec` — the recursion.
* `H12_closed` — for `r ≥ 1`, `H₁₂(r) + s₂(r) + I(r; 4, 6) + I(r; 8, 9) + I(r; 12, 13) = 2r`, i.e. the
  closed form `H₁₂(r) = 2r − s₂(r) − I(r; 4, 6) − I(r; 8, 9) − I(r; 12, 13)`, with `s₂` the binary digit
  sum and `I(r; a, b) = 1` iff `a·2ᵗ ≤ r < b·2ᵗ` for some `t ≥ 0`.
* `H12_strictMono` — `H₁₂` is strictly increasing.
* `le_H12` — every `M : ℕ → ℕ` with `M(0) = 0`, `M(4) ≤ 6`, `M(5) ≤ 7`, `M(8) ≤ 13`, `M(12) ≤ 21` and
  `M(r) ≤ r + M(⌊r/2⌋)` for `r ≥ 1` satisfies `M(r) ≤ H₁₂(r)`.
* `H12_add_three_le` — `H₁₂(r) + 3 ≤ 2r` for every `r ≥ 7`, i.e. `2r − H₁₂(r) ≥ 3`.
-/

@[expose] public section

namespace PaperIII

/-- `H₁₂` with an explicit fuel argument (structural recursion). -/
def H12aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, r =>
    if r = 0 then 0 else if r = 4 then 6 else if r = 5 then 7 else if r = 8 then 13
    else if r = 12 then 21 else r + H12aux fuel (r / 2)

/-- **`H₁₂`** (Theorem 1.2 (1)). -/
def H12 (r : ℕ) : ℕ := H12aux r r

theorem H12aux_fuel : ∀ f g r, r ≤ f → r ≤ g → H12aux f r = H12aux g r := by
  intro f
  induction f with
  | zero =>
    intro g r hf _
    obtain rfl : r = 0 := by omega
    cases g <;> simp [H12aux]
  | succ f ih =>
    intro g r hf hg
    cases g with
    | zero =>
      obtain rfl : r = 0 := by omega
      simp [H12aux]
    | succ g =>
      simp only [H12aux]
      by_cases h0 : r = 0
      · simp [h0]
      · rw [ih g (r / 2) (by omega) (by omega)]

/-- **The recursion of `H₁₂`.** -/
theorem H12_rec {r : ℕ} (h0 : r ≠ 0) (h4 : r ≠ 4) (h5 : r ≠ 5) (h8 : r ≠ 8) (h12 : r ≠ 12) :
    H12 r = r + H12 (r / 2) := by
  obtain ⟨g, rfl⟩ : ∃ g, r = g + 1 := ⟨r - 1, by omega⟩
  show H12aux (g + 1) (g + 1) = (g + 1) + H12aux ((g + 1) / 2) ((g + 1) / 2)
  simp only [H12aux, ite_eq_right h0, ite_eq_right h4, ite_eq_right h5, ite_eq_right h8, ite_eq_right h12]
  rw [H12aux_fuel g ((g + 1) / 2) ((g + 1) / 2) (by omega) le_rfl]

theorem H12_zero : H12 0 = 0 := rfl
theorem H12_four : H12 4 = 6 := by decide
theorem H12_five : H12 5 = 7 := by decide
theorem H12_eight : H12 8 = 13 := by decide
theorem H12_twelve : H12 12 = 21 := by decide

/-- **`H₁₂` is strictly increasing.** -/
theorem H12_lt_succ : ∀ r, H12 r < H12 (r + 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.lt_or_ge r 13 with hr | hr
    · interval_cases r <;> decide
    · rw [H12_rec (r := r + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
        H12_rec (r := r) (by omega) (by omega) (by omega) (by omega) (by omega)]
      have hmono : ∀ a b, a ≤ b → b < r → H12 a ≤ H12 b := by
        intro a b hab hb
        induction b, hab using Nat.le_induction with
        | base => exact le_rfl
        | succ b hab ihb => exact (ihb (by omega)).trans (ih b (by omega)).le
      have := hmono (r / 2) ((r + 1) / 2) (by omega) (by omega)
      omega

theorem H12_strictMono : StrictMono H12 := strictMono_nat_of_lt_succ H12_lt_succ

/-- **`M ≤ H₁₂`** from the base cases and the recursion `M(r) ≤ r + M(⌊r/2⌋)`. -/
theorem le_H12 (M : ℕ → ℕ) (h0 : M 0 = 0) (h4 : M 4 ≤ 6) (h5 : M 5 ≤ 7) (h8 : M 8 ≤ 13)
    (h12 : M 12 ≤ 21) (hrec : ∀ r, 1 ≤ r → M r ≤ r + M (r / 2)) : ∀ r, M r ≤ H12 r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; rw [h0]; exact Nat.zero_le _
    by_cases hr4 : r = 4
    · subst hr4; rw [H12_four]; exact h4
    by_cases hr5 : r = 5
    · subst hr5; rw [H12_five]; exact h5
    by_cases hr8 : r = 8
    · subst hr8; rw [H12_eight]; exact h8
    by_cases hr12 : r = 12
    · subst hr12; rw [H12_twelve]; exact h12
    rw [H12_rec hr0 hr4 hr5 hr8 hr12]
    have := ih (r / 2) (by omega)
    have := hrec r (by omega)
    omega

/-- **`2r − H₁₂(r) ≥ 3` for every `r ≥ 7`.** -/
theorem H12_add_three_le : ∀ r, 7 ≤ r → H12 r + 3 ≤ 2 * r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    rcases Nat.lt_or_ge r 14 with hr' | hr'
    · interval_cases r <;> decide
    · rw [H12_rec (r := r) (by omega) (by omega) (by omega) (by omega) (by omega)]
      have := ih (r / 2) (by omega) (by omega)
      omega

/-! ### The closed form -/

/-- The binary digit sum `s₂(r)`. -/
def s2 (r : ℕ) : ℕ := (Nat.digits 2 r).sum

theorem s2_rec (r : ℕ) : s2 r = s2 (r / 2) + r % 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [s2]
  · rw [s2, Nat.digits_def' (by norm_num) hr, List.sum_cons, s2]
    ring

/-- `s₂` with fuel (structural recursion, for evaluation). -/
def s2f : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, r => if r = 0 then 0 else r % 2 + s2f f (r / 2)

theorem s2f_eq : ∀ f r, r ≤ f → s2f f r = s2 r := by
  intro f
  induction f with
  | zero => intro r hr; obtain rfl : r = 0 := by omega
            simp [s2f, s2]
  | succ f ih =>
    intro r hr
    simp only [s2f]
    by_cases h0 : r = 0
    · simp [h0, s2]
    · rw [ite_eq_right h0, ih (r / 2) (by omega), s2_rec r]
      ring

/-- `I(r; a, b)`: `1` if `a·2ᵗ ≤ r < b·2ᵗ` for some `t ≥ 0`, else `0`. -/
noncomputable def Ind (a b r : ℕ) : ℕ := by
  classical
  exact if ∃ t : ℕ, a * 2 ^ t ≤ r ∧ r < b * 2 ^ t then 1 else 0

/-- `I(r; a, b)` with the search for `t` bounded by `r` (for evaluation). -/
def IndB (a b r : ℕ) : ℕ :=
  if (List.range (r + 1)).any (fun t => decide (a * 2 ^ t ≤ r ∧ r < b * 2 ^ t)) then 1 else 0

theorem Ind_eq_IndB {a : ℕ} (ha : 1 ≤ a) (b r : ℕ) : Ind a b r = IndB a b r := by
  classical
  have key : (∃ t : ℕ, a * 2 ^ t ≤ r ∧ r < b * 2 ^ t) ↔
      (List.range (r + 1)).any (fun t => decide (a * 2 ^ t ≤ r ∧ r < b * 2 ^ t)) = true := by
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨t, h1, h2⟩
      refine ⟨t, ?_, h1, h2⟩
      have := Nat.lt_two_pow_self (n := t)
      have : 2 ^ t ≤ a * 2 ^ t := Nat.le_mul_of_pos_left _ ha
      omega
    · rintro ⟨t, -, h⟩
      exact ⟨t, h⟩
  unfold Ind IndB
  by_cases h : ∃ t : ℕ, a * 2 ^ t ≤ r ∧ r < b * 2 ^ t
  · rw [ite_eq_left h, ite_eq_left (key.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (key.mpr h'))]

/-- For `r ≥ 13`, `I(r; a, b) = I(⌊r/2⌋; a, b)` when `b ≤ 13` (the three intervals of `H₁₂`). -/
theorem Ind_half {a b r : ℕ} (hb : b ≤ 13) (hr : 13 ≤ r) : Ind a b r = Ind a b (r / 2) := by
  classical
  have key : (∃ t : ℕ, a * 2 ^ t ≤ r ∧ r < b * 2 ^ t) ↔
      (∃ t : ℕ, a * 2 ^ t ≤ r / 2 ∧ r / 2 < b * 2 ^ t) := by
    constructor
    · rintro ⟨t, h1, h2⟩
      rcases t with _ | t
      · simp at h2; omega
      · refine ⟨t, ?_, ?_⟩
        · rw [pow_succ] at h1
          have : a * 2 ^ t * 2 ≤ r := by linarith [h1]
          omega
        · rw [pow_succ] at h2
          have : r < b * 2 ^ t * 2 := by linarith [h2]
          omega
    · rintro ⟨t, h1, h2⟩
      refine ⟨t + 1, ?_, ?_⟩
      · rw [pow_succ]
        have : a * (2 ^ t * 2) = a * 2 ^ t * 2 := by ring
        omega
      · rw [pow_succ]
        have : b * (2 ^ t * 2) = b * 2 ^ t * 2 := by ring
        omega
  unfold Ind
  by_cases h : ∃ t : ℕ, a * 2 ^ t ≤ r ∧ r < b * 2 ^ t
  · rw [ite_eq_left h, ite_eq_left (key.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (key.mpr h'))]

/-- **The closed form of `H₁₂`.** -/
theorem H12_closed : ∀ r, 1 ≤ r →
    H12 r + s2 r + Ind 4 6 r + Ind 8 9 r + Ind 12 13 r = 2 * r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    rcases Nat.lt_or_ge r 13 with hr' | hr'
    · rw [Ind_eq_IndB (by norm_num), Ind_eq_IndB (by norm_num), Ind_eq_IndB (by norm_num),
        ← s2f_eq r r le_rfl]
      interval_cases r <;> decide
    · have h := ih (r / 2) (by omega) (by omega)
      rw [H12_rec (r := r) (by omega) (by omega) (by omega) (by omega) (by omega), s2_rec r,
        Ind_half (by norm_num) hr', Ind_half (by norm_num) hr', Ind_half (by norm_num) hr']
      omega

end PaperIII

end
