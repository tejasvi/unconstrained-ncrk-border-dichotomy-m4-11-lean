module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith

/-!
# Theorem 1.2 (2): the logarithmic defect bound (arithmetic)

The defect `Δ(r) = 2r − M(r)` is treated as an abstract function `Δ : ℕ → ℕ`. The input is the first
assertion of Theorem 1.2 (2): if `Δ(t) ≥ D` for all `t ≥ r₀`, then `Δ(r) ≥ D + 1` for all
`r ≥ R_next(D, r₀) = 2 max(D + 1, 2r₀ + 2D, 4r₀ + D − 2)`. This file formalizes the second part of
Theorem 1.2 (2); for matrix spaces over an infinite field the first assertion is proved in `LogGap.lean`
(`spaceBound_step`). With the base `Δ(t) ≥ 3` for `t ≥ 7`
(Theorem 1.2 (1)) and `Δ(t) ≥ 1` for `t ≥ 1`:

* `rnext` — `R_next(D, r₀)`; `r0seq D` — the thresholds `r̃₀(3) = 7`, `r̃₀(D + 1) = R_next(D, r̃₀(D))`.
* `r0seq_le` — `D < r̃₀(D) ≤ 8^{D−2} − D` for `D ≥ 4` (and `r̃₀(D) ≤ 8^{D−2}` for `D ≥ 3`).
* `defect_ge_log` — `Δ(r) ≥ ⌊log₂ r / 3⌋ + 2` for `r ≥ 8`, i.e. `Δ(r) ≥ ⌊(log₂ r)/3⌋ + 1 + 1_{r ≥ 7}` for
  `r ≥ 1` (`defect_ge_log_all`), the bound of Theorem 1.2 (2) (`⌊(log₂ r)/3⌋ = Nat.log 2 r / 3`).
-/

@[expose] public section

namespace PaperIII

/-- `R_next(D, r₀) = 2 max(D + 1, 2r₀ + 2D, 4r₀ + D − 2)`. -/
def rnext (D r₀ : ℕ) : ℕ := 2 * max (D + 1) (max (2 * r₀ + 2 * D) (4 * r₀ + D - 2))

/-- The thresholds `r̃₀(D)`: `r̃₀(3) = 7`, `r̃₀(D + 1) = R_next(D, r̃₀(D))` (for `D ≥ 3`; values below `3`
are not used). -/
def r0seq : ℕ → ℕ
  | 0 => 7
  | 1 => 7
  | 2 => 7
  | 3 => 7
  | D + 1 => rnext D (r0seq D)

theorem r0seq_succ {D : ℕ} (hD : 3 ≤ D) : r0seq (D + 1) = rnext D (r0seq D) := by
  obtain ⟨E, rfl⟩ : ∃ E, D = E + 3 := ⟨D - 3, by omega⟩
  rfl

theorem r0seq_four : r0seq 4 = 58 := by decide

/-- **`D < r̃₀(D) ≤ 8^{D−2} − D` for `D ≥ 4`.** -/
theorem r0seq_le : ∀ D, 4 ≤ D → D < r0seq D ∧ r0seq D + D ≤ 8 ^ (D - 2) := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base => decide
  | succ D hD ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [r0seq_succ (by omega)]
    have hmax : rnext D (r0seq D) = 8 * r0seq D + 2 * D - 4 := by
      unfold rnext
      have : max (D + 1) (max (2 * r0seq D + 2 * D) (4 * r0seq D + D - 2)) = 4 * r0seq D + D - 2 := by
        omega
      rw [this]
      omega
    rw [hmax, show D + 1 - 2 = (D - 2) + 1 by omega, pow_succ]
    constructor <;> omega

theorem r0seq_le_pow : ∀ D, 3 ≤ D → r0seq D ≤ 8 ^ (D - 2) := by
  intro D hD
  rcases Nat.eq_or_lt_of_le hD with rfl | hD'
  · decide
  · have := r0seq_le D hD'
    omega

theorem r0seq_three : r0seq 3 = 7 := rfl

/-- **Theorem 1.2 (2), the thresholds:** from the base `Δ(t) ≥ 3` for `t ≥ 7` and the first assertion of
Theorem 1.2 (2) (`hstep`), `Δ(t) ≥ D` for every `t ≥ r̃₀(D)`. -/
theorem defect_ge_of_threshold (Δ : ℕ → ℕ) (hbase : ∀ t, 7 ≤ t → 3 ≤ Δ t)
    (hstep : ∀ D r₀, 1 ≤ D → 1 ≤ r₀ → (∀ t, r₀ ≤ t → D ≤ Δ t) → ∀ r, rnext D r₀ ≤ r → D + 1 ≤ Δ r) :
    ∀ D, 3 ≤ D → ∀ t, r0seq D ≤ t → D ≤ Δ t := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base => intro t ht; exact hbase t (by simpa [r0seq_three] using ht)
  | succ D hD ih =>
    intro t ht
    rw [r0seq_succ hD] at ht
    have h7 : 1 ≤ r0seq D := by
      rcases Nat.eq_or_lt_of_le hD with rfl | hD'
      · decide
      · have := r0seq_le D hD'; omega
    exact hstep D (r0seq D) (by omega) h7 ih t ht

/-- **Theorem 1.2 (2):** `Δ(r) ≥ ⌊(log₂ r)/3⌋ + 2` for every `r ≥ 8`. -/
theorem defect_ge_log (Δ : ℕ → ℕ) (hbase : ∀ t, 7 ≤ t → 3 ≤ Δ t)
    (hstep : ∀ D r₀, 1 ≤ D → 1 ≤ r₀ → (∀ t, r₀ ≤ t → D ≤ Δ t) → ∀ r, rnext D r₀ ≤ r → D + 1 ≤ Δ r)
    (r : ℕ) (hr : 8 ≤ r) : Nat.log 2 r / 3 + 2 ≤ Δ r := by
  set D := Nat.log 2 r / 3 + 2 with hD
  have hD3 : 3 ≤ D := by
    have : 3 ≤ Nat.log 2 r := by
      have := Nat.log_mono_right (b := 2) hr
      have h8 : Nat.log 2 8 = 3 := by decide
      omega
    omega
  refine defect_ge_of_threshold Δ hbase hstep D hD3 r ?_
  refine (r0seq_le_pow D hD3).trans ?_
  -- `8^{D−2} = 2^{3 ⌊log₂ r / 3⌋} ≤ 2^{log₂ r} ≤ r`
  rw [show D - 2 = Nat.log 2 r / 3 by omega, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
  calc 2 ^ (3 * (Nat.log 2 r / 3)) ≤ 2 ^ Nat.log 2 r :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ r := Nat.pow_log_le_self 2 (by omega)

/-- **Theorem 1.2 (2), all `r ≥ 1`:** with also `Δ(t) ≥ 1` for `t ≥ 1` (Derksen–Makam),
`Δ(r) ≥ ⌊(log₂ r)/3⌋ + 1 + 1_{r ≥ 7}`. -/
theorem defect_ge_log_all (Δ : ℕ → ℕ) (hone : ∀ t, 1 ≤ t → 1 ≤ Δ t) (hbase : ∀ t, 7 ≤ t → 3 ≤ Δ t)
    (hstep : ∀ D r₀, 1 ≤ D → 1 ≤ r₀ → (∀ t, r₀ ≤ t → D ≤ Δ t) → ∀ r, rnext D r₀ ≤ r → D + 1 ≤ Δ r)
    (r : ℕ) (hr : 1 ≤ r) : Nat.log 2 r / 3 + 1 + (if 7 ≤ r then 1 else 0) ≤ Δ r := by
  rcases Nat.lt_or_ge r 7 with h7 | h7
  · rw [ite_eq_right (by omega)]
    have : Nat.log 2 r < 3 := by
      have := Nat.log_mono_right (b := 2) (show r ≤ 7 by omega)
      have h : Nat.log 2 7 = 2 := by decide
      omega
    have := hone r hr
    omega
  · rw [ite_eq_left h7]
    rcases Nat.eq_or_lt_of_le h7 with rfl | h8
    · have := hbase 7 le_rfl
      have h : Nat.log 2 7 = 2 := by decide
      omega
    · exact defect_ge_log Δ hbase hstep r h8

end PaperIII

end
