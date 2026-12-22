module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.IntervalCases

/-!
# Iterated base-2 logarithms and the thresholds `R_K` (Theorem 1.2 (3))

* `ilog j x = log₂^{(j)}(x)`: `ilog 0 x = x`, `ilog (j + 1) x = log₂(ilog j x)`.
* `ilog_mono` — `log₂^{(j)}` is monotone where the intermediate values are `≥ 1`.
* `Rseq K = R_K`: `R_1 = 2^64`, `R_{K+1} = 2^{32 R_K}`; `cK K = c_K = (1/3)·48^{−(K−1)}`.
* `ilog_Rseq` — `log₂^{(i)}(R_{K+1}) ≥ 69` for all `i ≤ K + 1` (`K ≥ 1`).
* `natLog_le_logb`, `logb_lt_natLog_add_one` — `⌊log₂ t⌋ ≤ log₂ t < ⌊log₂ t⌋ + 1`.
-/

@[expose] public section

namespace PaperIII

open Real

/-- `log₂^{(j)}(x)`. -/
noncomputable def ilog : ℕ → ℝ → ℝ
  | 0, x => x
  | j + 1, x => logb 2 (ilog j x)

theorem ilog_zero (x : ℝ) : ilog 0 x = x := rfl

theorem ilog_succ (j : ℕ) (x : ℝ) : ilog (j + 1) x = logb 2 (ilog j x) := rfl

/-- `log₂^{(j+1)}(x) = log₂^{(j)}(log₂ x)`. -/
theorem ilog_succ' : ∀ (j : ℕ) (x : ℝ), ilog (j + 1) x = ilog j (logb 2 x)
  | 0, _ => rfl
  | j + 1, x => by rw [ilog_succ, ilog_succ' j x, ilog_succ]

/-- `log₂^{(j)}` is monotone where the intermediate values are `≥ 1`. -/
theorem ilog_mono {x y : ℝ} (hxy : y ≤ x) :
    ∀ j : ℕ, (∀ i < j, 1 ≤ ilog i y) → ilog j y ≤ ilog j x ∧ ∀ i < j, 1 ≤ ilog i x
  | 0, _ => ⟨hxy, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | j + 1, hy => by
    obtain ⟨h1, h2⟩ := ilog_mono hxy j fun i hi => hy i (by omega)
    have hj : 1 ≤ ilog j y := hy j (by omega)
    refine ⟨logb_le_logb_of_le (by norm_num) (by linarith) h1, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact h2 i hi
    · linarith

theorem logb_two_pow (n : ℕ) : logb 2 ((2 : ℝ) ^ n) = n := by
  rw [logb_pow, logb_self_eq_one (by norm_num), mul_one]

/-- `R_K`: `R_1 = 2^64`, `R_{K+1} = 2^{32 R_K}` (`Rseq 0 = 2^64` is not used). -/
def Rseq : ℕ → ℕ
  | 0 => 2 ^ 64
  | 1 => 2 ^ 64
  | K + 2 => 2 ^ (32 * Rseq (K + 1))

/-- `c_K = (1/3) · 48^{−(K−1)}`. -/
noncomputable def cK (K : ℕ) : ℝ := 1 / 3 / 48 ^ (K - 1)

theorem Rseq_succ {K : ℕ} (hK : 1 ≤ K) : Rseq (K + 1) = 2 ^ (32 * Rseq K) := by
  obtain ⟨L, rfl⟩ : ∃ L, K = L + 1 := ⟨K - 1, by omega⟩
  rfl

theorem two_pow_le_Rseq : ∀ K, 2 ^ 64 ≤ Rseq K
  | 0 => le_rfl
  | 1 => le_rfl
  | K + 2 => by
    show 2 ^ 64 ≤ 2 ^ (32 * Rseq (K + 1))
    have := two_pow_le_Rseq (K + 1)
    exact Nat.pow_le_pow_right (by norm_num) (by
      have : 64 ≤ 2 ^ 64 := by norm_num
      omega)

theorem logb_Rseq_succ {K : ℕ} (hK : 1 ≤ K) :
    logb 2 (Rseq (K + 1) : ℝ) = 32 * (Rseq K : ℝ) := by
  rw [Rseq_succ hK, Nat.cast_pow, Nat.cast_ofNat, logb_two_pow]
  push_cast; ring

/-- **`log₂^{(i)}(R_{K+1}) ≥ 69` for every `i ≤ K + 1`.** -/
theorem ilog_Rseq : ∀ K, 1 ≤ K → ∀ i ≤ K + 1, (69 : ℝ) ≤ ilog i (Rseq (K + 1))
  | 0, h => absurd h (by norm_num)
  | 1, _ => by
    intro i hi
    have h1 : logb 2 (Rseq 2 : ℝ) = 32 * 2 ^ 64 := by
      rw [logb_Rseq_succ (K := 1) le_rfl]
      norm_num [Rseq]
    have h0 : (2 : ℝ) ^ 64 ≤ Rseq 2 := by exact_mod_cast two_pow_le_Rseq 2
    interval_cases i
    · rw [ilog_zero]
      have : (69 : ℝ) ≤ 2 ^ 64 := by norm_num
      linarith
    · rw [ilog_succ, ilog_zero, h1]; norm_num
    · rw [ilog_succ, ilog_succ, ilog_zero, h1,
        show (32 * 2 ^ 64 : ℝ) = 2 ^ 69 by norm_num, logb_two_pow]
      norm_num
  | K + 2, _ => by
    intro i hi
    have IH := ilog_Rseq (K + 1) (by omega)
    have hlog : logb 2 (Rseq (K + 3) : ℝ) = 32 * Rseq (K + 2) :=
      logb_Rseq_succ (K := K + 2) (by omega)
    rcases i with _ | i
    · rw [ilog_zero]
      have h0 := IH 0 (by omega)
      rw [ilog_zero] at h0
      have : (Rseq (K + 2) : ℝ) ≤ Rseq (K + 3) := by
        rw [show K + 3 = (K + 2) + 1 by omega, Rseq_succ (by omega)]
        have hle : Rseq (K + 2) ≤ 2 ^ (32 * Rseq (K + 2)) :=
          (Nat.lt_two_pow_self (n := Rseq (K + 2))).le.trans
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast hle
      linarith
    · rw [ilog_succ', hlog]
      have hmono := ilog_mono (x := 32 * (Rseq (K + 2) : ℝ)) (y := Rseq (K + 2))
        (by have : (0 : ℝ) ≤ Rseq (K + 2) := Nat.cast_nonneg _; linarith) i
        (fun j hj => by have := IH j (by omega); linarith)
      have := IH i (by omega)
      linarith [hmono.1]

/-- `⌊log₂ t⌋ ≤ log₂ t` for `t ≥ 1`. -/
theorem natLog_le_logb {t : ℕ} (ht : 1 ≤ t) : (Nat.log 2 t : ℝ) ≤ logb 2 t := by
  rw [le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast ht), rpow_natCast]
  exact_mod_cast Nat.pow_log_le_self 2 (by omega)

/-- `log₂ t < ⌊log₂ t⌋ + 1` for `t ≥ 1`. -/
theorem logb_lt_natLog_add_one {t : ℕ} (ht : 1 ≤ t) : logb 2 t < Nat.log 2 t + 1 := by
  rw [logb_lt_iff_lt_rpow (by norm_num) (by exact_mod_cast ht)]
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) t
  rw [Nat.succ_eq_add_one] at h
  have h' : (t : ℝ) < (2 : ℝ) ^ (Nat.log 2 t + 1) := by exact_mod_cast h
  rw [← rpow_natCast] at h'
  push_cast at h'
  exact h'

end PaperIII

end
