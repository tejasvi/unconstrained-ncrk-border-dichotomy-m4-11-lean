module

public import PaperIII.ILog
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Sqrt

/-!
# Theorem 1.2 (3): the super-logarithmic bootstrap (arithmetic)

The defect is an abstract `Δ : ℕ → ℕ` with
* `Δ(t) ≤ t` for `t ≥ 1` (the scalar spaces `{u I_t}` give `M(t) ≥ t`);
* `Δ(t) ≥ ⌊(log₂ t)/3⌋ + 2` for `t ≥ 8` (Theorem 1.2 (2), `defect_ge_log`);
* `Bootstrap Δ` — the conclusion of Lemma 4.2 in the form used here (for `r ≥ 16 r₀`).

`defect_superlog`: for every `K ≥ 1` and `r ≥ R_K`, `Δ(r) ≥ c_K ∏_{j=1}^{K} log₂^{(j)} r`, with `R_1 = 2^64`,
`R_{K+1} = 2^{32 R_K}`, `c_K = (1/3)·48^{−(K−1)}`. The induction step follows the paper; the
estimates are slightly coarser where that suffices (the ratio `∏ y_j / x_j ≥ 62/69` instead of `0.9`;
`0.99 · (62/69)/40 > 1/48`).
-/

@[expose] public section

namespace PaperIII

open Real

/-- **Lemma 4.2** in the form used in Theorem 1.2 (3): if `Δ(t) ≥ D` for `t ≥ r₀`, `3η < D` and
`Δ(t) ≥ 4η + 1` for `t ≥ ⌈(D − 3η + 1)/2⌉`, then `Δ(r) ≥ D + η + 1` for every `r ≥ 16 r₀`. -/
def Bootstrap (Δ : ℕ → ℕ) : Prop :=
  ∀ D r₀ η : ℕ, 1 ≤ D → 1 ≤ r₀ → (∀ t, r₀ ≤ t → D ≤ Δ t) → 3 * η < D →
    (∀ t, (D - 3 * η + 2) / 2 ≤ t → 4 * η + 1 ≤ Δ t) → ∀ r, 16 * r₀ ≤ r → D + η + 1 ≤ Δ r

/-- Weierstrass: `∏ aⱼ ≥ 1 − ∑ (1 − aⱼ)` for `aⱼ ∈ [0, 1]`. -/
theorem one_sub_sum_le_prod (a : ℕ → ℝ) :
    ∀ n, (∀ j < n, 0 ≤ a j ∧ a j ≤ 1) →
      1 - ∑ j ∈ Finset.range n, (1 - a j) ≤ ∏ j ∈ Finset.range n, a j ∧
        ∏ j ∈ Finset.range n, a j ≤ 1
  | 0, _ => by simp
  | n + 1, h => by
    obtain ⟨h1, h2⟩ := one_sub_sum_le_prod a n fun j hj => h j (by omega)
    obtain ⟨ha0, ha1⟩ := h n (by omega)
    have hp0 : 0 ≤ ∏ j ∈ Finset.range n, a j :=
      Finset.prod_nonneg fun j hj => (h j (by simp at hj; omega)).1
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    constructor <;> nlinarith

/-- `48 (n + 1) ≤ 2ⁿ` for `n ≥ 10`. -/
theorem forty_eight_mul_le_two_pow : ∀ n, 10 ≤ n → 48 * (n + 1) ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

/-- `48 x ≤ 2^x` for real `x ≥ 10`. -/
theorem forty_eight_mul_le_rpow {x : ℝ} (hx : 10 ≤ x) : 48 * x ≤ (2 : ℝ) ^ x := by
  set n := ⌊x⌋₊ with hn
  have hn10 : 10 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hxn : x < n + 1 := Nat.lt_floor_add_one x
  have h1 : (2 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ x :=
    rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))
  have h2 : (48 * (n + 1) : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
    rw [rpow_natCast]; exact_mod_cast forty_eight_mul_le_two_pow n hn10
  nlinarith

/-- `log₂(x) ≥ log₂(u) − 1` when `x ≥ u/2 > 0`. -/
theorem logb_ge_logb_sub_one {x u : ℝ} (hu : 0 < u) (hx : u / 2 ≤ x) :
    logb 2 u - 1 ≤ logb 2 x := by
  have : logb 2 (u / 2) = logb 2 u - 1 := by
    rw [logb_div hu.ne' (by norm_num), logb_self_eq_one (by norm_num)]
  rw [← this]
  exact logb_le_logb_of_le (by norm_num) (by linarith) hx

/-- The chain `uⱼ = log₂^{(j+1)}(L)`: from `u_{K−1} ≥ 69` and `uⱼ = 2^{u_{j+1}}`,
`u_{K−1−m} ≥ 69·2^m` and `u_{K−1−m} ≥ 30·48^m`. -/
theorem chain_bound (u : ℕ → ℝ) (K : ℕ) (htop : 69 ≤ u (K - 1))
    (hrec : ∀ j, j + 1 < K → u j = (2 : ℝ) ^ u (j + 1)) :
    ∀ m, m ≤ K - 1 → 69 * 2 ^ m ≤ u (K - 1 - m) ∧ 30 * 48 ^ m ≤ u (K - 1 - m) := by
  intro m hm
  induction m with
  | zero => simp only [pow_zero, mul_one, Nat.sub_zero]; constructor <;> linarith
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hj : K - 1 - (m + 1) + 1 = K - 1 - m := by omega
    have hrec' := hrec (K - 1 - (m + 1)) (by omega)
    rw [hj] at hrec'
    have h1m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hb := forty_eight_mul_le_rpow (x := u (K - 1 - m)) (by linarith)
    rw [hrec']
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    constructor
    · rw [pow_succ]; nlinarith
    · rw [pow_succ]; nlinarith


theorem cK_pos (K : ℕ) : 0 < cK K := by unfold cK; positivity

theorem cK_succ {K : ℕ} (hK : 1 ≤ K) : cK (K + 1) = cK K / 48 := by
  unfold cK
  rw [show K + 1 - 1 = (K - 1) + 1 by omega, pow_succ]
  field_simp

theorem ilog_Rseq_ge_one : ∀ K, 1 ≤ K → ∀ i ≤ K, (1 : ℝ) ≤ ilog i (Rseq K)
  | 0, h => absurd h (by norm_num)
  | 1, _ => by
    intro i hi
    have h1 : (Rseq 1 : ℝ) = 2 ^ 64 := by norm_num [Rseq]
    interval_cases i
    · rw [ilog_zero, h1]; norm_num
    · rw [ilog_succ, ilog_zero, h1, logb_two_pow]; norm_num
  | K + 2, _ => by
    intro i hi
    have := ilog_Rseq (K + 1) (by omega) i (by omega)
    linarith

/-- **Theorem 1.2 (3)** (arithmetic): `Δ(r) ≥ c_K ∏_{j=1}^{K} log₂^{(j)} r` for `r ≥ R_K`. -/
theorem defect_superlog (Δ : ℕ → ℕ) (hle : ∀ t, 1 ≤ t → Δ t ≤ t)
    (hlog : ∀ t, 8 ≤ t → Nat.log 2 t / 3 + 2 ≤ Δ t) (hboot : Bootstrap Δ) :
    ∀ K, 1 ≤ K → ∀ r : ℕ, Rseq K ≤ r →
      cK K * ∏ j ∈ Finset.range K, ilog (j + 1) (r : ℝ) ≤ Δ r := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    intro r hr
    have hr8 : 8 ≤ r := le_trans (by norm_num [Rseq]) hr
    have h := hlog r hr8
    have hl := logb_lt_natLog_add_one (t := r) (by omega)
    have hdiv : (Nat.log 2 r : ℝ) ≤ 3 * ((Nat.log 2 r / 3 : ℕ) : ℝ) + 2 := by
      have h1 := Nat.div_add_mod (Nat.log 2 r) 3
      have h2 := Nat.mod_lt (Nat.log 2 r) (show 0 < 3 by norm_num)
      have : Nat.log 2 r ≤ 3 * (Nat.log 2 r / 3) + 2 := by omega
      exact_mod_cast this
    have hΔ : ((Nat.log 2 r / 3 : ℕ) : ℝ) + 2 ≤ Δ r := by exact_mod_cast h
    simp only [cK, Finset.prod_range_one, ilog_succ, ilog_zero, Nat.sub_self, pow_zero, div_one]
    linarith
  | succ K hK ih =>
    intro r hr
    have hRK64 : (2 : ℝ) ^ 64 ≤ Rseq K := by exact_mod_cast two_pow_le_Rseq K
    have hRsucc := Rseq_succ hK
    have hr64 : 2 ^ 64 ≤ r := le_trans (two_pow_le_Rseq (K + 1)) hr
    have hr1 : 1 ≤ r := le_trans (Nat.one_le_two_pow) hr64
    set L := logb 2 (r : ℝ) with hL
    have hL32 : 32 * (Rseq K : ℝ) ≤ L := by
      have h2 : ((2 : ℝ) ^ (32 * Rseq K)) ≤ (r : ℝ) := by
        have h3 : 2 ^ (32 * Rseq K) ≤ r := hRsucc ▸ hr
        exact_mod_cast h3
      have := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
      rw [logb_two_pow] at this
      push_cast at this
      exact this
    have hLbig : (2 : ℝ) ^ 69 ≤ L := by
      have : (2 : ℝ) ^ 69 = 32 * 2 ^ 64 := by norm_num
      nlinarith
    have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hLbig
    -- iterated logs of `r` are `≥ 69` up to order `K + 1`
    have hR69 := ilog_Rseq K hK
    have hr_ge : (Rseq (K + 1) : ℝ) ≤ r := by exact_mod_cast hr
    have hr69 : ∀ i ≤ K + 1, (69 : ℝ) ≤ ilog i r := fun i hi =>
      le_trans (hR69 i hi) (ilog_mono hr_ge i fun j hj => by
        have := hR69 j (by omega); linarith).1
    -- `uⱼ = log₂^{(j+1)} L = log₂^{(j+2)} r`, `vⱼ = log₂^{(j+1)} (L/32)`
    set u : ℕ → ℝ := fun j => ilog (j + 1) L with hu
    set v : ℕ → ℝ := fun j => ilog (j + 1) (L / 32) with hv
    have hu_r : ∀ j, u j = ilog (j + 2) r := fun j => by
      simp only [hu]
      rw [show j + 2 = (j + 1) + 1 by omega, ilog_succ' (j + 1)]
    have hu69 : ∀ j < K, (69 : ℝ) ≤ u j := fun j hj => by
      rw [hu_r]; exact hr69 (j + 2) (by omega)
    have hurec : ∀ j, j + 1 < K → u j = (2 : ℝ) ^ u (j + 1) := fun j hj => by
      have e : u (j + 1) = logb 2 (u j) := by simp only [hu]; rw [ilog_succ (j + 1)]
      rw [e, rpow_logb (by norm_num) (by norm_num) (by linarith [hu69 j (by omega)])]
    have hchain := chain_bound u K (hu69 (K - 1) (by omega)) hurec
    have hv0 : v 0 = u 0 - 5 := by
      simp only [hv, hu, ilog_succ, ilog_zero]
      rw [logb_div hLpos.ne' (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num, logb_two_pow]
      norm_num
    have hvu : ∀ j < K, u j / 2 ≤ v j ∧ (1 ≤ j → u j - 1 ≤ v j) := by
      intro j hj
      induction j with
      | zero =>
        have := hu69 0 hj
        exact ⟨by rw [hv0]; linarith, fun h => absurd h (by norm_num)⟩
      | succ j ihj =>
        obtain ⟨h1, -⟩ := ihj (by omega)
        have hu0 := hu69 j (by omega)
        have hlb := logb_ge_logb_sub_one (x := v j) (u := u j) (by linarith) h1
        have e1 : v (j + 1) = logb 2 (v j) := by simp only [hv]; rw [ilog_succ (j + 1)]
        have e2 : u (j + 1) = logb 2 (u j) := by simp only [hu]; rw [ilog_succ (j + 1)]
        have hu1 := hu69 (j + 1) hj
        refine ⟨?_, fun _ => ?_⟩
        · rw [e1]; rw [e2] at hu1; rw [e2]; linarith
        · rw [e1, e2]; exact hlb
    have hpos32 : ∀ i ≤ K, (1 : ℝ) ≤ ilog i (L / 32) := by
      intro i hi
      rcases i with _ | i
      · rw [ilog_zero]; linarith
      · have := (hvu i (by omega)).1
        have := hu69 i (by omega)
        show 1 ≤ v i
        linarith
    have hvle : ∀ j < K, v j ≤ u j := fun j hj =>
      (ilog_mono (show L / 32 ≤ L by linarith) (j + 1) fun i hi => hpos32 i (by omega)).1
    -- `∏ vⱼ ≥ (62/69) ∏ uⱼ`
    have hprod : (62 / 69 : ℝ) * ∏ j ∈ Finset.range K, u j ≤ ∏ j ∈ Finset.range K, v j := by
      set a : ℕ → ℝ := fun j => v j / u j with ha_def
      have hupos : ∀ j < K, 0 < u j := fun j hj => by linarith [hu69 j hj]
      have ha : ∀ j < K, 0 ≤ a j ∧ a j ≤ 1 := fun j hj => by
        have := (hvu j hj).1
        refine ⟨div_nonneg (by linarith [hupos j hj]) (hupos j hj).le, ?_⟩
        rw [div_le_one (hupos j hj)]; exact hvle j hj
      have hterm : ∀ j ∈ Finset.range K, 1 - a j ≤
          (if j = 0 then 5 / 69 else 0) + 1 / 69 * (1 / 2 : ℝ) ^ (K - 1 - j) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hup := hupos j hj
        have hgeo : (0 : ℝ) ≤ 1 / 69 * (1 / 2 : ℝ) ^ (K - 1 - j) := by positivity
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [ite_eq_left rfl]
          have : 1 - a 0 = 5 / u 0 := by
            simp only [ha_def]; rw [hv0]; field_simp; ring
          rw [this]
          have := hu69 0 hj
          have : 5 / u 0 ≤ 5 / 69 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
          linarith
        · rw [ite_eq_right (by omega), zero_add]
          have h1 := (hvu j hj).2 hj0
          have h2 := (hchain (K - 1 - j) (by omega)).1
          rw [show K - 1 - (K - 1 - j) = j by omega] at h2
          have : 1 - a j ≤ 1 / u j := by
            simp only [ha_def]
            have e : 1 - v j / u j = (u j - v j) / u j := by field_simp
            rw [e]
            exact div_le_div_of_nonneg_right (by linarith) hup.le
          refine this.trans ?_
          have hp : (0 : ℝ) < 69 * 2 ^ (K - 1 - j) := by positivity
          calc 1 / u j ≤ 1 / (69 * 2 ^ (K - 1 - j)) := one_div_le_one_div_of_le hp h2
            _ = 1 / 69 * (1 / 2 : ℝ) ^ (K - 1 - j) := by rw [one_div_pow]; field_simp
      have hsum : ∑ j ∈ Finset.range K, (1 - a j) ≤ 7 / 69 := by
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range K) 0, ite_eq_left (by simp; omega),
          ← Finset.mul_sum]
        have hrefl : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (K - 1 - j) =
            ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := Finset.sum_range_reflect (fun j => (1 / 2 : ℝ) ^ j) K
        rw [hrefl]
        have := sum_geometric_two_le K
        nlinarith
      have hw := (one_sub_sum_le_prod a K ha).1
      have hsplit : ∏ j ∈ Finset.range K, v j =
          (∏ j ∈ Finset.range K, a j) * ∏ j ∈ Finset.range K, u j := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp only [ha_def]
        field_simp [(hupos j hj).ne']
      rw [hsplit]
      have hpu : 0 ≤ ∏ j ∈ Finset.range K, u j :=
        Finset.prod_nonneg fun j hj => (hupos j (Finset.mem_range.mp hj)).le
      nlinarith
    -- `P = c_K ∏ vⱼ ≥ 5`
    set P := cK K * ∏ j ∈ Finset.range K, v j with hPdef
    have hP5 : 5 ≤ P := by
      have hsucc : ∏ j ∈ Finset.range K, v j =
          (∏ j ∈ Finset.range (K - 1), v (j + 1)) * v 0 := by
        rw [show K = (K - 1) + 1 by omega, Finset.prod_range_succ']
        simp
      have hrest : 1 ≤ ∏ j ∈ Finset.range (K - 1), v (j + 1) := by
        calc (1 : ℝ) = ∏ j ∈ Finset.range (K - 1), (1 : ℝ) := by simp
          _ ≤ ∏ j ∈ Finset.range (K - 1), v (j + 1) := by
            refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun j hj => ?_
            rw [Finset.mem_range] at hj
            have := (hvu (j + 1) (by omega)).2 (by omega)
            have := hu69 (j + 1) (by omega)
            linarith
      have hu0 := (hchain (K - 1) le_rfl).2
      rw [show K - 1 - (K - 1) = 0 by omega] at hu0
      have hv0' : 15 * (48 : ℝ) ^ (K - 1) ≤ v 0 := by
        rw [hv0]; have := hu69 0 (by omega); linarith
      have hcK : cK K * (15 * (48 : ℝ) ^ (K - 1)) = 5 := by
        unfold cK; field_simp; ring
      have hv0pos : 0 ≤ v 0 := by linarith [hu69 0 (by omega)]
      rw [hPdef, hsucc]
      have h48 : (0 : ℝ) < 48 ^ (K - 1) := by positivity
      calc (5 : ℝ) = cK K * (15 * 48 ^ (K - 1)) := hcK.symm
        _ ≤ cK K * v 0 := mul_le_mul_of_nonneg_left hv0' (cK_pos K).le
        _ ≤ cK K * ((∏ j ∈ Finset.range (K - 1), v (j + 1)) * v 0) := by
          apply mul_le_mul_of_nonneg_left _ (cK_pos K).le
          nlinarith
    -- `s₀ = ⌊√r⌋`, `D₀ = ⌊log₂ s₀ / 3⌋ + 2 > L/8`
    set s0 := Nat.sqrt r with hs0
    have hs0sq : s0 * s0 ≤ r := Nat.sqrt_le r
    have hs0lt : r < (s0 + 1) * (s0 + 1) := Nat.lt_succ_sqrt r
    have hs8 : 8 ≤ s0 := Nat.le_sqrt'.mpr (le_trans (by norm_num) hr64)
    set D0 := Nat.log 2 s0 / 3 + 2 with hD0def
    have hlogs0 : L / 2 - 1 < logb 2 (s0 : ℝ) := by
      have hnat : r < 4 * (s0 * s0) := by nlinarith
      have h4 : (r : ℝ) < 4 * (s0 : ℝ) ^ 2 := by
        have : (r : ℝ) < 4 * ((s0 : ℝ) * s0) := by exact_mod_cast hnat
        rw [sq]; exact this
      have hs0pos : (0 : ℝ) < s0 := by exact_mod_cast (by omega : 0 < s0)
      have := logb_lt_logb (b := 2) (by norm_num) (by exact_mod_cast (by omega : 0 < r)) h4
      rw [logb_mul (by norm_num) (by positivity), logb_pow, show (4 : ℝ) = 2 ^ 2 by norm_num,
        logb_two_pow] at this
      push_cast at this
      linarith
    have hD0big : L / 8 < (D0 : ℝ) := by
      have hl := logb_lt_natLog_add_one (t := s0) (by omega)
      have hdiv : (Nat.log 2 s0 : ℝ) ≤ 3 * ((Nat.log 2 s0 / 3 : ℕ) : ℝ) + 2 := by
        have : Nat.log 2 s0 ≤ 3 * (Nat.log 2 s0 / 3) + 2 := by omega
        exact_mod_cast this
      have : (D0 : ℝ) = ((Nat.log 2 s0 / 3 : ℕ) : ℝ) + 2 := by rw [hD0def]; push_cast; ring
      rw [this]
      linarith
    have hD0 : ∀ t, s0 ≤ t → D0 ≤ Δ t := fun t ht => by
      have h1 := hlog t (by omega)
      have h2 := Nat.log_mono_right (b := 2) ht
      omega
    -- `t* = ⌈D₀/4⌉`; for `t ≥ t*`, `Δ(t) ≥ P` by the induction hypothesis
    set ts := (D0 + 3) / 4 with hts
    have hD0RK : 4 * Rseq K < D0 := by
      have : (4 * Rseq K : ℝ) < D0 := by linarith
      exact_mod_cast this
    have hP : ∀ t, ts ≤ t → P ≤ Δ t := by
      intro t ht
      have htR : Rseq K ≤ t := by omega
      have h1 := ih t htR
      refine le_trans ?_ h1
      apply mul_le_mul_of_nonneg_left _ (cK_pos K).le
      have htL : L / 32 ≤ (t : ℝ) := by
        have : (D0 : ℝ) ≤ 4 * t := by
          have : D0 ≤ 4 * t := by omega
          exact_mod_cast this
        linarith
      refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j hj => ?_)
      · rw [Finset.mem_range] at hj
        have := hpos32 (j + 1) (by omega)
        show (0 : ℝ) ≤ v j
        linarith
      · rw [Finset.mem_range] at hj
        exact (ilog_mono htL (j + 1) fun i hi => hpos32 i (by omega)).1
    -- `η = ⌊P/5⌋`
    set η := ⌊P / 5⌋₊ with hη
    have hη_le : (η : ℝ) ≤ P / 5 := Nat.floor_le (by linarith)
    have hη_lt : P / 5 < η + 1 := Nat.lt_floor_add_one _
    have h4η : ∀ t, ts ≤ t → 4 * η + 1 ≤ Δ t := fun t ht => by
      have := hP t ht
      have : ((4 * η + 1 : ℕ) : ℝ) ≤ Δ t := by push_cast; linarith
      exact_mod_cast this
    have h6η : 6 * η < D0 := by
      have hts1 : 1 ≤ ts := by omega
      have h1 := hP ts le_rfl
      have h2 : (Δ ts : ℝ) ≤ ts := by exact_mod_cast hle ts hts1
      have h3 : (ts : ℝ) * 4 ≤ D0 + 3 := by
        have : ts * 4 ≤ D0 + 3 := by omega
        exact_mod_cast this
      have h4 : (8 : ℝ) ≤ D0 := by
        have : 2 ^ 69 / 8 ≤ L / 8 := by linarith
        have : (8 : ℝ) ≤ 2 ^ 69 / 8 := by norm_num
        linarith
      have : ((6 * η : ℕ) : ℝ) < D0 := by push_cast; nlinarith
      exact_mod_cast this
    -- iterating Lemma 4.2
    have hiter : ∀ i, ∀ t, 16 ^ i * s0 ≤ t → D0 + i * (η + 1) ≤ Δ t := by
      intro i
      induction i with
      | zero => intro t ht; simpa using hD0 t (by simpa using ht)
      | succ i ihi =>
        intro t ht
        have h := hboot (D0 + i * (η + 1)) (16 ^ i * s0) η (by omega)
          (Nat.one_le_iff_ne_zero.mpr (by positivity)) ihi (by omega)
          (fun t' ht' => h4η t' (by omega)) t (by rw [pow_succ] at ht; linarith)
        rw [show D0 + (i + 1) * (η + 1) = D0 + i * (η + 1) + η + 1 by ring]
        exact h
    -- `s_N = 16^N s₀ ≤ r` for `N = ⌊⌊log₂ r⌋ / 8⌋`
    set N := Nat.log 2 r / 8 with hN
    have hsN : 16 ^ N * s0 ≤ r := by
      have h1 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
      have h2 : (16 ^ N) * (16 ^ N) ≤ 2 ^ Nat.log 2 r := by
        rw [← pow_add, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : (16 ^ N * s0) * (16 ^ N * s0) ≤ r * r := by
        calc (16 ^ N * s0) * (16 ^ N * s0) = (16 ^ N * 16 ^ N) * (s0 * s0) := by ring
          _ ≤ r * r := Nat.mul_le_mul (h2.trans h1) hs0sq
      exact Nat.mul_self_le_mul_self_iff.mp h3
    have hfin := hiter N r hsN
    -- the real estimate
    have hNL : L / 8 - 1 ≤ (N : ℝ) := by
      have hl := logb_lt_natLog_add_one (t := r) hr1
      have : Nat.log 2 r ≤ 8 * N + 7 := by omega
      have : (Nat.log 2 r : ℝ) ≤ 8 * N + 7 := by exact_mod_cast this
      linarith
    have hΔr : (N : ℝ) * (η + 1) ≤ Δ r := by
      have : ((N * (η + 1) : ℕ) : ℝ) ≤ Δ r := by
        have : N * (η + 1) ≤ Δ r := by omega
        exact_mod_cast this
      push_cast at this
      linarith
    have hprodK : ∏ j ∈ Finset.range (K + 1), ilog (j + 1) (r : ℝ) =
        (∏ j ∈ Finset.range K, u j) * L := by
      rw [Finset.prod_range_succ']
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [hu_r]
    rw [hprodK, cK_succ hK]
    have hpu : 0 ≤ ∏ j ∈ Finset.range K, u j :=
      Finset.prod_nonneg fun j hj => by linarith [hu69 j (Finset.mem_range.mp hj)]
    have hcpos := cK_pos K
    have hPbound : cK K * (62 / 69 * ∏ j ∈ Finset.range K, u j) ≤ P :=
      mul_le_mul_of_nonneg_left hprod hcpos.le
    have hN0 : 0 ≤ L / 8 - 1 := by linarith
    have hstep1 : (L / 8 - 1) * (P / 5) ≤ (N : ℝ) * (η + 1) :=
      mul_le_mul hNL hη_lt.le (by linarith) (Nat.cast_nonneg _)
    have hstep2 : 99 / 100 * (L / 8) ≤ L / 8 - 1 := by linarith
    have hX : 0 ≤ cK K * ∏ j ∈ Finset.range K, u j := mul_nonneg hcpos.le hpu
    nlinarith

end PaperIII

end
