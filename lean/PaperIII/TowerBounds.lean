module

public import PaperIII.MFour
public import PaperIII.SuperLogSpaces
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Theorem 1.2 (3) beyond its main display: the tower, `log₂*` and `Δ(r)/log r → ∞`

* `tower` — the power tower `T_0 = 1`, `T_{k+1} = 2^{T_k}`; `logstar r` — `log₂*(r) = min {m : log₂^{(m)} r ≤ 1}`.
* `Rseq_add_le_tower` — `32 R_K + 6 ≤ T_{K+4}` (so `R_K < T_{K+4}`); `ilog_tower` — `log₂^{(j)}(T_k) = T_{k−j}`;
  `ilog_strictMono` — strict monotonicity of `log₂^{(j)}` where the intermediate values are `≥ 1`.
* For an abstract `Δ` with the inputs of `defect_superlog`:
  - `defect_superlog_tower` — the bound of Theorem 1.2 (3) for every `r ≥ T_{K+4}`;
  - `defect_div_log_tendsto` — `Δ(r)/log r → ∞`;
  - `defect_logstar` — for `r > T_5`, with `m = log₂* r ≥ 6`:
    `Δ(r) ≥ (1/3)·48^{−(m−6)} ∏_{j=1}^{m−5} log₂^{(j)} r`, and every factor `log₂^{(j)}(r)/48` exceeds `1365`.
* For matrix spaces over an infinite field, from the classification of spaces of commutative rank at most 2
  only: `ncrk_superlog_tower`, `defectK_div_log_tendsto`, `ncrk_logstar`.
-/

@[expose] public section

namespace PaperIII

open Real Filter

/-! ### The tower and iterated logarithms -/

/-- The power tower: `T_0 = 1`, `T_{k+1} = 2^{T_k}`. -/
def tower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ tower k

theorem tower_succ (k : ℕ) : tower (k + 1) = 2 ^ tower k := rfl

theorem tower_four : tower 4 = 65536 := rfl

theorem lt_tower : ∀ k, k < tower k
  | 0 => by decide
  | k + 1 => by
    have h := lt_tower k
    have h2 := (tower k).lt_two_pow_self
    rw [tower_succ]
    omega

theorem one_le_tower (k : ℕ) : 1 ≤ tower k := by have := lt_tower k; omega

theorem tower_le_succ (k : ℕ) : tower k ≤ tower (k + 1) := by
  rw [tower_succ]; exact (tower k).lt_two_pow_self.le

theorem tower_mono : Monotone tower := monotone_nat_of_le_succ tower_le_succ

/-- **`32 R_K + 6 ≤ T_{K+4}`** for `K ≥ 1` (so `R_K < T_{K+4}`). -/
theorem Rseq_add_le_tower : ∀ K, 1 ≤ K → 32 * Rseq K + 6 ≤ tower (K + 4) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    rw [show 1 + 4 = 4 + 1 from rfl, tower_succ]
    show 32 * 2 ^ 64 + 6 ≤ 2 ^ tower 4
    calc 32 * 2 ^ 64 + 6 ≤ 2 ^ 70 := by norm_num
      _ ≤ 2 ^ tower 4 := Nat.pow_le_pow_right (by norm_num) (by rw [tower_four]; norm_num)
  | succ K hK ih =>
    rw [Rseq_succ hK, show K + 1 + 4 = (K + 4) + 1 by omega, tower_succ]
    have h1 : 2 ^ (32 * Rseq K + 6) ≤ 2 ^ tower (K + 4) := Nat.pow_le_pow_right (by norm_num) ih
    have h2 : 2 ^ (32 * Rseq K + 6) = 2 ^ (32 * Rseq K) * 64 := by rw [pow_add]; norm_num
    have h3 : 0 < 2 ^ (32 * Rseq K) := by positivity
    omega

/-- `log₂^{(j)}(T_k) = T_{k−j}` for `j ≤ k`. -/
theorem ilog_tower : ∀ j k, j ≤ k → ilog j (tower k : ℝ) = (tower (k - j) : ℝ)
  | 0, k, _ => by simp [ilog_zero]
  | j + 1, k, h => by
    rw [ilog_succ, ilog_tower j k (by omega)]
    obtain ⟨i, hi⟩ : ∃ i, k - j = i + 1 := ⟨k - j - 1, by omega⟩
    rw [hi, show k - (j + 1) = i by omega, tower_succ]
    push_cast
    exact logb_two_pow _

/-- The intermediate values of `log₂^{(j)}` at `T_k` are `≥ 1`. -/
theorem one_le_ilog_tower {j k : ℕ} (h : j ≤ k) : ∀ i < j, (1 : ℝ) ≤ ilog i (tower k : ℝ) := fun i hi => by
  rw [ilog_tower i k (by omega)]
  exact_mod_cast one_le_tower _

/-- `log₂^{(j)}` is strictly monotone where the intermediate values are `≥ 1`. -/
theorem ilog_strictMono {x y : ℝ} (hxy : y < x) :
    ∀ j : ℕ, (∀ i < j, 1 ≤ ilog i y) → ilog j y < ilog j x
  | 0, _ => hxy
  | j + 1, hy => by
    have h1 := ilog_strictMono hxy j fun i hi => hy i (by omega)
    have hj : 1 ≤ ilog j y := hy j (by omega)
    exact logb_lt_logb (by norm_num) (by linarith) h1

/-- Some iterate of `log₂` at `r` is at most `1`. -/
theorem exists_ilog_le_one (r : ℕ) : ∃ m, ilog m (r : ℝ) ≤ 1 := by
  by_cases h : ∀ i < r, 1 ≤ ilog i (r : ℝ)
  · refine ⟨r, ?_⟩
    have hle : (r : ℝ) ≤ (tower r : ℝ) := by exact_mod_cast (lt_tower r).le
    have := (ilog_mono hle r h).1
    rwa [ilog_tower r r le_rfl, Nat.sub_self, show tower 0 = 1 from rfl, Nat.cast_one] at this
  · simp only [not_forall, not_le] at h
    obtain ⟨i, -, hi⟩ := h
    exact ⟨i, hi.le⟩

/-- `log₂*(r) = min {m : log₂^{(m)} r ≤ 1}`. -/
noncomputable def logstar (r : ℕ) : ℕ := sInf {m | ilog m (r : ℝ) ≤ 1}

theorem ilog_logstar_le (r : ℕ) : ilog (logstar r) (r : ℝ) ≤ 1 := Nat.sInf_mem (exists_ilog_le_one r)

theorem one_lt_ilog_of_lt_logstar {r i : ℕ} (h : i < logstar r) : 1 < ilog i (r : ℝ) := by
  have := Nat.notMem_of_lt_sInf h
  simpa [not_le] using this

/-! ### Abstract `Δ` -/

section Abstract

variable (Δ : ℕ → ℕ) (hle : ∀ t, 1 ≤ t → Δ t ≤ t)
  (hlog : ∀ t, 8 ≤ t → Nat.log 2 t / 3 + 2 ≤ Δ t) (hboot : Bootstrap Δ)
include hle hlog hboot

/-- **Theorem 1.2 (3), "in particular every `r ≥ T_{K+4}`"**. -/
theorem defect_superlog_tower (K : ℕ) (hK : 1 ≤ K) (r : ℕ) (hr : tower (K + 4) ≤ r) :
    cK K * ∏ j ∈ Finset.range K, ilog (j + 1) (r : ℝ) ≤ Δ r :=
  defect_superlog Δ hle hlog hboot K hK r (by have := Rseq_add_le_tower K hK; omega)

/-- **Theorem 1.2 (3): `Δ(r)/log r → ∞`.** -/
theorem defect_div_log_tendsto :
    Tendsto (fun r : ℕ => (Δ r : ℝ) / Real.log r) atTop atTop := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg : Tendsto (fun r : ℕ => cK 2 / Real.log 2 * ilog 2 (r : ℝ)) atTop atTop := by
    refine Tendsto.const_mul_atTop (div_pos (cK_pos 2) hl2) ?_
    have h1 : Tendsto (fun x : ℝ => logb 2 (logb 2 x)) atTop atTop :=
      (tendsto_logb_atTop (by norm_num)).comp (tendsto_logb_atTop (by norm_num))
    exact (h1.comp tendsto_natCast_atTop_atTop).congr fun r => rfl
  refine tendsto_atTop_mono' atTop ?_ hg
  filter_upwards [eventually_ge_atTop (Rseq 2)] with r hr
  have hb := defect_superlog Δ hle hlog hboot 2 (by norm_num) r hr
  have hr2 : (2 : ℝ) ≤ r := by
    have h64 := two_pow_le_Rseq 2
    have : 2 ≤ r := le_trans (le_trans (by norm_num) h64) hr
    exact_mod_cast this
  have hlogr : 0 < Real.log r := Real.log_pos (by linarith)
  rw [le_div_iff₀ hlogr]
  have hp : ∏ j ∈ Finset.range 2, ilog (j + 1) (r : ℝ) = ilog 1 (r : ℝ) * ilog 2 (r : ℝ) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
  have e1 : ilog 1 (r : ℝ) = Real.log r / Real.log 2 := rfl
  rw [hp, e1] at hb
  calc cK 2 / Real.log 2 * ilog 2 (r : ℝ) * Real.log r
      = cK 2 * (Real.log r / Real.log 2 * ilog 2 (r : ℝ)) := by ring
    _ ≤ Δ r := hb

/-- **Theorem 1.2 (3), the bound through `log₂*`:** for `r > T_5`, `m = log₂* r ≥ 6`,
`Δ(r) ≥ (1/3)·48^{−(m−6)} ∏_{j=1}^{m−5} log₂^{(j)} r`, and every factor `log₂^{(j)}(r)/48`
(`1 ≤ j ≤ m − 5`) exceeds `1365`. -/
theorem defect_logstar (r : ℕ) (hr : tower 5 < r) :
    6 ≤ logstar r ∧
    (1 / 3 / 48 ^ (logstar r - 6) : ℝ) * ∏ j ∈ Finset.range (logstar r - 5), ilog (j + 1) (r : ℝ) ≤ Δ r ∧
    ∀ j, 1 ≤ j → j ≤ logstar r - 5 → (1365 : ℝ) < ilog j (r : ℝ) / 48 := by
  have hpos : ∀ i < logstar r, 1 < ilog i (r : ℝ) := fun i hi => one_lt_ilog_of_lt_logstar hi
  have h1 := ilog_logstar_le r
  generalize logstar r = m at hpos h1 ⊢
  have hr5 : (tower 5 : ℝ) < r := by exact_mod_cast hr
  -- `m ≥ 6`: for `m ≤ 5`, `log₂^{(m)} r > log₂^{(m)} T_5 = T_{5−m} ≥ 1`
  have hm6 : 6 ≤ m := by
    by_contra h
    have hs := ilog_strictMono hr5 m (one_le_ilog_tower (by omega))
    rw [ilog_tower m 5 (by omega)] at hs
    have h2 : (1 : ℝ) ≤ tower (5 - m) := by exact_mod_cast one_le_tower _
    linarith
  -- `r > T_{m−1}`: otherwise `log₂^{(m−1)} r ≤ log₂^{(m−1)} T_{m−1} = 1`
  have hgt : tower (m - 1) < r := by
    by_contra hle'
    have hle'' : (r : ℝ) ≤ (tower (m - 1) : ℝ) := by exact_mod_cast not_lt.mp hle'
    have := (ilog_mono hle'' (m - 1) fun i hi => (hpos i (by omega)).le).1
    rw [ilog_tower (m - 1) (m - 1) le_rfl, Nat.sub_self, show tower 0 = 1 from rfl, Nat.cast_one] at this
    have h3 := hpos (m - 1) (by omega)
    linarith
  -- apply the bound at `K = m − 5`
  have hK : tower (m - 5 + 4) < r := by rw [show m - 5 + 4 = m - 1 by omega]; exact hgt
  refine ⟨hm6, ?_, ?_⟩
  · have h := defect_superlog_tower Δ hle hlog hboot (m - 5) (by omega) r hK.le
    have hc : cK (m - 5) = 1 / 3 / 48 ^ (m - 6) := by
      simp only [cK]; rw [show m - 5 - 1 = m - 6 by omega]
    rwa [hc] at h
  · intro j hj1 hjK
    have hlt : (tower (m - 5 + 4) : ℝ) < r := by exact_mod_cast hK
    have hs := ilog_strictMono hlt j (one_le_ilog_tower (by omega))
    rw [ilog_tower j (m - 5 + 4) (by omega)] at hs
    have h4 : (65536 : ℝ) ≤ tower (m - 5 + 4 - j) := by
      have : tower 4 ≤ tower (m - 5 + 4 - j) := tower_mono (by omega)
      rw [tower_four] at this
      exact_mod_cast this
    linarith

end Abstract

/-! ### Matrix spaces over an infinite field, from the classification -/

section Spaces

variable {K : Type*} [Field K] [Infinite K]

theorem defectK_log_classif (hcl : Alt3Classification K) (t : ℕ) (ht : 8 ≤ t) :
    Nat.log 2 t / 3 + 2 ≤ defectK K t :=
  defectK_log (ncrkBound_four hcl) (ncrkBound_five hcl) (ncrkBound_eight hcl (ncrkBound_four hcl))
    (ncrkBound_twelve hcl (ncrkBound_four hcl)) t ht

/-- **Theorem 1.2 (3), "in particular every `r ≥ T_{κ+4}`"**, for matrix spaces over an infinite field, from
the classification only. -/
theorem ncrk_superlog_tower (hcl : Alt3Classification K) (κ : ℕ) (hκ : 1 ≤ κ) {p q : Type} [Fintype p]
    [Fintype q] [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K))
    (hX : tower (κ + 4) ≤ crk X) :
    cK κ * ∏ j ∈ Finset.range κ, ilog (j + 1) (crk X : ℝ) ≤ ((2 * crk X - ncrk X : ℕ) : ℝ) :=
  ncrk_superlog (ncrkBound_four hcl) (ncrkBound_five hcl) (ncrkBound_eight hcl (ncrkBound_four hcl))
    (ncrkBound_twelve hcl (ncrkBound_four hcl)) κ hκ X (by have := Rseq_add_le_tower κ hκ; omega)

/-- **Theorem 1.2 (3): `Δ(r)/log r → ∞`** for the least defect `Δ(r) = defectK K r` of matrix spaces over an
infinite field, from the classification only. -/
theorem defectK_div_log_tendsto (hcl : Alt3Classification K) :
    Tendsto (fun r : ℕ => (defectK K r : ℝ) / Real.log r) atTop atTop :=
  defect_div_log_tendsto (defectK K) (fun t _ => defectK_le_self t) (defectK_log_classif hcl)
    bootstrap_defectK

/-- **Theorem 1.2 (3), the bound through `log₂*`**, for matrix spaces over an infinite field, from the
classification only: if `crk X > T_5` and `m = log₂*(crk X)`, then `m ≥ 6`,
`2 crk X − ncrk X ≥ (1/3)·48^{−(m−6)} ∏_{j=1}^{m−5} log₂^{(j)}(crk X)`, and every factor
`log₂^{(j)}(crk X)/48` (`1 ≤ j ≤ m − 5`) exceeds `1365`. -/
theorem ncrk_logstar (hcl : Alt3Classification K) {p q : Type} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (X : Submodule K (Matrix p q K)) (hX : tower 5 < crk X) :
    6 ≤ logstar (crk X) ∧
    (1 / 3 / 48 ^ (logstar (crk X) - 6) : ℝ) *
        ∏ j ∈ Finset.range (logstar (crk X) - 5), ilog (j + 1) (crk X : ℝ) ≤
      ((2 * crk X - ncrk X : ℕ) : ℝ) ∧
    ∀ j, 1 ≤ j → j ≤ logstar (crk X) - 5 → (1365 : ℝ) < ilog j (crk X : ℝ) / 48 := by
  obtain ⟨h1, h2, h3⟩ := defect_logstar (defectK K) (fun t _ => defectK_le_self t)
    (defectK_log_classif hcl) bootstrap_defectK (crk X) hX
  refine ⟨h1, le_trans h2 ?_, h3⟩
  exact_mod_cast defectK_le X rfl

end Spaces

end PaperIII

end
