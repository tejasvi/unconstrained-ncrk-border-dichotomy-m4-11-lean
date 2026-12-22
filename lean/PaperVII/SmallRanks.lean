/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.LogArith
import PaperVII.PaperIIIBase

/-!
# Small ranks: `M(t) ≤ smallBound(t)` for `t ≤ 31`, with no named hypothesis

`smallBound t` is the table `0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 17, 18, 20, 21, 24, 26, 28, 29, 32, 33, 36, 38, 40, 41, 44,
45, 47, 48, 52, 53, 56, 57` for `t = 0, …, 31`. It agrees with Paper VI's `H*_17` except at `t = 10, 11, 21, 22, 23`,
where it is larger by one. The value `17` at `10` avoids the bound `M(10) ≤ 16`, and `21` follows by doubling from it;
the value `18` at `11` (although `M(11) ≤ 17` is proved) keeps the bound of Theorem 1.2 strictly increasing below
rank `16` (`Usmall`), and `22`, `23` follow by doubling from it.

`ncrk_le_smallBound` proves `ncrk L ≤ smallBound (crk L)` whenever `crk L ≤ 31`, over every infinite field, by strong induction on
`t = crk L`:
* `t = 0, 4, 5, 8, 9, 11, 12, 13`: proved bounds. These are `M(4) ≤ 6`; `M(5) ≤ 7` and `M(8) ≤ 13` (`base5`,
  `base8`, from the Paper III record); `M(9) ≤ 14` (`ncrk_le_14`, from the Paper IV record); and `M(11) ≤ 17`,
  `M(12) ≤ 20`, `M(13) ≤ 21` (from the Paper VI record, given `M(5) ≤ 7`).
* `t = 14, 16, 17, 20`: the master step (`master_step`, which carries Proposition 2.2) with the table below `t`,
  closed by linear arithmetic (`special_14`, `special_16`, `special_17`, `special_20`). The arithmetic uses only
  coarse bounds on smaller ranks (`smallBound_coarse`: `2c − n ≥ 1` and `n ≤ 4` for `1 ≤ c ≤ 3`, `2c − n ≥ 2` for
  `c ≥ 4`) and `crk ≤ ncrk`. This gives `M(14) ≤ 24`, `M(16) ≤ 28`, `M(17) ≤ 29` (Paper VI, Theorem 1.2(2)) and
  `M(20) ≤ 36` (Paper VI's `H*_17(20)`), by a different route.
* every other `t`: doubling, `ncrk L ≤ t + smallBound ⌊t/2⌋` (`ncrk_le_dbl`, from the master step).

`smallBound_le_Ulog` compares the table with the bound `Ulog` of Theorem 1.2(1).
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

/-- The table of bounds on `M(t)` for `t ≤ 31` (the value `2t` beyond is not used). -/
def smallBound (t : ℕ) : ℕ :=
  [0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 17, 18, 20, 21, 24, 26, 28, 29, 32, 33, 36, 38, 40, 41, 44, 45, 47, 48, 52,
    53, 56, 57].getD t (2 * t)

lemma smallBound_values : smallBound 0 = 0 ∧ smallBound 1 = 1 ∧ smallBound 2 = 3 ∧ smallBound 3 = 4 ∧ smallBound 4 = 6 ∧ smallBound 5 = 7 ∧ smallBound 6 = 10 ∧ smallBound 7 = 11 ∧
    smallBound 8 = 13 ∧ smallBound 9 = 14 ∧ smallBound 10 = 17 ∧ smallBound 11 = 18 ∧ smallBound 12 = 20 ∧ smallBound 13 = 21 ∧ smallBound 14 = 24 ∧ smallBound 15 = 26 ∧
    smallBound 16 = 28 ∧ smallBound 17 = 29 ∧ smallBound 18 = 32 ∧ smallBound 19 = 33 ∧ smallBound 20 = 36 ∧ smallBound 21 = 38 ∧ smallBound 22 = 40 ∧ smallBound 23 = 41 ∧
    smallBound 24 = 44 ∧ smallBound 25 = 45 ∧ smallBound 26 = 47 ∧ smallBound 27 = 48 ∧ smallBound 28 = 52 ∧ smallBound 29 = 53 ∧ smallBound 30 = 56 ∧ smallBound 31 = 57 := by
  decide

lemma smallBound_le_succ : ∀ t < 31, smallBound t ≤ smallBound (t + 1) := by decide

lemma smallBound_mono {s t : ℕ} (hst : s ≤ t) (ht : t ≤ 31) : smallBound s ≤ smallBound t := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := by omega
    exact le_rfl
  | succ t ih =>
    rcases Nat.lt_or_ge s (t + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (smallBound_le_succ t (by omega))
    · obtain rfl : s = t + 1 := by omega
      exact le_rfl

/-- The coarse form of the table used in the linear arithmetic: the defect `2c − n` is `≥ 1` for `c ≥ 1` (and
`n ≤ 4` for `c ≤ 3`) and `≥ 2` for `c ≥ 4`. -/
lemma smallBound_coarse {c n : ℕ} (hc : c ≤ 31) (h : n ≤ smallBound c) :
    (c = 0 ∧ n = 0) ∨ (1 ≤ c ∧ c ≤ 3 ∧ n + 1 ≤ 2 * c ∧ n ≤ 4) ∨ (4 ≤ c ∧ n + 2 ≤ 2 * c) := by
  have hv := smallBound_values
  interval_cases c <;> omega

/-- The weaker form `2c − n ≥ 1` for `c ≥ 1`. -/
lemma smallBound_one {c n : ℕ} (hc : c ≤ 31) (h : n ≤ smallBound c) : (c = 0 ∧ n = 0) ∨ (1 ≤ c ∧ n + 1 ≤ 2 * c) := by
  rcases smallBound_coarse hc h with h1 | h1 | h1 <;> omega

/-- The ranks handled directly or by the master step; every other rank `≤ 31` follows by doubling. -/
def isBase (t : ℕ) : Bool := decide (t ∈ [0, 4, 5, 8, 9, 11, 12, 13, 14, 16, 17, 20])

lemma smallBound_dbl : ∀ t < 32, isBase t = false → t + smallBound (t / 2) ≤ smallBound t := by decide

lemma isBase_cases : ∀ t < 32, isBase t = true → t = 0 ∨ t = 4 ∨ t = 5 ∨ t = 8 ∨ t = 9 ∨ t = 11 ∨ t = 12 ∨
    t = 13 ∨ t = 14 ∨ t = 16 ∨ t = 17 ∨ t = 20 := by decide

/-- `smallBound t ≤ Ulog t` for `t ≤ 31` (equality for `t ≤ 15`). -/
lemma smallBound_le_Ulog {t : ℕ} (ht : t ≤ 31) : smallBound t ≤ Ulog t := by
  have hv := smallBound_values
  rcases Nat.lt_or_ge t 16 with h | h
  · have hs := Ulog_small
    interval_cases t <;> omega
  · rw [Ulog_of_ge h]
    have hlog : Nat.log 2 t = 4 := by
      refine le_antisymm ?_ (four_le_log h)
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) t
      by_contra hc
      have h5 : 2 ^ 5 ≤ 2 ^ Nat.log 2 t := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h6 := Nat.pow_log_le_self 2 (x := t) (by omega)
      omega
    rw [hlog]
    interval_cases t <;> omega

variable {K : Type*} [Field K]

lemma realized_le {c s : ℕ} (h : Realized K c s) : c ≤ s := by
  obtain ⟨p, q, _, _, M, rfl, rfl⟩ := h
  exact crk_le_ncrk' M

/-- **Doubling** from the master step: if every space of commutative rank `c` with `2c ≤ crk L` has
`ncrk ≤ B`, then `ncrk L ≤ crk L + B`. -/
theorem ncrk_le_dbl [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) {B : ℕ}
    (hIH : ∀ c s, 2 * c ≤ crk L → Realized K c s → s ≤ B) : ncrk L ≤ crk L + B := by
  classical
  by_contra hcon
  have hN : crk L + (ncrk L - crk L) ≤ ncrk L := by omega
  obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, h1, h2, h3, h4, h5, h6, -⟩ :=
    master_step L hN (rmin := 0) (fun _ _ _ _ _ _ => Nat.zero_le _)
  have := hIH rQ nQ (by omega) h3
  omega

/-- The coarse inner facts of the master step (the conclusions of Proposition 2.2 in `StepConcl`, with the table
bounds replaced by their coarse forms). -/
def InnerFacts (r rmin rR p c12 k qs rQQ a b σ c12' c21' pc qc cR cB nB : ℕ) : Prop :=
  ((rQQ = 0 ∧ qs - k = 0) ∨ (1 ≤ rQQ ∧ rQQ ≤ 3 ∧ qs - k + 1 ≤ 2 * rQQ ∧ qs - k ≤ 4) ∨
      (4 ≤ rQQ ∧ qs - k + 2 ≤ 2 * rQQ)) ∧
    rQQ ≤ qs - k ∧ 1 ≤ rQQ ∧
    ((cR = 0 ∧ a + b = 0) ∨ (1 ≤ cR ∧ cR ≤ 3 ∧ a + b + 1 ≤ 2 * cR ∧ a + b ≤ 4) ∨
      (4 ≤ cR ∧ a + b + 2 ≤ 2 * cR)) ∧
    cR + rQQ ≤ k ∧ qs - k < a + b ∧ b ≤ k ∧ σ ≤ rQQ ∧
    ((c12' = 0 ∧ pc = 0) ∨ (1 ≤ c12' ∧ pc + 1 ≤ 2 * c12')) ∧
    ((c21' = 0 ∧ qc = 0) ∨ (1 ≤ c21' ∧ qc + 1 ≤ 2 * c21')) ∧
    c12' + c21' ≤ σ ∧ c12' + c21' ≤ b ∧ qs - k ≤ (k - b) + pc + qc ∧
    ((cB = 0 ∧ nB = 0) ∨ (1 ≤ cB ∧ cB ≤ 3 ∧ nB + 1 ≤ 2 * cB ∧ nB ≤ 4) ∨ (4 ≤ cB ∧ nB + 2 ≤ 2 * cB)) ∧
    cB + rQQ ≤ (k - b) + σ + c21' ∧ (0 < (k - b) + pc → qs < k + pc + nB) ∧
    rmin + 2 * (c12 + ((k - b) + σ)) + rR ≤ r + (p + (k + a))

lemma inner_14 {qs rQQ a b σ c12' c21' pc qc cR cB nB : ℕ} (hq : 11 ≤ qs ∧ qs ≤ 12)
    (h : InnerFacts 14 7 7 0 0 7 qs rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨f1, f1', g2, f3, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  omega

lemma inner_16 {qs rQQ a b σ c12' c21' pc qc cR cB nB : ℕ} (hq : 13 ≤ qs ∧ qs ≤ 14)
    (h : InnerFacts 16 8 8 0 0 8 qs rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨f1, f1', g2, f3, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  omega

lemma inner_17a {rR qs rQQ a b σ c12' c21' pc qc cR cB nB : ℕ} (hR : 8 ≤ rR ∧ rR ≤ 9) (hq : 13 ≤ qs ∧ qs ≤ 14)
    (h : InnerFacts 17 8 rR 0 0 8 qs rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨f1, f1', g2, f3, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  omega

lemma inner_17b {rQQ a b σ c12' c21' pc qc cR cB nB : ℕ}
    (h : InnerFacts 17 8 8 1 1 7 12 rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨f1, f1', g2, f3, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  omega

lemma inner_17c {rQQ a b σ c12' c21' pc qc cR cB nB : ℕ}
    (h : InnerFacts 17 8 8 3 2 6 10 rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨f1, f1', g2, f3, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  omega

lemma inner_20 {qs rQQ a b σ c12' c21' pc qc cR cB nB : ℕ} (hq : 17 ≤ qs ∧ qs ≤ 18)
    (h : InnerFacts 20 10 10 0 0 10 qs rQQ a b σ c12' c21' pc qc cR cB nB) : False := by
  obtain ⟨f1, f1', g2, f3, g4, g5, g6, g7, f8, f9, g10, g11, g12, f13, g14, g15, g16⟩ := h
  omega

/-- The inner facts from the conclusion of the master step, given the table below `r`. -/
lemma innerFacts_of {r rmin rR p c12 k qs rQQ a b σ c12' c21' pc qc cR cB nB : ℕ} (hk : k < r) (hr : r ≤ 31)
    (hIH : ∀ c s, c < r → Realized K c s → s ≤ smallBound c)
    (g1 : Realized K rQQ (qs - k)) (g2 : 1 ≤ rQQ) (g3 : Realized K cR (a + b)) (g4 : cR + rQQ ≤ k)
    (g5 : qs - k < a + b) (g6 : b ≤ k) (g7 : σ ≤ rQQ) (g8 : Realized K c12' pc) (g9 : Realized K c21' qc)
    (g10 : c12' + c21' ≤ σ) (g11 : c12' + c21' ≤ b) (g12 : qs - k ≤ (k - b) + pc + qc) (g13 : Realized K cB nB)
    (g14 : cB + rQQ ≤ (k - b) + σ + c21') (g15 : 0 < (k - b) + pc → qs < k + pc + nB)
    (g16 : rmin + 2 * (c12 + ((k - b) + σ)) + rR ≤ r + (p + (k + a))) :
    InnerFacts r rmin rR p c12 k qs rQQ a b σ c12' c21' pc qc cR cB nB :=
  ⟨smallBound_coarse (by omega) (hIH _ _ (by omega) g1), realized_le g1, g2, smallBound_coarse (by omega) (hIH _ _ (by omega) g3),
    g4, g5, g6, g7, smallBound_one (by omega) (hIH _ _ (by omega) g8), smallBound_one (by omega) (hIH _ _ (by omega) g9), g10, g11,
    g12, smallBound_coarse (by omega) (hIH _ _ (by omega) g13), g14, g15, g16⟩

/-- `rmin ≤ crk M` whenever `N ≤ ncrk M`, from the coarse table below `rmin`. -/
lemma rmin_of_table {r N rmin : ℕ} (hr : rmin ≤ r) (h31 : r ≤ 31) (hN : 2 * rmin ≤ N + 3) (hN5 : 5 ≤ N)
    (hIH : ∀ c s, c < r → Realized K c s → s ≤ smallBound c) {p q : Type} [Fintype p] [Fintype q]
    (M : Submodule K (Matrix p q K)) (hM : N ≤ ncrk M) : rmin ≤ crk M := by
  by_contra hlt
  have e2 := smallBound_coarse (by omega) (hIH _ _ (by omega) (realized M))
  omega

/-- **`M(14) ≤ 24`** from the table below `14`, by the master step. -/
theorem special_14 [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (hr : crk L = 14) (hIH : ∀ c s, c < 14 → Realized K c s → s ≤ smallBound c) : ncrk L ≤ 24 := by
  classical
  by_contra hcon
  have hN : crk L + 11 ≤ ncrk L := by omega
  obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ :=
    master_step L hN (rmin := 7) fun _ _ _ _ M hM =>
      rmin_of_table (by omega) (by omega) (by omega) (by omega) hIH M hM
  rw [hr] at s1 s11 s12
  have f3 := smallBound_coarse (by omega) (hIH _ _ (by omega) s3)
  have f9 := smallBound_coarse (by omega) (hIH _ _ (by omega) s9)
  have f10 := smallBound_coarse (by omega) (hIH _ _ (by omega) s10)
  have e1 : rQ = 7 := by omega
  have e2 : rR = 7 := by omega
  have e3 : c12 = 0 := by omega
  have e4 : p = 0 := by omega
  have e5 : k2 = 7 := by omega
  have e6 : 11 ≤ qs ∧ qs ≤ 12 := by omega
  subst e1 e2 e3 e4 e5
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
    g13, g14, g15, g16⟩ := s12 (by omega) (by omega)
  exact inner_14 e6 (innerFacts_of (by omega) (by omega) hIH g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16)

/-- **`M(16) ≤ 28`** from the table below `16`, by the master step. -/
theorem special_16 [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (hr : crk L = 16) (hIH : ∀ c s, c < 16 → Realized K c s → s ≤ smallBound c) : ncrk L ≤ 28 := by
  classical
  by_contra hcon
  have hN : crk L + 13 ≤ ncrk L := by omega
  obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ :=
    master_step L hN (rmin := 8) fun _ _ _ _ M hM =>
      rmin_of_table (by omega) (by omega) (by omega) (by omega) hIH M hM
  rw [hr] at s1 s11 s12
  have f3 := smallBound_coarse (by omega) (hIH _ _ (by omega) s3)
  have f9 := smallBound_coarse (by omega) (hIH _ _ (by omega) s9)
  have f10 := smallBound_coarse (by omega) (hIH _ _ (by omega) s10)
  have e1 : rQ = 8 := by omega
  have e2 : rR = 8 := by omega
  have e3 : c12 = 0 := by omega
  have e4 : p = 0 := by omega
  have e5 : k2 = 8 := by omega
  have e6 : 13 ≤ qs ∧ qs ≤ 14 := by omega
  subst e1 e2 e3 e4 e5
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
    g13, g14, g15, g16⟩ := s12 (by omega) (by omega)
  exact inner_16 e6 (innerFacts_of (by omega) (by omega) hIH g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16)

/-- **`M(17) ≤ 29`** from the table below `17`, by the master step. -/
theorem special_17 [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (hr : crk L = 17) (hIH : ∀ c s, c < 17 → Realized K c s → s ≤ smallBound c) : ncrk L ≤ 29 := by
  classical
  by_contra hcon
  have hN : crk L + 13 ≤ ncrk L := by omega
  obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ :=
    master_step L hN (rmin := 8) fun _ _ _ _ M hM =>
      rmin_of_table (by omega) (by omega) (by omega) (by omega) hIH M hM
  rw [hr] at s1 s11 s12
  have f3 := smallBound_coarse (by omega) (hIH _ _ (by omega) s3)
  have f9 := smallBound_coarse (by omega) (hIH _ _ (by omega) s9)
  have f10 := smallBound_coarse (by omega) (hIH _ _ (by omega) s10)
  have e1 : rQ = 8 := by omega
  have eR : 8 ≤ rR ∧ rR ≤ 9 := by omega
  subst e1
  have hc : c12 = 0 ∨ c12 = 1 ∨ c12 = 2 := by omega
  rcases hc with e3 | e3 | e3
  · have e4 : p = 0 := by omega
    have e5 : k2 = 8 := by omega
    have e6 : 13 ≤ qs ∧ qs ≤ 14 := by omega
    subst e3 e4 e5
    obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
      g13, g14, g15, g16⟩ := s12 (by omega) (by omega)
    exact inner_17a eR e6
      (innerFacts_of (by omega) (by omega) hIH g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16)
  · have e2 : rR = 8 := by omega
    have e4 : p = 1 := by omega
    have e5 : k2 = 7 := by omega
    have e6 : qs = 12 := by omega
    subst e2 e3 e4 e5 e6
    obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
      g13, g14, g15, g16⟩ := s12 (by omega) (by omega)
    exact inner_17b (innerFacts_of (by omega) (by omega) hIH g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16)
  · have e2 : rR = 8 := by omega
    have e4 : p = 3 := by omega
    have e5 : k2 = 6 := by omega
    have e6 : qs = 10 := by omega
    subst e2 e3 e4 e5 e6
    obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
      g13, g14, g15, g16⟩ := s12 (by omega) (by omega)
    exact inner_17c (innerFacts_of (by omega) (by omega) hIH g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16)

/-- **`M(20) ≤ 36`** from the table below `20`, by the master step. -/
theorem special_20 [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (hr : crk L = 20) (hIH : ∀ c s, c < 20 → Realized K c s → s ≤ smallBound c) : ncrk L ≤ 36 := by
  classical
  by_contra hcon
  have hN : crk L + 17 ≤ ncrk L := by omega
  obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ :=
    master_step L hN (rmin := 10) fun _ _ _ _ M hM =>
      rmin_of_table (by omega) (by omega) (by omega) (by omega) hIH M hM
  rw [hr] at s1 s11 s12
  have f3 := smallBound_coarse (by omega) (hIH _ _ (by omega) s3)
  have f9 := smallBound_coarse (by omega) (hIH _ _ (by omega) s9)
  have f10 := smallBound_coarse (by omega) (hIH _ _ (by omega) s10)
  have e1 : rQ = 10 := by omega
  have e2 : rR = 10 := by omega
  have e3 : c12 = 0 := by omega
  have e4 : p = 0 := by omega
  have e5 : k2 = 10 := by omega
  have e6 : 17 ≤ qs ∧ qs ≤ 18 := by omega
  subst e1 e2 e3 e4 e5
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
    g13, g14, g15, g16⟩ := s12 (by omega) (by omega)
  exact inner_20 e6 (innerFacts_of (by omega) (by omega) hIH g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16)

/-- **`M(t) ≤ smallBound(t)` for `t ≤ 31`** over every infinite field, with no named hypothesis. -/
theorem ncrk_le_smallBound_aux [Infinite K] : ∀ t, t ≤ 31 → ∀ (m n : Type) [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)), crk L = t → ncrk L ≤ smallBound t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht m n _ _ L hr
  classical
  have hv := smallBound_values
  have hIH : ∀ c s, c < t → Realized K c s → s ≤ smallBound c := by
    rintro c s hc ⟨p, q, _, _, M, hMc, hMs⟩
    rw [← hMs]; exact ih c hc (by omega) p q M hMc
  cases hb : isBase t
  · -- doubling
    have h0 : t ≠ 0 := by
      rintro rfl
      exact absurd hb (by decide)
    refine (ncrk_le_dbl L (B := smallBound (t / 2)) fun c s hc hs => ?_).trans ?_
    · rw [hr] at hc
      exact (hIH c s (by omega) hs).trans (smallBound_mono (by omega) (by omega))
    · rw [hr]; exact smallBound_dbl t (by omega) hb
  · rcases isBase_cases t (by omega) hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ncrk_eq_zero_of_crk_eq_zero hr]; exact Nat.zero_le _
    · have := ncrk_le_six_of_crk_eq_four L hr; omega
    · have := base5 m n L hr; omega
    · have := base8 m n L hr; omega
    · have := ncrk_le_14 L hr; omega
    · have := ncrk_le_17 base5 L hr; omega
    · have := ncrk_le_20_of_base5 base5 L hr; omega
    · have := ncrk_le_21_of_base5 base5 L hr; omega
    · have := special_14 L hr hIH; omega
    · have := special_16 L hr hIH; omega
    · have := special_17 L hr hIH; omega
    · have := special_20 L hr hIH; omega

/-- **`ncrk L ≤ smallBound (crk L)` whenever `crk L ≤ 31`**, over every infinite field, with no named hypothesis. -/
theorem ncrk_le_smallBound [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (h : crk L ≤ 31) : ncrk L ≤ smallBound (crk L) :=
  ncrk_le_smallBound_aux _ h m n L rfl

end PaperVII
