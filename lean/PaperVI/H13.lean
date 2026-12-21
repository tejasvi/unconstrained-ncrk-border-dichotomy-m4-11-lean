/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4Final

/-!
# The global bound `H*_13` (Paper VI, the paragraph after Theorem 1.2)

* `H13s`: `H*_13(0) = 0`; base values `H*_13(4) = 6`, `H*_13(5) = 7`, `H*_13(8) = 13`, `H*_13(9) = 14`,
  `H*_13(10) = 16`, `H*_13(11) = 17`, `H*_13(12) = 21`; and `H*_13(r) = r + H*_13(⌊r/2⌋)` otherwise.
  Its defining equations differ from those of `PaperIV.H12s` only at `r = 11` (base value `17` instead of
  `11 + H*_12(5) = 18`); the values differ exactly on `⋃_k [11·2^k, 12·2^k)` (`H12s_sub_H13s`).
* `IndP_iff_floor`: `I(r; a, b) = 1` iff `⌊r / 2^k⌋ ∈ [a, b)` for some `k ≥ 0` (Paper VI's form). This is
  equivalent to the form `a 2^k ≤ r < b 2^k` used in `PaperIV.IndP`.
* `H13s_closed`: for `r ≥ 1`, `H*_13(r) = 2r − s₂(r) − I(r; 4, 6) − I(r; 8, 13)`, stated in `ℤ`.
* `H12s_sub_H13s`: `H*_12(r) − H*_13(r) = I(r; 11, 12)`, which is `1` exactly on `⋃_k [11·2^k, 12·2^k)`.
* `H13s_strictMono`, `H13s_values_1_25`.
* `ncrk_le_H13s`: over an infinite field, `ncrk L ≤ H*_13(crk L)`.
  - Proved base cases: `crk = 4` (Tensor-Rank Paper II) and `crk = 9` (`PaperIV.ncrk_le_14`).
  - Named hypothesis `H13Base K`: `M(5) ≤ 7`, `M(8) ≤ 13`, `M(10) ≤ 16`, `M(11) ≤ 17`, `M(12) ≤ 21`.
  - `ncrk_le_H13s'` (module `PaperVI.M11Upper`) removes `M(11) ≤ 17` from the hypotheses (it follows from `M(5) ≤ 7`).
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

/-- `H*_13`, by its recursion (the closed form is `H13s_closed`). -/
def H13s (r : ℕ) : ℕ :=
  if _h : r = 0 then 0 else if r = 4 then 6 else if r = 5 then 7 else if r = 8 then 13 else
  if r = 9 then 14 else if r = 10 then 16 else if r = 11 then 17 else if r = 12 then 21 else
  r + H13s (r / 2)
decreasing_by omega

/-- The base cases of `H*_13`. -/
def H13sBase : Finset ℕ := {4, 5, 8, 9, 10, 11, 12}

lemma H13s_rec {r : ℕ} (h0 : r ≠ 0) (hB : r ∉ H13sBase) : H13s r = r + H13s (r / 2) := by
  simp only [H13sBase, Finset.mem_insert, Finset.mem_singleton, not_or] at hB
  obtain ⟨h4, h5, h8, h9, h10, h11, h12⟩ := hB
  rw [H13s]
  simp [h0, h4, h5, h8, h9, h10, h11, h12]

lemma H13s_base : H13s 0 = 0 ∧ H13s 4 = 6 ∧ H13s 5 = 7 ∧ H13s 8 = 13 ∧ H13s 9 = 14 ∧ H13s 10 = 16 ∧
    H13s 11 = 17 ∧ H13s 12 = 21 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [H13s]

/-- `H*_13(1..25) = (1, 3, 4, 6, 7, 10, 11, 13, 14, 16, 17, 21, 23, 25, 26, 29, 30, 32, 33, 36, 37, 39, 40,
45, 46)`. -/
theorem H13s_values_1_25 : H13s 1 = 1 ∧ H13s 2 = 3 ∧ H13s 3 = 4 ∧ H13s 4 = 6 ∧ H13s 5 = 7 ∧
    H13s 6 = 10 ∧ H13s 7 = 11 ∧ H13s 8 = 13 ∧ H13s 9 = 14 ∧ H13s 10 = 16 ∧ H13s 11 = 17 ∧
    H13s 12 = 21 ∧ H13s 13 = 23 ∧ H13s 14 = 25 ∧ H13s 15 = 26 ∧ H13s 16 = 29 ∧ H13s 17 = 30 ∧
    H13s 18 = 32 ∧ H13s 19 = 33 ∧ H13s 20 = 36 ∧ H13s 21 = 37 ∧ H13s 22 = 39 ∧ H13s 23 = 40 ∧
    H13s 24 = 45 ∧ H13s 25 = 46 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;> simp [H13s]

lemma H13s_lt_succ (r : ℕ) : H13s r < H13s (r + 1) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 25 with hr | hr
  · interval_cases r <;> simp [H13s]
  · have e1 := H13s_rec (r := r + 1) (by omega) (by simp [H13sBase]; omega)
    have e2 := H13s_rec (r := r) (by omega) (by simp [H13sBase]; omega)
    rw [e1, e2]
    rcases (by omega : (r + 1) / 2 = r / 2 ∨ (r + 1) / 2 = r / 2 + 1) with h | h
    · rw [h]
      omega
    · have := ih (r / 2) (by omega)
      rw [h]
      omega

/-- `H*_13` is strictly increasing. -/
theorem H13s_strictMono : StrictMono H13s := strictMono_nat_of_lt_succ H13s_lt_succ

/-- Paper VI's form of `I(r; a, b)`: `⌊r / 2^k⌋ ∈ [a, b)` for some `k ≥ 0`. -/
lemma IndP_iff_floor {a b r : ℕ} : IndP a b r ↔ ∃ k : ℕ, a ≤ r / 2 ^ k ∧ r / 2 ^ k < b := by
  constructor
  · rintro ⟨k, h1, h2⟩
    exact ⟨k, (Nat.le_div_iff_mul_le (by positivity)).mpr h1, (Nat.div_lt_iff_lt_mul (by positivity)).mpr h2⟩
  · rintro ⟨k, h1, h2⟩
    exact ⟨k, (Nat.le_div_iff_mul_le (by positivity)).mp h1, (Nat.div_lt_iff_lt_mul (by positivity)).mp h2⟩

/-- The closed form `2r − s₂(r) − I(r; 4, 6) − I(r; 8, 13)` (`r ≥ 1`), `0` at `r = 0`, in `ℤ`. -/
noncomputable def H13cl (r : ℕ) : ℤ :=
  if r = 0 then 0 else 2 * (r : ℤ) - popc r - ind 4 6 r - ind 8 13 r

lemma H13cl_rec {r : ℕ} (hr : 13 ≤ r) : H13cl r = r + H13cl (r / 2) := by
  have h1 := ind_div2 (a := 4) (b := 6) (r := r) (by omega)
  have h2 := ind_div2 (a := 8) (b := 13) (r := r) (by omega)
  have hp := popc_of_pos (r := r) (by omega)
  have hr0 : r ≠ 0 := by omega
  have hr0' : r / 2 ≠ 0 := by omega
  unfold H13cl
  simp only [hr0, hr0', ↓reduceIte]
  rw [h1, h2, hp]
  push_cast
  omega

theorem H13s_eq_H13cl (r : ℕ) : (H13s r : ℤ) = H13cl r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 13 with hr | hr
  · interval_cases r <;> simp [H13s, H13cl, ind, IndP_small, popc]
  · have e := H13s_rec (r := r) (by omega) (by simp [H13sBase]; omega)
    rw [e, H13cl_rec hr, ← ih (r / 2) (by omega)]
    push_cast
    ring

/-- **Closed form of `H*_13`** (Paper VI, the paragraph after Theorem 1.2): for `r ≥ 1`,
`H*_13(r) = 2r − s₂(r) − I(r; 4, 6) − I(r; 8, 13)`. -/
theorem H13s_closed {r : ℕ} (hr : 1 ≤ r) :
    (H13s r : ℤ) = 2 * r - popc r - ind 4 6 r - ind 8 13 r := by
  rw [H13s_eq_H13cl]
  unfold H13cl
  simp only [show r ≠ 0 by omega, ↓reduceIte]

/-- `H*_12(r) − H*_13(r) = I(r; 11, 12)`: a derived identity comparing the two closed forms (not a statement of the paper). -/
theorem H12s_sub_H13s (r : ℕ) : (H12s r : ℤ) - H13s r = ind 11 12 r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 13 with hr | hr
  · interval_cases r <;> simp [H12s, H13s, ind, IndP_small]
  · have e12 := H12s_rec (r := r) (by omega) (by simp [H12sBase]; omega)
    have e13 := H13s_rec (r := r) (by omega) (by simp [H13sBase]; omega)
    rw [e12, e13, ind_div2 (by omega : 12 ≤ r), ← ih (r / 2) (by omega)]
    push_cast
    ring

/-- `I(r; 11, 12) = 1` exactly on `⋃_k [11·2^k, 12·2^k)`. -/
lemma ind_eleven_eq_one_iff (r : ℕ) : ind 11 12 r = 1 ↔ ∃ k : ℕ, 11 * 2 ^ k ≤ r ∧ r < 12 * 2 ^ k := by
  classical
  unfold ind
  by_cases h : IndP 11 12 r
  · simp only [h, ↓reduceIte, true_iff]
    exact h
  · simp only [h, ↓reduceIte, zero_ne_one, false_iff]
    exact h

section Induction

variable {K : Type*} [Field K]

/-- The base cases of `M(r) ≤ H*_13(r)` other than `r = 4, 9` (named hypothesis): `M(5) ≤ 7`,
`M(8) ≤ 13`, `M(12) ≤ 21` (Paper III), `M(10) ≤ 16` (Paper IV) and `M(11) ≤ 17` (Theorem 1.1(2)). -/
def H13Base (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)),
    (crk L = 5 → ncrk L ≤ 7) ∧ (crk L = 8 → ncrk L ≤ 13) ∧ (crk L = 10 → ncrk L ≤ 16) ∧
      (crk L = 11 → ncrk L ≤ 17) ∧ (crk L = 12 → ncrk L ≤ 21)

/-- `M(r) ≤ H*_13(r)` over every infinite field, from the base cases `H13Base K`;
the base cases `r = 4` and `r = 9` are proved. Superseded by `ncrk_le_H13s'` (module `PaperVI.M11Upper`), whose
hypotheses omit `M(11) ≤ 17`. -/
theorem ncrk_le_H13s [Infinite K] (hB : H13Base K) {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) : ncrk L ≤ H13s (crk L) := by
  obtain ⟨-, h4, h5, h8, h9, h10, h11, h12⟩ := H13s_base
  refine ncrk_le_of_rec H13s H13sBase H13s_strictMono.monotone
    (fun k hk hkB => (H13s_rec hk.ne' hkB).ge) (fun m n _ _ L hL => ?_) L
  simp only [H13sBase, Finset.mem_insert, Finset.mem_singleton] at hL
  obtain ⟨b5, b8, b10, b11, b12⟩ := hB m n L
  rcases hL with h | h | h | h | h | h | h
  · rw [h, h4]; exact ncrk_le_six_of_crk_eq_four L h
  · rw [h, h5]; exact b5 h
  · rw [h, h8]; exact b8 h
  · rw [h, h9]; exact ncrk_le_14 L h
  · rw [h, h10]; exact b10 h
  · rw [h, h11]; exact b11 h
  · rw [h, h12]; exact b12 h

end Induction

end PaperVI
