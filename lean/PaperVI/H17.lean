/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.M11Upper

/-!
# The global bound `H*_17` (Paper VI, Theorem 1.2(3))

* `H17s`: `H*_17(0) = 0`; base values `H*_17(4) = 6`, `(5) = 7`, `(8) = 13`, `(9) = 14`, `(10) = 16`, `(11) = 17`,
  `(12) = 20`, `(13) = 21`, `(14) = 24`, `(16) = 28`, `(17) = 29`; and `H*_17(r) = r + H*_17(⌊r/2⌋)` otherwise
  (in particular at `r = 15` and for all `r ≥ 18`).
* `H17s_closed`: for `r ≥ 1`,
  `H*_17(r) = 2r − s₂(r) − I(r; 4, 6) − I(r; 8, 12) − 2 I(r; 12, 14) − I(r; 14, 15) − I(r; 16, 18)`, in `ℤ`.
* `H17s_values_1_25`, `H17s_strictMono`.
* `ncrk_le_H17s`: over an infinite field, `ncrk L ≤ H*_17(crk L)` from the named base cases `H17Base K`
  (`M(5) ≤ 7`, `M(8) ≤ 13`, `M(10) ≤ 16`, `M(12) ≤ 20`, `M(13) ≤ 21`, `M(14) ≤ 24`, `M(16) ≤ 28`, `M(17) ≤ 29`);
  `r = 4` (Tensor-Rank Paper II), `r = 9` (Paper IV) and `r = 11` (`ncrk_le_17`, from `M(5) ≤ 7`) are proved.
  `Mmax_le_H17s` is the same for Paper III's `M(r)`.

Not formalized here: the upper bounds `M(14) ≤ 24`, `M(16) ≤ 28`, `M(17) ≤ 29` (Theorem 1.2(2)), the density
remark and the slice-rank corollary. (`M(12) ≤ 20`, `M(13) ≤ 21` are proved from `M(5) ≤ 7` in `PaperVI.Core9`;
`ncrk_le_H17s'` in `PaperVI.Exact1213` drops them from the hypotheses.)
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

/-- `H*_17`, by its recursion (the closed form is `H17s_closed`). -/
def H17s (r : ℕ) : ℕ :=
  if _h : r = 0 then 0 else if r = 4 then 6 else if r = 5 then 7 else if r = 8 then 13 else
  if r = 9 then 14 else if r = 10 then 16 else if r = 11 then 17 else if r = 12 then 20 else
  if r = 13 then 21 else if r = 14 then 24 else if r = 16 then 28 else if r = 17 then 29 else
  r + H17s (r / 2)
decreasing_by omega

/-- The base cases of `H*_17`. -/
def H17sBase : Finset ℕ := {4, 5, 8, 9, 10, 11, 12, 13, 14, 16, 17}

lemma H17s_rec {r : ℕ} (h0 : r ≠ 0) (hB : r ∉ H17sBase) : H17s r = r + H17s (r / 2) := by
  simp only [H17sBase, Finset.mem_insert, Finset.mem_singleton, not_or] at hB
  obtain ⟨h4, h5, h8, h9, h10, h11, h12, h13, h14, h16, h17⟩ := hB
  rw [H17s]
  simp [h0, h4, h5, h8, h9, h10, h11, h12, h13, h14, h16, h17]

lemma H17s_base : H17s 0 = 0 ∧ H17s 4 = 6 ∧ H17s 5 = 7 ∧ H17s 8 = 13 ∧ H17s 9 = 14 ∧ H17s 10 = 16 ∧
    H17s 11 = 17 ∧ H17s 12 = 20 ∧ H17s 13 = 21 ∧ H17s 14 = 24 ∧ H17s 16 = 28 ∧ H17s 17 = 29 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [H17s]

/-- `H*_17(1..25) = (1, 3, 4, 6, 7, 10, 11, 13, 14, 16, 17, 20, 21, 24, 26, 28, 29, 32, 33, 36, 37, 39, 40,
44, 45)`. -/
theorem H17s_values_1_25 : H17s 1 = 1 ∧ H17s 2 = 3 ∧ H17s 3 = 4 ∧ H17s 4 = 6 ∧ H17s 5 = 7 ∧
    H17s 6 = 10 ∧ H17s 7 = 11 ∧ H17s 8 = 13 ∧ H17s 9 = 14 ∧ H17s 10 = 16 ∧ H17s 11 = 17 ∧
    H17s 12 = 20 ∧ H17s 13 = 21 ∧ H17s 14 = 24 ∧ H17s 15 = 26 ∧ H17s 16 = 28 ∧ H17s 17 = 29 ∧
    H17s 18 = 32 ∧ H17s 19 = 33 ∧ H17s 20 = 36 ∧ H17s 21 = 37 ∧ H17s 22 = 39 ∧ H17s 23 = 40 ∧
    H17s 24 = 44 ∧ H17s 25 = 45 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;> simp [H17s]

lemma H17s_lt_succ (r : ℕ) : H17s r < H17s (r + 1) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 25 with hr | hr
  · interval_cases r <;> simp [H17s]
  · have e1 := H17s_rec (r := r + 1) (by omega) (by simp [H17sBase]; omega)
    have e2 := H17s_rec (r := r) (by omega) (by simp [H17sBase]; omega)
    rw [e1, e2]
    rcases (by omega : (r + 1) / 2 = r / 2 ∨ (r + 1) / 2 = r / 2 + 1) with h | h
    · rw [h]
      omega
    · have := ih (r / 2) (by omega)
      rw [h]
      omega

/-- `H*_17` is strictly increasing. -/
theorem H17s_strictMono : StrictMono H17s := strictMono_nat_of_lt_succ H17s_lt_succ

/-- `I(r; a, b)` for `r ≤ 17` and `a ≥ 4`: only `k ∈ {0, 1, 2}` can occur. -/
lemma IndP_small17 {a b r : ℕ} (ha : 4 ≤ a) (hr : r ≤ 17) :
    IndP a b r ↔ (a ≤ r ∧ r < b) ∨ (2 * a ≤ r ∧ r < 2 * b) ∨ (4 * a ≤ r ∧ r < 4 * b) := by
  constructor
  · rintro ⟨t, h1, h2⟩
    rcases t with _ | _ | _ | t
    · left
      rw [pow_zero, mul_one] at h1 h2
      exact ⟨h1, h2⟩
    · right; left
      rw [zero_add, pow_one] at h1 h2
      omega
    · right; right
      rw [show 0 + 1 + 1 = 2 from rfl] at h1 h2
      norm_num at h1 h2
      omega
    · exfalso
      have h8 : 8 ≤ 2 ^ (t + 1 + 1 + 1) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (t + 1 + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h32 := le_trans (Nat.mul_le_mul ha h8) h1
      omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, by rw [pow_zero, mul_one]; exact h1, by rw [pow_zero, mul_one]; exact h2⟩
    · exact ⟨1, by rw [pow_one]; omega, by rw [pow_one]; omega⟩
    · exact ⟨2, by norm_num; omega, by norm_num; omega⟩

/-- The closed form of `H*_17` (`r ≥ 1`), `0` at `r = 0`, in `ℤ`. -/
noncomputable def H17cl (r : ℕ) : ℤ :=
  if r = 0 then 0 else
    2 * (r : ℤ) - popc r - ind 4 6 r - ind 8 12 r - 2 * ind 12 14 r - ind 14 15 r - ind 16 18 r

lemma H17cl_rec {r : ℕ} (hr : 18 ≤ r) : H17cl r = r + H17cl (r / 2) := by
  have h1 := ind_div2 (a := 4) (b := 6) (r := r) (by omega)
  have h2 := ind_div2 (a := 8) (b := 12) (r := r) (by omega)
  have h3 := ind_div2 (a := 12) (b := 14) (r := r) (by omega)
  have h4 := ind_div2 (a := 14) (b := 15) (r := r) (by omega)
  have h5 := ind_div2 (a := 16) (b := 18) (r := r) (by omega)
  have hp := popc_of_pos (r := r) (by omega)
  have hr0 : r ≠ 0 := by omega
  have hr0' : r / 2 ≠ 0 := by omega
  unfold H17cl
  simp only [hr0, hr0', ↓reduceIte]
  rw [h1, h2, h3, h4, h5, hp]
  push_cast
  omega

theorem H17s_eq_H17cl (r : ℕ) : (H17s r : ℤ) = H17cl r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 18 with hr | hr
  · interval_cases r <;> simp [H17s, H17cl, ind, IndP_small17, popc]
  · have e := H17s_rec (r := r) (by omega) (by simp [H17sBase]; omega)
    rw [e, H17cl_rec hr, ← ih (r / 2) (by omega)]
    push_cast
    ring

/-- **Closed form of `H*_17`** (Theorem 1.2(3)): for `r ≥ 1`,
`H*_17(r) = 2r − s₂(r) − I(r; 4, 6) − I(r; 8, 12) − 2 I(r; 12, 14) − I(r; 14, 15) − I(r; 16, 18)`. -/
theorem H17s_closed {r : ℕ} (hr : 1 ≤ r) :
    (H17s r : ℤ) = 2 * r - popc r - ind 4 6 r - ind 8 12 r - 2 * ind 12 14 r - ind 14 15 r -
      ind 16 18 r := by
  rw [H17s_eq_H17cl]
  unfold H17cl
  simp only [show r ≠ 0 by omega, ↓reduceIte]

section Induction

variable {K : Type*} [Field K]

/-- Named base cases of `M(r) ≤ H*_17(r)` (superseded by `H17Base'` in `PaperVI.Exact1213`): `M(5) ≤ 7`, `M(8) ≤ 13`
(Paper III), `M(10) ≤ 16` (Paper IV), and `M(12) ≤ 20`, `M(13) ≤ 21`, `M(14) ≤ 24`, `M(16) ≤ 28`, `M(17) ≤ 29`
(Theorem 1.2(1)–(2)). -/
def H17Base (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)),
    (crk L = 5 → ncrk L ≤ 7) ∧ (crk L = 8 → ncrk L ≤ 13) ∧ (crk L = 10 → ncrk L ≤ 16) ∧
      (crk L = 12 → ncrk L ≤ 20) ∧ (crk L = 13 → ncrk L ≤ 21) ∧ (crk L = 14 → ncrk L ≤ 24) ∧
      (crk L = 16 → ncrk L ≤ 28) ∧ (crk L = 17 → ncrk L ≤ 29)

/-- **`M(r) ≤ H*_17(r)`** (Theorem 1.2(3)) over every infinite field, from `H17Base K`; the base cases
`r = 4`, `r = 9` and `r = 11` are proved. -/
theorem ncrk_le_H17s [Infinite K] (hB : H17Base K) {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) : ncrk L ≤ H17s (crk L) := by
  have h5 : Base5 K := fun m n _ _ L hL => (hB m n L).1 hL
  obtain ⟨-, h4, b5', b8', h9, b10', h11, b12', b13', b14', b16', b17'⟩ := H17s_base
  refine ncrk_le_of_rec H17s H17sBase H17s_strictMono.monotone
    (fun k hk hkB => (H17s_rec hk.ne' hkB).ge) (fun m n _ _ L hL => ?_) L
  simp only [H17sBase, Finset.mem_insert, Finset.mem_singleton] at hL
  obtain ⟨b5, b8, b10, b12, b13, b14, b16, b17⟩ := hB m n L
  rcases hL with h | h | h | h | h | h | h | h | h | h | h
  · rw [h, h4]; exact ncrk_le_six_of_crk_eq_four L h
  · rw [h, b5']; exact b5 h
  · rw [h, b8']; exact b8 h
  · rw [h, h9]; exact ncrk_le_14 L h
  · rw [h, b10']; exact b10 h
  · rw [h, h11]; exact ncrk_le_17 h5 L h
  · rw [h, b12']; exact b12 h
  · rw [h, b13']; exact b13 h
  · rw [h, b14']; exact b14 h
  · rw [h, b16']; exact b16 h
  · rw [h, b17']; exact b17 h

/-- `M(r) ≤ H*_17(r)` for Paper III's `M(r)` (`Mmax`), given `H17Base` over every algebraically closed field
`K : Type`. -/
theorem Mmax_le_H17s (hB : ∀ (K : Type) [Field K] [IsAlgClosed K], H17Base K) (r : ℕ) :
    Mmax r ≤ H17s r := by
  refine csSup_le' fun s hs => ?_
  obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
  rw [← hc]
  exact ncrk_le_H17s (hB K) L

end Induction

end PaperVI
