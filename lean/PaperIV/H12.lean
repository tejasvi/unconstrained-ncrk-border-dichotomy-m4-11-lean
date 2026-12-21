/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Thm13PR
import TensorRanksII.NcrkGBound
import Mathlib.Tactic.IntervalCases

/-!
# The recursive bound `H*_12` (`main.tex` lines 121–124, 468)

* `H12s`: `H*_12(0) = 0`, `H*_12(4) = 6`, `H*_12(5) = 7`, `H*_12(8) = 13`, `H*_12(9) = 14`,
  `H*_12(10) = 16`, `H*_12(12) = 21`, and `H*_12(r) = r + H*_12(⌊r/2⌋)` otherwise (line 121).
* `H12s_closed`: for `r ≥ 1`, `H*_12(r) = 2r − s₂(r) − I(r; 4, 6) − I(r; 8, 11) − I(r; 12, 13)` (line 123),
  where `I(r; a, b) = 1` iff `a 2^t ≤ r < b 2^t` for some `t ≥ 0` (line 111; `IndP`, `ind`). The identity
  is stated in `ℤ`, so it involves no truncated subtraction.
* `H12s_strictMono`: `H*_12` is strictly increasing (line 468); `H12s_values_13_25` lists
  `H*_12(13..25)`.
* `ncrk_le_of_rec`: the induction of [Tom26c, Lemma 3.1(2)]. Over an infinite field, if `H` is
  monotone, `r + H(⌊r/2⌋) ≤ H(r)` for every `r ≥ 1` outside a finite set `B` of base cases, and
  `ncrk L ≤ H(crk L)` whenever `crk L ∈ B`, then `ncrk L ≤ H(crk L)` for every `L`.
* `ncrk_le_H12s` (conditional on the named hypothesis `H12Base K`): `ncrk L ≤ H*_12(crk L)` over every
  infinite field (line 123, "`M(r) ≤ H*_12(r)`"). The base case `crk = 4` is proved, using our own Tensor-Rank
  Paper II bound `ncrk ≤ 6` (`ncrk_le_six_of_crk_eq_four`). The upper bounds for the base cases
  `crk ∈ {5, 8, 9, 10, 12}` (`M(5) ≤ 7`, `M(8) ≤ 13`, `M(12) ≤ 21` from Paper III; `M(9) ≤ 14`,
  `M(10) ≤ 16` from Paper IV Theorem 1.2(2)) enter as the named hypothesis `H12Base K`. `Mmax_le_H12s` is the
  version for Paper III's `M(r)` (`Mmax`). The case `crk = 9` is discharged in
  `PaperIV.Rig4Final.ncrk_le_H12s'` / `Mmax_le_H12s'`.

Not formalized here: the slice-rank consequence `SR_F(T) ≤ H*_12(r)` (line 125).
-/

open scoped BigOperators Matrix
open Module TensorRanksII

namespace PaperIV

/-! ### The recursion and its closed form -/

/-- `H*_12` (`main.tex` line 121). -/
def H12s (r : ℕ) : ℕ :=
  if _h : r = 0 then 0 else if r = 4 then 6 else if r = 5 then 7 else if r = 8 then 13 else
  if r = 9 then 14 else if r = 10 then 16 else if r = 12 then 21 else r + H12s (r / 2)
decreasing_by omega

/-- The base cases of `H*_12`. -/
def H12sBase : Finset ℕ := {4, 5, 8, 9, 10, 12}

lemma H12s_rec {r : ℕ} (h0 : r ≠ 0) (hB : r ∉ H12sBase) : H12s r = r + H12s (r / 2) := by
  simp only [H12sBase, Finset.mem_insert, Finset.mem_singleton, not_or] at hB
  obtain ⟨h4, h5, h8, h9, h10, h12⟩ := hB
  rw [H12s]
  simp [h0, h4, h5, h8, h9, h10, h12]

lemma H12s_base : H12s 0 = 0 ∧ H12s 4 = 6 ∧ H12s 5 = 7 ∧ H12s 8 = 13 ∧ H12s 9 = 14 ∧ H12s 10 = 16 ∧
    H12s 12 = 21 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [H12s]

/-- `H*_12(0..12) = (0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16, 18, 21)` (`main.tex` line 468). -/
theorem H12s_values_0_12 : H12s 0 = 0 ∧ H12s 1 = 1 ∧ H12s 2 = 3 ∧ H12s 3 = 4 ∧ H12s 4 = 6 ∧ H12s 5 = 7 ∧
    H12s 6 = 10 ∧ H12s 7 = 11 ∧ H12s 8 = 13 ∧ H12s 9 = 14 ∧ H12s 10 = 16 ∧ H12s 11 = 18 ∧
    H12s 12 = 21 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [H12s]

/-- `H*_12(13..25) = (23, 25, 26, 29, 30, 32, 33, 36, 37, 40, 41, 45, 46)` (`main.tex` line 468). -/
theorem H12s_values_13_25 : H12s 13 = 23 ∧ H12s 14 = 25 ∧ H12s 15 = 26 ∧ H12s 16 = 29 ∧
    H12s 17 = 30 ∧ H12s 18 = 32 ∧ H12s 19 = 33 ∧ H12s 20 = 36 ∧ H12s 21 = 37 ∧ H12s 22 = 40 ∧
    H12s 23 = 41 ∧ H12s 24 = 45 ∧ H12s 25 = 46 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [H12s]

lemma H12s_lt_succ (r : ℕ) : H12s r < H12s (r + 1) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 25 with hr | hr
  · interval_cases r <;> simp [H12s]
  · have e1 := H12s_rec (r := r + 1) (by omega) (by simp [H12sBase]; omega)
    have e2 := H12s_rec (r := r) (by omega) (by simp [H12sBase]; omega)
    rw [e1, e2]
    rcases (by omega : (r + 1) / 2 = r / 2 ∨ (r + 1) / 2 = r / 2 + 1) with h | h
    · rw [h]
      omega
    · have := ih (r / 2) (by omega)
      rw [h]
      omega

/-- `H*_12` is strictly increasing (`main.tex` line 468). -/
theorem H12s_strictMono : StrictMono H12s := strictMono_nat_of_lt_succ H12s_lt_succ

/-- `I(r; a, b)`: `a 2^t ≤ r < b 2^t` for some `t ≥ 0` (`main.tex` line 111). -/
def IndP (a b r : ℕ) : Prop := ∃ t : ℕ, a * 2 ^ t ≤ r ∧ r < b * 2 ^ t

open Classical in
/-- The indicator `I(r; a, b) ∈ {0, 1}`. -/
noncomputable def ind (a b r : ℕ) : ℕ := if IndP a b r then 1 else 0

/-- The closed form `H*_cl(r) = 2r − s₂(r) − I(r; 4, 6) − I(r; 8, 11) − I(r; 12, 13)` (`r ≥ 1`),
`H*_cl(0) = 0`, in `ℤ` (`main.tex` line 468). -/
noncomputable def Hcl (r : ℕ) : ℤ :=
  if r = 0 then 0 else 2 * (r : ℤ) - popc r - ind 4 6 r - ind 8 11 r - ind 12 13 r

lemma IndP_small {a b r : ℕ} (ha : 4 ≤ a) (hr : r ≤ 12) :
    IndP a b r ↔ (a ≤ r ∧ r < b) ∨ (2 * a ≤ r ∧ r < 2 * b) := by
  constructor
  · rintro ⟨t, h1, h2⟩
    rcases t with _ | _ | t
    · left
      rw [pow_zero, mul_one] at h1 h2
      exact ⟨h1, h2⟩
    · right
      rw [zero_add, pow_one] at h1 h2
      omega
    · exfalso
      have h4 : 4 ≤ 2 ^ (t + 1 + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (t + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h16 := le_trans (Nat.mul_le_mul ha h4) h1
      omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, by rw [pow_zero, mul_one]; exact h1, by rw [pow_zero, mul_one]; exact h2⟩
    · exact ⟨1, by rw [pow_one]; omega, by rw [pow_one]; omega⟩

/-- For `r ≥ b`, `I(r; a, b) = I(⌊r/2⌋; a, b)` (`main.tex` line 468: "shifting `r` right by one bit"). -/
lemma IndP_div2 {a b r : ℕ} (hb : b ≤ r) : IndP a b r ↔ IndP a b (r / 2) := by
  constructor
  · rintro ⟨t, h1, h2⟩
    rcases t with _ | s
    · rw [pow_zero, mul_one] at h2
      omega
    · refine ⟨s, ?_, ?_⟩
      · rw [Nat.le_div_iff_mul_le (by norm_num)]
        calc a * 2 ^ s * 2 = a * 2 ^ (s + 1) := by ring
          _ ≤ r := h1
      · rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        calc r < b * 2 ^ (s + 1) := h2
          _ = b * 2 ^ s * 2 := by ring
  · rintro ⟨s, h1, h2⟩
    refine ⟨s + 1, ?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by norm_num)] at h1
      calc a * 2 ^ (s + 1) = a * 2 ^ s * 2 := by ring
        _ ≤ r := h1
    · rw [Nat.div_lt_iff_lt_mul (by norm_num)] at h2
      calc r < b * 2 ^ s * 2 := h2
        _ = b * 2 ^ (s + 1) := by ring

lemma ind_div2 {a b r : ℕ} (hb : b ≤ r) : ind a b r = ind a b (r / 2) := by
  have h := IndP_div2 (a := a) hb
  unfold ind
  by_cases h1 : IndP a b r
  · have h2 : IndP a b (r / 2) := h.mp h1
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬ IndP a b (r / 2) := fun h2 => h1 (h.mpr h2)
    simp only [h1, h2, ↓reduceIte]

lemma Hcl_rec {r : ℕ} (hr : 13 ≤ r) : Hcl r = r + Hcl (r / 2) := by
  have h1 := ind_div2 (a := 4) (b := 6) (r := r) (by omega)
  have h2 := ind_div2 (a := 8) (b := 11) (r := r) (by omega)
  have h3 := ind_div2 (a := 12) (b := 13) (r := r) (by omega)
  have hp := popc_of_pos (r := r) (by omega)
  have hr0 : r ≠ 0 := by omega
  have hr0' : r / 2 ≠ 0 := by omega
  unfold Hcl
  simp only [hr0, hr0', ↓reduceIte]
  rw [h1, h2, h3, hp]
  push_cast
  omega

theorem H12s_eq_Hcl (r : ℕ) : (H12s r : ℤ) = Hcl r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 13 with hr | hr
  · interval_cases r <;> simp [H12s, Hcl, ind, IndP_small, popc]
  · have e := H12s_rec (r := r) (by omega) (by simp [H12sBase]; omega)
    rw [e, Hcl_rec hr, ← ih (r / 2) (by omega)]
    push_cast
    ring

/-- **Closed form of `H*_12`** (`main.tex` line 123): for `r ≥ 1`,
`H*_12(r) = 2r − s₂(r) − I(r; 4, 6) − I(r; 8, 11) − I(r; 12, 13)`. -/
theorem H12s_closed {r : ℕ} (hr : 1 ≤ r) :
    (H12s r : ℤ) = 2 * r - popc r - ind 4 6 r - ind 8 11 r - ind 12 13 r := by
  rw [H12s_eq_Hcl]
  unfold Hcl
  simp only [show r ≠ 0 by omega, ↓reduceIte]

/-! ### `M(r) ≤ H*_12(r)` -/

section Induction

variable {K : Type*} [Field K]

/-- The induction of [Tom26c, Lemma 3.1(2)] for a general bound `H`, over index types in `Type`. -/
theorem ncrk_le_of_rec_aux [Infinite K] (H : ℕ → ℕ) (B : Finset ℕ) (hmono : Monotone H)
    (hrec : ∀ k, 0 < k → k ∉ B → k + H (k / 2) ≤ H k)
    (hbase : ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)),
      crk L ∈ B → ncrk L ≤ H (crk L)) :
    ∀ (k : ℕ) (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)),
      crk L = k → ncrk L ≤ H k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m n _ _ L hk
  classical
  by_cases hB : k ∈ B
  · rw [← hk]
    exact hbase m n L (by rw [hk]; exact hB)
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    rw [ncrk_eq_zero_of_crk_eq_zero hk]
    exact Nat.zero_le _
  obtain ⟨A, hAL, hAr⟩ := exists_rank_eq_crk L
  obtain ⟨P, P', Q, Q', hP, hP2, hQ, hQ2, hPAQ⟩ := exists_normal_form A
  have hcardn : Fintype.card (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) = Fintype.card n := by
    have := A.rank_le_card_width
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hncrk : ncrk (transport P Q L) = ncrk L := ncrk_transport hP hP2 hQ hQ2 hcardn L
  have hcrk : crk (transport P Q L) ≤ A.rank := ((crk_transport hP hQ L).trans hAr.symm).le
  have hA0 : Matrix.fromBlocks 1 0 0 0 ∈ transport P Q L := mem_transport.mpr ⟨A, hAL, hPAQ⟩
  have hS : ∀ B ∈ transport P Q L, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA0 hcrk hB).1
  have hsum := crk_blkQ_add_crk_blkR hA0 hcrk
  have hrk : A.rank = k := hAr.trans hk
  have hr := hrec k hpos hB
  rw [← hncrk]
  rcases le_total (crk ((transport P Q L).map blkQ)) (crk ((transport P Q L).map blkR))
    with hle | hle
  · have h1 := ih _ (by omega) _ _ ((transport P Q L).map blkQ) rfl
    have h2 := ncrk_le_add_ncrk_blkQ hS
    have h3 : H (crk ((transport P Q L).map blkQ)) ≤ H (k / 2) := hmono (by omega)
    omega
  · have h1 := ih _ (by omega) _ _ ((transport P Q L).map blkR) rfl
    have h2 := ncrk_le_add_ncrk_blkR hS
    have h3 : H (crk ((transport P Q L).map blkR)) ≤ H (k / 2) := hmono (by omega)
    omega

/-- **The induction of [Tom26c, Lemma 3.1(2)]** for a general bound `H` (`main.tex` line 468): over an
infinite field, if `H` is monotone, `r + H(⌊r/2⌋) ≤ H(r)` for `r ≥ 1` outside `B`, and
`ncrk L ≤ H(crk L)` whenever `crk L ∈ B`, then `ncrk L ≤ H(crk L)` for every `L`. -/
theorem ncrk_le_of_rec [Infinite K] (H : ℕ → ℕ) (B : Finset ℕ) (hmono : Monotone H)
    (hrec : ∀ k, 0 < k → k ∉ B → k + H (k / 2) ≤ H k)
    (hbase : ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)),
      crk L ∈ B → ncrk L ≤ H (crk L))
    {m n : Type*} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) :
    ncrk L ≤ H (crk L) := by
  classical
  obtain ⟨A, -, hAr⟩ := exists_rank_eq_crk L
  obtain ⟨P, P', Q, Q', hP, hP2, hQ, hQ2, -⟩ := exists_normal_form A
  have hcardn : Fintype.card (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) = Fintype.card n := by
    have := A.rank_le_card_width
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  rw [← ncrk_transport hP hP2 hQ hQ2 hcardn L, ← crk_transport hP hQ L]
  exact ncrk_le_of_rec_aux H B hmono hrec hbase _ _ _ _ rfl

/-- The base cases of `M(r) ≤ H*_12(r)` other than `r = 4`, over `K` (named hypothesis):
`M(5) ≤ 7`, `M(8) ≤ 13`, `M(12) ≤ 21` ([Tom26c]) and `M(9) ≤ 14`, `M(10) ≤ 16` (Theorem 1.2(2)). -/
def H12Base (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)),
    (crk L = 5 → ncrk L ≤ 7) ∧ (crk L = 8 → ncrk L ≤ 13) ∧ (crk L = 9 → ncrk L ≤ 14) ∧
      (crk L = 10 → ncrk L ≤ 16) ∧ (crk L = 12 → ncrk L ≤ 21)

/-- **`M(r) ≤ H*_12(r)`** (`main.tex` line 123), over an infinite field `K`: given the base cases
`H12Base K`, every matrix space satisfies `ncrk L ≤ H*_12(crk L)`. The base case `crk L = 4` is proved
(`ncrk_le_six_of_crk_eq_four`). -/
theorem ncrk_le_H12s [Infinite K] (hB : H12Base K) {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) : ncrk L ≤ H12s (crk L) := by
  obtain ⟨-, h4, h5, h8, h9, h10, h12⟩ := H12s_base
  refine ncrk_le_of_rec H12s H12sBase H12s_strictMono.monotone
    (fun k hk hkB => (H12s_rec hk.ne' hkB).ge) (fun m n _ _ L hL => ?_) L
  simp only [H12sBase, Finset.mem_insert, Finset.mem_singleton] at hL
  obtain ⟨b5, b8, b9, b10, b12⟩ := hB m n L
  rcases hL with h | h | h | h | h | h
  · rw [h, h4]; exact ncrk_le_six_of_crk_eq_four L h
  · rw [h, h5]; exact b5 h
  · rw [h, h8]; exact b8 h
  · rw [h, h9]; exact b9 h
  · rw [h, h10]; exact b10 h
  · rw [h, h12]; exact b12 h

end Induction

/-- **`M(r) ≤ H*_12(r)` for Paper III's `M(r)`** (`main.tex` line 123), given the base cases over every
algebraically closed field `K : Type`. -/
theorem Mmax_le_H12s (hB : ∀ (K : Type) [Field K] [IsAlgClosed K], H12Base K) (r : ℕ) :
    Mmax r ≤ H12s r := by
  refine csSup_le' fun s hs => ?_
  obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
  rw [← hc]
  exact ncrk_le_H12s (hB K) L

end PaperIV
