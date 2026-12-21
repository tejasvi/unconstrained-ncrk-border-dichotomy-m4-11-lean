/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4F
import PaperIV.H12

/-!
# Paper IV Theorem 1.2(1) and `M(9) ≤ 14` (`main.tex` lines 113–117, 413–436)

* `rank4_rigidity`: **Theorem 1.2(1)** over every infinite field `K`. Every matrix space `Q` with
  `crk Q = 4` and `ncrk Q = 6` has `d_Q = d_Q^row = 6`. Here `d_Q` is the dimension of the span of all images
  (column space) and `d_Q^row` the dimension of the span of all row spaces. The paper states this over
  `F̄`; for an infinite field `K`, `crk` (max over `K`-points) is the generic rank, and the statement is
  proved directly over `K`.
* `rigidity4_holds`: the named hypothesis `Rigidity4 K` of `PaperIV.M9` is proved.
* `ncrk_le_14`: **`M(9) ≤ 14`** over every infinite field: `crk L = 9 ⇒ ncrk L ≤ 14`;
  `Mmax_nine_le` is the version for Paper III's `M(r)`.
* `ncrk_le_H12s'`, `Mmax_le_H12s'`: `M(r) ≤ H*_12(r)` with the base case `r = 9` now proved. The remaining
  inputs are `M(5) ≤ 7`, `M(8) ≤ 13`, `M(10) ≤ 16`, `M(12) ≤ 21`.

Not formalized:
* the lower bounds `M(9) ≥ 14` (via `X(2,5) ⊕ Alt₃ ⊕ E₁₁`) and `M(10) ≥ 16` (via `X(2,5) ⊕ Alt₃^{⊕2}`);
* `M(10) ≤ 16`;
* hence the exact values `M(9) = 14`, `M(10) = 16` and the table at line 119;
* the base cases `M(5) ≤ 7`, `M(8) ≤ 13`, `M(10) ≤ 16`, `M(12) ≤ 21` of `M(r) ≤ H*_12(r)` (named hypothesis
  `H12Base'`);
* the slice-rank consequence `SR_F(T) ≤ H*_12(r)` (line 125);
* the field-extension invariance of `ncrk` ([Tom26c, Lemma 2.1]), which relates `H12Base'` over an infinite,
  non-closed field to the paper's base cases over `F̄`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K]

/-- **Theorem 1.2(1), rank-4 rigidity** (`main.tex` line 116), over every infinite field. -/
theorem rank4_rigidity [Infinite K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (Q : Submodule K (Matrix m n K)) (hc : crk Q = 4) (hn : ncrk Q = 6) :
    dQ Q = 6 ∧ dQrow Q = 6 := by
  refine ⟨le_antisymm (rig_col Q hc hn) (hn ▸ ncrk_le_dQ Q), ?_⟩
  have hc' : crk (trSp Q) = 4 := by rw [crk_trSp]; exact hc
  have hn' : ncrk (trSp Q) = 6 := by rw [ncrk_trSp]; exact hn
  exact le_antisymm (rig_col (trSp Q) hc' hn') (hn' ▸ ncrk_le_dQ (trSp Q))

theorem rigidity4_holds [Infinite K] : Rigidity4 K :=
  fun _ _ _ _ _ _ Q hc hn => rank4_rigidity Q hc hn

/-- **`M(9) ≤ 14`** (`main.tex` line 117, proof at line 436), over every infinite field. -/
theorem ncrk_le_14 [Infinite K] {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) (h9 : crk L = 9) : ncrk L ≤ 14 :=
  ncrk_le_14_of_crk_eq_nine rigidity4_holds L h9

/-- `M(9) ≤ 14` for Paper III's `M(r)` (`Mmax`, over algebraically closed fields `K : Type`). -/
theorem Mmax_nine_le : Mmax 9 ≤ 14 := by
  refine csSup_le' fun s hs => ?_
  obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
  exact ncrk_le_14 L hc

/-- The base cases of `M(r) ≤ H*_12(r)` that remain unproved (named hypothesis): `M(5) ≤ 7`,
`M(8) ≤ 13`, `M(12) ≤ 21` ([Tom26c]) and `M(10) ≤ 16` (Theorem 1.2(2)). -/
def H12Base' (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)),
    (crk L = 5 → ncrk L ≤ 7) ∧ (crk L = 8 → ncrk L ≤ 13) ∧ (crk L = 10 → ncrk L ≤ 16) ∧
      (crk L = 12 → ncrk L ≤ 21)

/-- **`M(r) ≤ H*_12(r)`** (`main.tex` line 123) over every infinite field, with the base cases
`r = 4` (Tensor-Rank Paper II) and `r = 9` (`ncrk_le_14`) proved. -/
theorem ncrk_le_H12s' [Infinite K] (hB : H12Base' K) {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) : ncrk L ≤ H12s (crk L) := by
  refine ncrk_le_H12s (fun m n _ _ L => ?_) L
  obtain ⟨b5, b8, b10, b12⟩ := hB m n L
  exact ⟨b5, b8, ncrk_le_14 L, b10, b12⟩

/-- `M(r) ≤ H*_12(r)` for Paper III's `M(r)` (`Mmax`), given the remaining base cases over every
algebraically closed field `K : Type`. -/
theorem Mmax_le_H12s' (hB : ∀ (K : Type) [Field K] [IsAlgClosed K], H12Base' K) (r : ℕ) :
    Mmax r ≤ H12s r := by
  refine csSup_le' fun s hs => ?_
  obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
  rw [← hc]
  exact ncrk_le_H12s' (hB K) L

end PaperIV
