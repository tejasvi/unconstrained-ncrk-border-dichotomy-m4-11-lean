/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.Core9
import PaperVI.Lower
import PaperVI.H17

/-!
# Theorem 1.2(1): `M(12) = 20` and `M(13) = 21` given `M(5) ≤ 7`; `M(r) ≤ H*_17(r)` with fewer base cases

Paper VI, Theorem 1.2(1) and (3), over every infinite field:
* `ncrk_twelve_exact`, `ncrk_thirteen_exact`: over an infinite field `K : Type` with `M(5) ≤ 7`, every space with
  `crk = 12` (resp. `13`) has `ncrk ≤ 20` (resp. `21`), and some space attains it (`X(2,5)^{⊕2}`, resp.
  `X(2,5)^{⊕2} ⊕ E₁₁`).
* `Mmax_twelve_eq : Mmax 12 = 20`, `Mmax_thirteen_eq : Mmax 13 = 21` for Paper III's `M(r)`, given `M(5) ≤ 7` over
  every algebraically closed field `K : Type`.
* `H17Base'`, `ncrk_le_H17s'`, `Mmax_le_H17s'`: `M(r) ≤ H*_17(r)` from the base cases `M(5) ≤ 7`, `M(8) ≤ 13`,
  `M(10) ≤ 16`, `M(14) ≤ 24`, `M(16) ≤ 28`, `M(17) ≤ 29`; the cases `r = 4, 9, 11, 12, 13` are proved.

Not formalized: `M(14) ≤ 24`, `M(16) ≤ 28`, `M(17) ≤ 29` (Theorem 1.2(2)), `M(5) ≤ 7`, `M(8) ≤ 13`, `M(10) ≤ 16`,
the slice-rank corollary, the density remark, finite fields (all statements are over infinite fields), the
Schur-complement reduction of Lemma 3.1(2)(a)–(c) (not needed: `PaperVI.Core9` uses a different route), the clause
"`Δ_Q = 0 ⇒ p = 0`" of Lemma 3.1(1) as a separate statement, and Theorem 1.3(1)–(2).
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

/-- **`M(12) = 20` over a single infinite field `K`**, given `M(5) ≤ 7` over `K`. -/
theorem ncrk_twelve_exact (K : Type) [Field K] [Infinite K] (h5 : Base5 K) :
    (∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)), crk L = 12 → ncrk L ≤ 20) ∧
      ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule K (Matrix m n K)),
        crk L = 12 ∧ ncrk L = 20 :=
  ⟨fun _ _ _ _ L hL => ncrk_le_20_of_base5 h5 L hL, exists_crk12_ncrk20 K⟩

/-- **`M(13) = 21` over a single infinite field `K`**, given `M(5) ≤ 7` over `K`. -/
theorem ncrk_thirteen_exact (K : Type) [Field K] [Infinite K] (h5 : Base5 K) :
    (∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)), crk L = 13 → ncrk L ≤ 21) ∧
      ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule K (Matrix m n K)),
        crk L = 13 ∧ ncrk L = 21 :=
  ⟨fun _ _ _ _ L hL => ncrk_le_21_of_base5 h5 L hL, exists_crk13_ncrk21 K⟩

/-- **`M(12) = 20`** for Paper III's `M(r)`, given `M(5) ≤ 7` over every algebraically closed `K : Type`. -/
theorem Mmax_twelve_eq (h5 : ∀ (K : Type) [Field K] [IsAlgClosed K], Base5 K) : Mmax 12 = 20 := by
  refine le_antisymm (csSup_le' fun s hs => ?_) twenty_le_Mmax_twelve
  obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
  exact ncrk_le_20_of_base5 (h5 K) L hc

/-- **`M(13) = 21`** for Paper III's `M(r)`, given `M(5) ≤ 7` over every algebraically closed `K : Type`. -/
theorem Mmax_thirteen_eq (h5 : ∀ (K : Type) [Field K] [IsAlgClosed K], Base5 K) : Mmax 13 = 21 := by
  refine le_antisymm (csSup_le' fun s hs => ?_) twentyone_le_Mmax_thirteen
  obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
  exact ncrk_le_21_of_base5 (h5 K) L hc

variable {K : Type*} [Field K]

/-- The base cases of `M(r) ≤ H*_17(r)` not proved in this development (named hypothesis): `M(5) ≤ 7`, `M(8) ≤ 13`,
`M(10) ≤ 16`, `M(14) ≤ 24`, `M(16) ≤ 28`, `M(17) ≤ 29`. The first three are cited from Papers III and IV; the last
three are Theorem 1.2(2) of Paper VI, which is not formalized here. -/
def H17Base' (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)),
    (crk L = 5 → ncrk L ≤ 7) ∧ (crk L = 8 → ncrk L ≤ 13) ∧ (crk L = 10 → ncrk L ≤ 16) ∧
      (crk L = 14 → ncrk L ≤ 24) ∧ (crk L = 16 → ncrk L ≤ 28) ∧ (crk L = 17 → ncrk L ≤ 29)

/-- **`M(r) ≤ H*_17(r)`** (Theorem 1.2(3)) over every infinite field, from `H17Base' K`; the base cases
`r = 4, 9, 11, 12, 13` are proved (`11, 12, 13` from `M(5) ≤ 7`). -/
theorem ncrk_le_H17s' [Infinite K] (hB : H17Base' K) {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) : ncrk L ≤ H17s (crk L) := by
  have h5 : Base5 K := fun m n _ _ L hL => (hB m n L).1 hL
  refine ncrk_le_H17s (fun m n _ _ L => ?_) L
  obtain ⟨b5, b8, b10, b14, b16, b17⟩ := hB m n L
  exact ⟨b5, b8, b10, fun h => ncrk_le_20_of_base5 h5 L h, fun h => ncrk_le_21_of_base5 h5 L h, b14,
    b16, b17⟩

/-- `M(r) ≤ H*_17(r)` for Paper III's `M(r)` (`Mmax`), given `H17Base'` over every algebraically closed field
`K : Type`. -/
theorem Mmax_le_H17s' (hB : ∀ (K : Type) [Field K] [IsAlgClosed K], H17Base' K) (r : ℕ) :
    Mmax r ≤ H17s r := by
  refine csSup_le' fun s hs => ?_
  obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
  rw [← hc]
  exact ncrk_le_H17s' (hB K) L

end PaperVI
