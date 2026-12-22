/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.Exact1213
import PaperVII.PaperIIIBase
import PaperVII.SmallRanks

/-!
# Paper VI with no named input

Version 1 of this record proves several results from named inputs: `Base5 K` (`M(5) ≤ 7`, Paper III,
Proposition 3.3), and the base cases `H13Base'` and `H17Base'` of `M(r) ≤ H*_13(r)` and `M(r) ≤ H*_17(r)`. This
module proves these inputs over every infinite field, using modules included byte-identically from the Paper VII Lean
record (version 2), which itself includes the Paper III Lean record:

* `M(5) ≤ 7` and `M(8) ≤ 13`: `PaperVII.base5`, `PaperVII.base8` (Paper III, Propositions 3.3 and 3.5, as proved in
  the included Paper III record);
* `M(10) ≤ 16` (`ncrk_le_16_final`): adding a `1 × 1` block to a space with `crk = 10` gives a space with `crk = 11`
  and one more in `ncrk` (`crk_dsum`, `ncrk_dsum`), and Theorem 1.1 (2) gives `M(11) ≤ 17` (`ncrk_le_17`);
* **Theorem 1.2 (2)**, `M(14) ≤ 24`, `M(16) ≤ 28` and `M(17) ≤ 29` (`thm12_2_final`): `PaperVII.ncrk_le_smallBound`,
  proved in the Paper VII record by the master step of Paper VII, a different route from Paper VI's.

Hence, with no named input: Theorem 1.1 (2), `M(11) = 17` (`ncrk_eleven_exact_final`, `Mmax_eleven_eq_final`);
Theorem 1.2 (1), `M(12) = 20` and `M(13) = 21` (`ncrk_twelve_exact_final`, `ncrk_thirteen_exact_final`,
`Mmax_twelve_eq_final`, `Mmax_thirteen_eq_final`); the bound `M(r) ≤ H*_13(r)` (`ncrk_le_H13s_final`,
`Mmax_le_H13s_final`); and Theorem 1.2 (3), `M(r) ≤ H*_17(r)` (`ncrk_le_H17s_final`, `Mmax_le_H17s_final`).
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

variable {K : Type*} [Field K]

/-- **The named input `Base5 K` holds** (`M(5) ≤ 7`, Paper III, Proposition 3.3) over every infinite field. -/
theorem base5_holds [Infinite K] : Base5 K := PaperVII.base5

/-- The full `1 × 1` matrix space has commutative rank `1`. -/
theorem crk_top_one : crk (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K)) = 1 := by
  apply le_antisymm
  · obtain ⟨A, -, hA⟩ := exists_rank_eq_crk (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K))
    rw [← hA]
    simpa using Matrix.rank_le_card_width A
  · have h := rank_le_crk (L := (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K))) (A := 1) Submodule.mem_top
    simpa [Matrix.rank_one] using h

/-- `M(11) ≤ 17` (Theorem 1.1 (2)) over every infinite field, with no named input. -/
theorem ncrk_le_17_final [Infinite K] {m n : Type*} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (h11 : crk L = 11) : ncrk L ≤ 17 :=
  ncrk_le_17 base5_holds L h11

/-- **`M(10) ≤ 16`** over every infinite field: from `M(11) ≤ 17` by adding a `1 × 1` block. -/
theorem ncrk_le_16_final [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (h10 : crk L = 10) : ncrk L ≤ 16 := by
  have hE : crk (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K)) = 1 := crk_top_one
  have hEn : 1 ≤ ncrk (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K)) := by
    have h := PaperVII.crk_le_ncrk' (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K))
    rwa [hE] at h
  have h11 : crk (dsum L (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K))) = 11 := by
    rw [crk_dsum, h10, hE]
  have h17 := ncrk_le_17_final _ h11
  rw [ncrk_dsum] at h17
  omega

/-- `NcrkLe17 K` holds over every infinite field. -/
theorem ncrkLe17_holds [Infinite K] : NcrkLe17 K := ncrkLe17_of_base5 base5_holds

/-- `Core9 K` holds over every infinite field. -/
theorem core9_holds [Infinite K] : Core9 K := core9_of_base5 base5_holds

/-- `M(12) ≤ 20` (Theorem 1.2 (1)) over every infinite field, with no named input. -/
theorem ncrk_le_20_final [Infinite K] {m n : Type*} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (h12 : crk L = 12) : ncrk L ≤ 20 :=
  ncrk_le_20_of_base5 base5_holds L h12

/-- `M(13) ≤ 21` (Theorem 1.2 (1)) over every infinite field, with no named input. -/
theorem ncrk_le_21_final [Infinite K] {m n : Type*} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (h13 : crk L = 13) : ncrk L ≤ 21 :=
  ncrk_le_21_of_base5 base5_holds L h13

/-- **Theorem 1.2 (2)** over every infinite field, with no named input: `M(14) ≤ 24`, `M(16) ≤ 28` and
`M(17) ≤ 29` (`PaperVII.ncrk_le_smallBound`, by the master step of Paper VII). -/
theorem thm12_2_final [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) :
    (crk L = 14 → ncrk L ≤ 24) ∧ (crk L = 16 → ncrk L ≤ 28) ∧ (crk L = 17 → ncrk L ≤ 29) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := PaperVII.ncrk_le_smallBound L (by omega)
    rw [h] at h'
    exact h'.trans (by decide)
  · have h' := PaperVII.ncrk_le_smallBound L (by omega)
    rw [h] at h'
    exact h'.trans (by decide)
  · have h' := PaperVII.ncrk_le_smallBound L (by omega)
    rw [h] at h'
    exact h'.trans (by decide)

/-- **Theorem 1.1 (2), `M(11) = 17`, over a single infinite field `K`**, with no named input. -/
theorem ncrk_eleven_exact_final (K : Type) [Field K] [Infinite K] :
    (∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)), crk L = 11 → ncrk L ≤ 17) ∧
      ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule K (Matrix m n K)),
        crk L = 11 ∧ ncrk L = 17 :=
  ncrk_eleven_exact K base5_holds

/-- **Theorem 1.2 (1), `M(12) = 20`, over a single infinite field `K`**, with no named input. -/
theorem ncrk_twelve_exact_final (K : Type) [Field K] [Infinite K] :
    (∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)), crk L = 12 → ncrk L ≤ 20) ∧
      ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule K (Matrix m n K)),
        crk L = 12 ∧ ncrk L = 20 :=
  ncrk_twelve_exact K base5_holds

/-- **Theorem 1.2 (1), `M(13) = 21`, over a single infinite field `K`**, with no named input. -/
theorem ncrk_thirteen_exact_final (K : Type) [Field K] [Infinite K] :
    (∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)), crk L = 13 → ncrk L ≤ 21) ∧
      ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule K (Matrix m n K)),
        crk L = 13 ∧ ncrk L = 21 :=
  ncrk_thirteen_exact K base5_holds

/-- **`M(11) = 17`** (Theorem 1.1 (2)) for Paper III's `M(r)` (`Mmax`), with no named input. -/
theorem Mmax_eleven_eq_final : Mmax 11 = 17 := Mmax_eleven_eq (fun _ _ _ => base5_holds)

/-- **`M(12) = 20`** (Theorem 1.2 (1)) for Paper III's `M(r)` (`Mmax`), with no named input. -/
theorem Mmax_twelve_eq_final : Mmax 12 = 20 := Mmax_twelve_eq (fun _ _ _ => base5_holds)

/-- **`M(13) = 21`** (Theorem 1.2 (1)) for Paper III's `M(r)` (`Mmax`), with no named input. -/
theorem Mmax_thirteen_eq_final : Mmax 13 = 21 := Mmax_thirteen_eq (fun _ _ _ => base5_holds)

/-- **The named input `H13Base'` holds** over every infinite field. -/
theorem h13Base'_holds [Infinite K] : H13Base' K := fun m n _ _ L =>
  ⟨fun h => PaperVII.base5 m n L h, fun h => PaperVII.base8 m n L h, fun h => ncrk_le_16_final L h,
    fun h => (ncrk_le_20_final L h).trans (by norm_num)⟩

/-- **The named input `H13Base` holds** over every infinite field. -/
theorem h13Base_holds [Infinite K] : H13Base K := fun m n _ _ L =>
  ⟨fun h => PaperVII.base5 m n L h, fun h => PaperVII.base8 m n L h, fun h => ncrk_le_16_final L h,
    fun h => ncrk_le_17_final L h, fun h => (ncrk_le_20_final L h).trans (by norm_num)⟩

/-- **The named input `H17Base'` holds** over every infinite field. -/
theorem h17Base'_holds [Infinite K] : H17Base' K := fun m n _ _ L =>
  ⟨fun h => PaperVII.base5 m n L h, fun h => PaperVII.base8 m n L h, fun h => ncrk_le_16_final L h,
    (thm12_2_final L).1, (thm12_2_final L).2.1, (thm12_2_final L).2.2⟩

/-- **The named input `H17Base` holds** over every infinite field. -/
theorem h17Base_holds [Infinite K] : H17Base K := fun m n _ _ L =>
  ⟨fun h => PaperVII.base5 m n L h, fun h => PaperVII.base8 m n L h, fun h => ncrk_le_16_final L h,
    fun h => ncrk_le_20_final L h, fun h => ncrk_le_21_final L h, (thm12_2_final L).1, (thm12_2_final L).2.1,
    (thm12_2_final L).2.2⟩

/-- `M(r) ≤ H*_13(r)` over every infinite field, with no named input. -/
theorem ncrk_le_H13s_final [Infinite K] {m n : Type*} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) :
    ncrk L ≤ H13s (crk L) :=
  ncrk_le_H13s' h13Base'_holds L

/-- `M(r) ≤ H*_13(r)` for Paper III's `M(r)` (`Mmax`), with no named input. -/
theorem Mmax_le_H13s_final (r : ℕ) : Mmax r ≤ H13s r :=
  Mmax_le_H13s' (fun _ _ _ => h13Base'_holds) r

/-- **Theorem 1.2 (3), `M(r) ≤ H*_17(r)`**, over every infinite field, with no named input. -/
theorem ncrk_le_H17s_final [Infinite K] {m n : Type*} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) :
    ncrk L ≤ H17s (crk L) :=
  ncrk_le_H17s' h17Base'_holds L

/-- **Theorem 1.2 (3), `M(r) ≤ H*_17(r)`**, for Paper III's `M(r)` (`Mmax`), with no named input. -/
theorem Mmax_le_H17s_final (r : ℕ) : Mmax r ≤ H17s r :=
  Mmax_le_H17s' (fun _ _ _ => h17Base'_holds) r

end PaperVI
