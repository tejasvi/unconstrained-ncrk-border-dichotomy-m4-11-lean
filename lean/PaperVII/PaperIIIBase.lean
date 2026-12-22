/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.Statements
import PaperIII.FinalForms

/-!
# The base cases `M(5) ≤ 7` and `M(8) ≤ 13`, from the Paper III record

The vendored Paper III Lean record (namespace `PaperIII`) restates the TensorRanksII definitions of `crk` and
`ncrk` word for word, so the two pairs of definitions agree by `rfl` (`crk_eq_paperIII`, `ncrk_eq_paperIII`).
Over every infinite field, with no named input, that record proves `M(5) ≤ 7` (`ncrkBound_five_final`, Paper III,
Proposition 3.3), `M(8) ≤ 13` (`ncrkBound_eight_final`, Paper III, Proposition 3.5) and `crk ≤ ncrk`
(`crk_le_ncrk`). This module transfers them:

* `base5 : Base5 K` and `base8 : Base8 K` over every infinite field `K`;
* `crk_le_ncrk'`: `crk M ≤ ncrk M` over every field.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

variable {K : Type*} [Field K]

/-- The commutative rank of the Paper III record is the TensorRanksII one. -/
lemma crk_eq_paperIII {m n : Type*} [Fintype n] (L : Submodule K (Matrix m n K)) :
    PaperIII.crk L = crk L := rfl

/-- The minimal compression size of the Paper III record is the TensorRanksII one. -/
lemma ncrk_eq_paperIII {m n : Type*} [Fintype n] (L : Submodule K (Matrix m n K)) :
    PaperIII.ncrk L = ncrk L := rfl

/-- **`M(5) ≤ 7`** (Paper III, Proposition 3.3) over every infinite field. -/
theorem base5 [Infinite K] : Base5 K := by
  intro m n _ _ L h
  classical
  rw [← ncrk_eq_paperIII]
  exact PaperIII.ncrkBound_five_final m n L ((crk_eq_paperIII L).trans h)

/-- **`M(8) ≤ 13`** (Paper III, Proposition 3.5) over every infinite field. -/
theorem base8 [Infinite K] : Base8 K := by
  intro m n _ _ L h
  classical
  rw [← ncrk_eq_paperIII]
  exact PaperIII.ncrkBound_eight_final m n L ((crk_eq_paperIII L).trans h)

/-- `crk M ≤ ncrk M` over every field. -/
lemma crk_le_ncrk' {p q : Type} [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)) : crk M ≤ ncrk M := by
  classical
  rw [← crk_eq_paperIII, ← ncrk_eq_paperIII]
  exact PaperIII.crk_le_ncrk M

end PaperVII
