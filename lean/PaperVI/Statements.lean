/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.H13

/-!
# Paper VI: formal statements

Claims of Paper VI as `Prop`s, over a field `K`. For every infinite `K`: `SpanDichotomy`,
`SpanDichotomyUnique`, `SpanDichotomyUniqueRow` and `SpanShapes` are proved in `PaperVI.Span`
(`*_holds`); `NcrkLe17` is proved from `Base5` in `PaperVI.M11Upper` (`ncrkLe17_of_base5`). `Base5` stays a named
hypothesis.
Throughout, `crk` and `ncrk` are the TensorRanksII definitions and `dQ`, `dQrow` the column-space and
row-space dimensions of `PaperIV.Rig4Dual`.

* `HasComp Q p q`: `Q` admits a `(p, q)`-compression, i.e. subspaces `U ⊆ K^n` of codimension `q` and
  `Y ⊆ K^m` of dimension `p` with `X(U) ⊆ Y` for all `X ∈ Q`. This is the convention of Paper III `main.tex`, line 80:
  a codimension-`p` subspace of `(K^m)^∨` annihilating `X(U)` is the same as such a `Y = W^⊥`.
* `SpanDichotomy K` (**Theorem 1.1(1)**): `crk Q = 5`, `ncrk Q = 7` ⇒ `d_Q ≤ 9`, or `Q` has a
  `(6, 1)`-compression, or `Q` has a `(3, 4)`-compression.
* `SpanDichotomyUnique K` (**Theorem 1.1(1), "in particular"**): if moreover `Q` has no `(p, q)`-compression with
  `p + q = 7` and `p ≥ 1`, then `d_Q ≤ 9`.
* `SpanDichotomyUniqueRow K` (**Theorem 1.1(1), transposed**): if `R` has no `(p, q)`-compression with
  `p + q = 7` and `q ≥ 1`, then `d_R^row ≤ 9`.
* `SpanShapes K` (**proof of Theorem 1.1(1), note lines 35–41**, used by the proof of Theorem 1.1(2) at note lines 80, 82, 84): a
  `(p, q)`-compression with `p + q = 7` has shape `(0, 7)`, `(6, 1)` or `(3, 4)`, or else `d_Q ≤ 7`.
* `NcrkLe17 K` (**Theorem 1.1(2), upper bound**): `crk L = 11 ⇒ ncrk L ≤ 17`.
* `Base5 K`: `crk L = 5 ⇒ ncrk L ≤ 7` (Paper III, Proposition 3.3; a named hypothesis of the proof of
  `NcrkLe17`, which uses `M(5) = 7`).

Not stated here (not formalized):
* (the lower bound `M(11) ≥ 17`, note line 58, and the exact value `M(11) = 17` given `M(5) ≤ 7`, are proved later,
  in `PaperVI.Lower`, over infinite fields);
* the slice-rank corollary `SR_F(T) ≤ H*_13(r)` (note line 54);
* the positive density of `⋃_k [11·2^k, 12·2^k)` (note line 54);
* the transfer to an arbitrary (in particular finite) field `F` via Paper III Lemma 2.1: everything here is over
  the field `K` itself (stronger than over `F̄` when `K` is infinite but not closed);
* the explicit corollaries `M(22) ≤ 39`, `M(23) ≤ 40` (note line 54; they follow from `ncrk_le_H13s'` and
  `H13s_values_1_25`).

Field caveat: the `Prop`s are defined for every field but match the source only for infinite `K` (for finite
`K`, `crk` is a maximum over `K`-points). For an infinite non-closed `K`, discharging `Base5 K` from Paper III
Proposition 3.3 (stated over `F̄`) also needs Paper III Lemma 2.1 (field invariance of `ncrk`).
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

variable {K : Type*} [Field K]

/-- `Q` admits a `(p, q)`-compression: `X(U) ⊆ Y` for all `X ∈ Q`, with `dim Y = p` and `codim U = q`. -/
def HasComp {m n : Type*} [Fintype n] (Q : Submodule K (Matrix m n K)) (p q : ℕ) : Prop :=
  ∃ (U : Submodule K (n → K)) (Y : Submodule K (m → K)), IsCompression Q U Y ∧ finrank K Y = p ∧
    Fintype.card n - finrank K U = q

/-- **Theorem 1.1(1)** over `K`. -/
def SpanDichotomy (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Q : Submodule K (Matrix m n K)), crk Q = 5 → ncrk Q = 7 →
      dQ Q ≤ 9 ∨ HasComp Q 6 1 ∨ HasComp Q 3 4

/-- **Theorem 1.1(1), "in particular"** over `K`. -/
def SpanDichotomyUnique (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Q : Submodule K (Matrix m n K)), crk Q = 5 → ncrk Q = 7 →
      (∀ p q, 1 ≤ p → p + q = 7 → ¬ HasComp Q p q) → dQ Q ≤ 9

/-- **Theorem 1.1(1), transposed form** over `K`. -/
def SpanDichotomyUniqueRow (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (R : Submodule K (Matrix m n K)), crk R = 5 → ncrk R = 7 →
      (∀ p q, 1 ≤ q → p + q = 7 → ¬ HasComp R p q) → dQrow R ≤ 9

/-- **Shapes of size-7 compressions** (proof of Theorem 1.1(1), note lines 35–41) over `K`. -/
def SpanShapes (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Q : Submodule K (Matrix m n K)), crk Q = 5 → ncrk Q = 7 →
      ∀ p q, p + q = 7 → HasComp Q p q →
        (p = 0 ∧ q = 7) ∨ (p = 6 ∧ q = 1) ∨ (p = 3 ∧ q = 4) ∨ dQ Q ≤ 7

/-- **Theorem 1.1(2), upper bound** over `K`: `M(11) ≤ 17`. -/
def NcrkLe17 (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)), crk L = 11 → ncrk L ≤ 17

/-- `M(5) ≤ 7` over `K` (Paper III, Proposition 3.3). -/
def Base5 (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)), crk L = 5 → ncrk L ≤ 7

end PaperVI
