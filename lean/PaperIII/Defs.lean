module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Commutative rank, compressions and minimal compression size

The definitions of the companion formalization of `ncrk(L) ≤ 2r − s₂(r)` (namespace `TensorRanksII`),
restated verbatim in the namespace `PaperIII` so that this development is standalone.

* `crk L` — the commutative rank: the largest rank of a matrix in `L` (over an infinite field this is
  the generic rank; the paper's `crk(L)` over `F̄`).
* `IsCompression L U Y` — `A(U) ⊆ Y` for all `A ∈ L`; a `(p, q)`-compression with `p = dim Y`,
  `q = codim U` (the paper's `W = Y^⊥ ⊆ (K^m)^∨`, `codim W = dim Y`).
* `ncrk L` — the minimal compression size `p + q`.
-/

@[expose] public section

namespace PaperIII

open scoped Matrix
open Module

variable {K : Type*} [Field K] {m n : Type*} [Fintype n]

/-- commutative rank: max rank in L -/
noncomputable def crk (L : Submodule K (Matrix m n K)) : ℕ :=
  sSup ((fun A : Matrix m n K => A.rank) '' (L : Set (Matrix m n K)))

/-- (p,q)-compression as (U ≤ K^n, Y ≤ K^m) with A(U) ⊆ Y for all A ∈ L; p = dim Y, q = codim U -/
def IsCompression (L : Submodule K (Matrix m n K)) (U : Submodule K (n → K)) (Y : Submodule K (m → K)) :
    Prop :=
  ∀ A ∈ L, ∀ u ∈ U, A *ᵥ u ∈ Y

/-- minimal compression size -/
noncomputable def ncrk (L : Submodule K (Matrix m n K)) : ℕ :=
  sInf {k | ∃ U Y, IsCompression L U Y ∧ finrank K Y + (Fintype.card n - finrank K U) = k}

/-- Every matrix of `L` has rank at most `crk L`. -/
theorem rank_le_crk (L : Submodule K (Matrix m n K)) {A : Matrix m n K} (hA : A ∈ L) :
    A.rank ≤ crk L := by
  refine le_csSup ⟨Fintype.card n, ?_⟩ ⟨A, hA, rfl⟩
  rintro _ ⟨B, -, rfl⟩
  exact B.rank_le_card_width

end PaperIII

end
