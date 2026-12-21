import MLNC.Spec
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Lean statements: Theorem 1.1(2), the supremum of `PR_F(M)/CR(M)`
-/

namespace MLNC

/-- The upper bound `PR_F(M) ≤ 2^d CR(M)` for `ℳ_d`-matrices over an infinite field `F` ([MZ26, Lemma 5.6]), a named
premise. -/
def H_MZ26_ub (F : Type) [Field F] : Prop :=
  ∀ (d : ℕ) (n : Fin d → ℕ) (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : MdMatrix F n α β), partitionRank M ≤ 2 ^ d * commRank M

/-- The set of ratios `PR_F(M)/CR(M)` over nonzero `ℳ_d`-matrices over `F` (all formats; row and column index types
`Fin a`, `Fin b`). -/
def ratioSet (F : Type) [Field F] (d : ℕ) : Set ℝ :=
  {x | ∃ (n : Fin d → ℕ) (a b : ℕ) (M : MdMatrix F n (Fin a) (Fin b)), M ≠ 0 ∧
    x = (partitionRank M : ℝ) / (commRank M : ℝ)}

/-- **Theorem 1.1(2)**, the supremum: for every field `F` and `d ≥ 1`, the ratios `PR_F(M)/CR(M)` of nonzero
`ℳ_d`-matrices come arbitrarily close to `2^d` (so the supremum is at least `2^d`); and over an infinite field, given
the upper bound of [MZ26, Lemma 5.6], the supremum equals `2^d`. -/
def stmt_thm_tight_sup : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ), 1 ≤ d →
    (∀ ε : ℝ, 0 < ε → ∃ x ∈ ratioSet F d, (2 : ℝ) ^ d - ε < x) ∧
    (Infinite F → H_MZ26_ub F → sSup (ratioSet F d) = (2 : ℝ) ^ d)

end MLNC
