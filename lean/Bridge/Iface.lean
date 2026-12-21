import MLNC.Spec9
import PaperIV.Thm13PR

/-!
# Bridge: Paper III's Theorem 1.3 in the encoding of the Paper IV formalization

The Paper IV formalization takes [Tom26c, Theorem 1.3(1)–(2)] as the named hypothesis
`PaperIV.PaperIII_Thm13`. This bridge derives it from `MLNC.thm_cr_one` and `MLNC.thm_pr_ub`, for `F a b : Type`.
Two steps: an `𝓜_d`-matrix of polynomials is encoded by its coefficient array with the same `CR`, `MRk` and no
larger partition rank (`stmt_encode`), and `M(r)` of the MLNC library is at most `M(r)` of Paper IV
(`stmt_mmax_le`), so that `δ_M` of the MLNC library is at least the Paper IV one.
-/

namespace MLNCBridge

/-- Encoding of an `𝓜_d`-matrix of polynomials by its coefficient array `A` (`A x y j` = coefficient of
`∏_i x_{i, j_i}` in `M x y`): same commutative rank, same max-rank, and a partition-rank decomposition of `M` with
`PR(A)` terms. -/
def stmt_encode : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) (n : Fin d → ℕ) (a b : Type) [Fintype a]
    [Fintype b] [DecidableEq a] [DecidableEq b] (M : Matrix a b (MvPolynomial (PaperIV.Var n) F)),
    PaperIV.IsMdMatrix M → ∃ A : MLNC.MdMatrix F n a b,
      PaperIV.CR M = MLNC.commRank A ∧ PaperIV.MRk M = MLNC.maxRank A ∧
        PaperIV.HasPRDecomp M (MLNC.partitionRank A)

/-- `M(r)` of the MLNC library (all fields `K : Type`, `ncrk` over `K̄`) is at most `M(r)` of Paper IV
(algebraically closed `K : Type`). -/
def stmt_mmax_le : Prop :=
  ∀ r : ℕ, MLNC.Mmax r ≤ PaperIV.Mmax r

end MLNCBridge
