import MLNC.Spec3
import MLNC.Spec8

/-!
# Lean statements: Theorem 1.3(2), the multilinear partition-rank upper bound

`M(r) = max_{crk(L) = r} ncrk(L)`, the maximum taken over all fields and matrix formats (Theorem 1.2), and the defect
`δ_M(r) = 2r − max_{x, y ≥ 0, x + y ≤ r} (min(r, M(x)) + min(r, M(y)))` of Theorem 1.3(2).
-/

namespace MLNC

/-- `M(r) := max_{crk(L) = r} ncrk(L)` over all fields `K` and matrix formats, where `L = span{A_j}` is the matrix space
of a linear matrix `∑_j x_{1,j} A_j` (an `ℳ_1`-matrix), `crk(L) = CR` and `ncrk(L) = ncrk_{K̄}(L)`. -/
noncomputable def Mmax (r : ℕ) : ℕ :=
  sSup {s | ∃ (K : Type) (_ : Field K) (n : Fin 1 → ℕ) (c b : ℕ) (L : MdMatrix K n (Fin c) (Fin b)),
    commRank L = r ∧ s = ncrkOver (AlgebraicClosure K) (Set.range (coeffMats L))}

/-- `δ_M(r) := 2r − max_{x, y ≥ 0, x + y ≤ r} (min(r, M(x)) + min(r, M(y)))`. -/
noncomputable def deltaM (r : ℕ) : ℕ :=
  2 * r - ((Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun xy => xy.1 + xy.2 ≤ r)).sup
    (fun xy => min r (Mmax xy.1) + min r (Mmax xy.2))

/-- **Theorem 1.3(2)** (`thm:multilinear-ub`), the partition-rank bound: let `M` be an `ℳ_d`-matrix over `F` with
`r := CR(M) ≥ 2`, and suppose that `F` is infinite or that `MRk_F(M) = CR(M)` (the paper's finite-field hypothesis).
Then `PR_F(M) ≤ 4r − δ_M(r)` for `d = 2` and `PR_F(M) ≤ 2^d r − d δ_M(r)` for `d ≥ 3`. -/
def stmt_thm_pr_ub : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) (α β : Type) [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (M : MdMatrix F n α β), 2 ≤ commRank M → (Infinite F ∨ maxRank M = commRank M) →
      (d = 2 → partitionRank M ≤ 4 * commRank M - deltaM (commRank M)) ∧
      (3 ≤ d → partitionRank M ≤ 2 ^ d * commRank M - d * deltaM (commRank M))

/-- **Theorem 1.3(2)**, first lower bound on the defect: `δ_M(r) ≥ max(2, s_2(r))` for every `r ≥ 2`, where `s_2(r)`
is the binary digit sum of `r`. -/
def stmt_deltaM_lb : Prop :=
  ∀ r : ℕ, 2 ≤ r → max 2 (Nat.digits 2 r).sum ≤ deltaM r

/-- The upper bound `PR_F(M) ≤ 2^d CR(M)` of [MZ26, Lemma 5.6] (the named premise `H_MZ26_ub` of Theorem 1.1(2))
holds over every infinite field; it follows from Theorem 1.3. -/
def stmt_mz26_ub : Prop :=
  ∀ (F : Type) [Field F] [Infinite F], H_MZ26_ub F

/-- **Theorem 1.1(2)**, the supremum over an infinite field: for every infinite field `F` and `d ≥ 1`, the supremum
of `PR_F(M)/CR(M)` over nonzero `ℳ_d`-matrices is `2^d`. -/
def stmt_thm_sup_eq : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (d : ℕ), 1 ≤ d → sSup (ratioSet F d) = (2 : ℝ) ^ d

end MLNC
