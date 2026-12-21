import MLNC.Blowup
import MLNC.Toeplitz
import MLNC.TightRanks
import MLNC.TightSup
import MLNC.FieldInv
import MLNC.HigherId
import MLNC.HigherId2
import MLNC.CrOne
import MLNC.Alt3Syz
import MLNC.Dim3Exact
import MLNC.Popcount
import MLNC.PopcountF
import MLNC.PrUbMain
import MLNC.PrReduce
import MLNC.PrShift
import MLNC.PrPoly
import MLNC.PrConv
import MLNC.PrAccount
import MLNC.PrCons

/-!
# Assembly of the formalized results

Theorem 1.1(2) (rank values and supremum clause) from Theorem 1.1(1) and (3); the bound `ncrk(L) ≤ 2r − s_2(r)` over
an arbitrary field from its infinite-field form; Theorem 1.3(2) from its four steps; the upper bound of [MZ26,
Lemma 5.6] over infinite fields from Theorem 1.3; and the supremum `2^d` over infinite fields.
-/

namespace MLNC

/-- **Theorem 1.1(2)**, the rank values of `M_{p,d}`. -/
theorem thm_tight_ranks : stmt_thm_tight_ranks := thm_tight_ranks_of thm_blowup thm_toeplitz

/-- **Theorem 1.1(2)**, the supremum clause (the equality over infinite fields given [MZ26, Lemma 5.6]). -/
theorem thm_tight_sup : stmt_thm_tight_sup := thm_tight_sup_of thm_tight_ranks

/-- The bound `ncrk(L) ≤ 2r − s_2(r)` over an arbitrary field. -/
theorem ncrk_popcount : stmt_ncrk_popcount := ncrk_popcount_of ncrk_popcount_inf

/-- **Theorem 1.3(2)**, the partition-rank bound `PR_F(M) ≤ 4r − δ_M(r)` (`d = 2`), `≤ 2^d r − d δ_M(r)` (`d ≥ 3`). -/
theorem thm_pr_ub : stmt_thm_pr_ub :=
  PrUb.thm_pr_ub_of PrUb.reduce PrUb.shift_identity (PrUb.decomp_of PrUb.poly_decomp PrUb.decomp_of_poly)
    PrUb.account

/-- **Theorem 1.3(2)**, `δ_M(r) ≥ max(2, s_2(r))` for `r ≥ 2`. -/
theorem deltaM_lb : stmt_deltaM_lb := PrUb.deltaM_lb

/-- The upper bound `PR_F(M) ≤ 2^d CR(M)` of [MZ26, Lemma 5.6] over every infinite field. -/
theorem mz26_ub : stmt_mz26_ub := PrUb.mz26_ub_of thm_pr_ub

/-- **Theorem 1.1(2)**, the supremum over an infinite field: `sup PR_F(M)/CR(M) = 2^d`. -/
theorem thm_sup_eq : stmt_thm_sup_eq := PrUb.sup_eq_of thm_tight_sup mz26_ub

end MLNC
