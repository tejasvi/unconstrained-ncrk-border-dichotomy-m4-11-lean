import MLNC.PrIface

/-!
# Theorem 1.3(2) from the four steps
-/

namespace MLNC
namespace PrUb

/-- **Theorem 1.3(2)**, assembled from the normal form, the bordered-determinant identity, the decomposition and the
counting step. -/
theorem thm_pr_ub_of (hred : stmt_reduce) (hshift : stmt_shift_identity) (hdec : stmt_decomp)
    (hacc : stmt_account) : stmt_thm_pr_ub := by
  intro F _ d n α β _ _ _ _ M _ hF
  obtain ⟨c, b, M', p, hp, hcr, hpr⟩ := hred F d n α β M hF
  have hid := hshift F d n (commRank M) c b M' p hcr.le hp
  have hD := hdec F d n (commRank M) c b M' p hp hid
  obtain ⟨h2', h3'⟩ := hacc F d n (commRank M) c b M' p hD
  exact ⟨fun hd => hpr.trans (h2' hd), fun hd => hpr.trans (h3' hd)⟩

/-- The decomposition step from its polynomial form. -/
theorem decomp_of (h1 : stmt_poly_decomp) (h2 : stmt_decomp_of_poly) : stmt_decomp :=
  fun F _ d n r c b M p hp hid => h2 F d n r c b M p (h1 F d n r c b M p hp hid)

end PrUb
end MLNC
