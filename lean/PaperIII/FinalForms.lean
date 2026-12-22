module

public import PaperIII.Alt3Class
public import PaperIII.TowerBounds

/-!
# Paper III, Sections 3–4, over every infinite field with no named input

With the classification `alt3Classification` proved over every infinite field, the base cases of
Theorem 1.2 (1), Lemma 3.4 and Theorem 1.2 (1)–(3) for matrix spaces hold over every infinite field with no
further input:

* `ncrkBound_four_final`, `ncrkBound_five_final`, `ncrkBound_eight_final`, `ncrkBound_twelve_final` —
  `M(4) ≤ 6`, `M(5) ≤ 7` (Proposition 3.3), `M(8) ≤ 13`, `M(12) ≤ 21` (Proposition 3.5);
* `lemma34_final` — Lemma 3.4;
* `ncrk_le_H12_final`, `ncrk_le_two_mul_sub_three_final` — Theorem 1.2 (1);
* `ncrk_log_bound_final` — Theorem 1.2 (2);
* `ncrk_superlog_final`, `ncrk_superlog_tower_final`, `defectK_div_log_tendsto_final`, `ncrk_logstar_final` —
  Theorem 1.2 (3).
-/

@[expose] public section

namespace PaperIII

open Filter

variable {K : Type*} [Field K] [Infinite K]

/-- **`M(4) ≤ 6`** over every infinite field. -/
theorem ncrkBound_four_final : NcrkBound K 4 6 := ncrkBound_four alt3Classification

/-- **Proposition 3.3 (`M(5) ≤ 7`)** over every infinite field. -/
theorem ncrkBound_five_final : NcrkBound K 5 7 := ncrkBound_five alt3Classification

/-- **Proposition 3.5, case `r = 8` (`M(8) ≤ 13`)** over every infinite field. -/
theorem ncrkBound_eight_final : NcrkBound K 8 13 := ncrkBound_eight alt3Classification ncrkBound_four_final

/-- **Proposition 3.5, case `r = 12` (`M(12) ≤ 21`)** over every infinite field. -/
theorem ncrkBound_twelve_final : NcrkBound K 12 21 :=
  ncrkBound_twelve alt3Classification ncrkBound_four_final

/-- **Lemma 3.4** over every infinite field: a matrix space with `6` columns, `crk = 4` and `ncrk = 6` has images
spanning at most `7` dimensions. -/
theorem lemma34_final {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) (hq : Fintype.card q = 6) (hc : crk X = 4) (hn : ncrk X = 6) :
    Module.finrank K (lcol (toLinSp X)) ≤ 7 :=
  lemma34 alt3Classification X hq hc hn

/-- **Theorem 1.2 (1)** for matrix spaces over every infinite field: `ncrk L ≤ H₁₂(crk L)`. -/
theorem ncrk_le_H12_final : ∀ r, NcrkBound K r (H12 r) := ncrk_le_H12_classif alt3Classification

/-- **Theorem 1.2 (1), `Δ(r) ≥ 3` for `r ≥ 7`**, for matrix spaces over every infinite field. -/
theorem ncrk_le_two_mul_sub_three_final {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (L : Submodule K (Matrix m n K)) (hL : 7 ≤ crk L) : ncrk L + 3 ≤ 2 * crk L :=
  ncrk_le_two_mul_sub_three_classif alt3Classification L hL

/-- **Theorem 1.2 (2)** for matrix spaces over every infinite field:
`ncrk L ≤ 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7}` for `r = crk L ≥ 1`. -/
theorem ncrk_log_bound_final {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) (hX : 1 ≤ crk X) :
    ncrk X + (Nat.log 2 (crk X) / 3 + 1 + if 7 ≤ crk X then 1 else 0) ≤ 2 * crk X :=
  ncrk_log_bound_classif alt3Classification X hX

/-- **Theorem 1.2 (3), main display**, for matrix spaces over every infinite field. -/
theorem ncrk_superlog_final (κ : ℕ) (hκ : 1 ≤ κ) {p q : Type} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (X : Submodule K (Matrix p q K)) (hX : Rseq κ ≤ crk X) :
    cK κ * ∏ j ∈ Finset.range κ, ilog (j + 1) (crk X : ℝ) ≤ ((2 * crk X - ncrk X : ℕ) : ℝ) :=
  ncrk_superlog ncrkBound_four_final ncrkBound_five_final ncrkBound_eight_final ncrkBound_twelve_final
    κ hκ X hX

/-- **Theorem 1.2 (3), every `r ≥ T_{κ+4}`**, for matrix spaces over every infinite field. -/
theorem ncrk_superlog_tower_final (κ : ℕ) (hκ : 1 ≤ κ) {p q : Type} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K)) (hX : tower (κ + 4) ≤ crk X) :
    cK κ * ∏ j ∈ Finset.range κ, ilog (j + 1) (crk X : ℝ) ≤ ((2 * crk X - ncrk X : ℕ) : ℝ) :=
  ncrk_superlog_tower alt3Classification κ hκ X hX

/-- **Theorem 1.2 (3), `Δ(r)/log r → ∞`**, for the least defect of matrix spaces over every infinite field. -/
theorem defectK_div_log_tendsto_final :
    Tendsto (fun r : ℕ => (defectK K r : ℝ) / Real.log r) atTop atTop :=
  defectK_div_log_tendsto alt3Classification

/-- **Theorem 1.2 (3), the bound through `log₂*`**, for matrix spaces over every infinite field. -/
theorem ncrk_logstar_final {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) (hX : tower 5 < crk X) :
    6 ≤ logstar (crk X) ∧
    (1 / 3 / 48 ^ (logstar (crk X) - 6) : ℝ) *
        ∏ j ∈ Finset.range (logstar (crk X) - 5), ilog (j + 1) (crk X : ℝ) ≤
      ((2 * crk X - ncrk X : ℕ) : ℝ) ∧
    ∀ j, 1 ≤ j → j ≤ logstar (crk X) - 5 → (1365 : ℝ) < ilog j (crk X : ℝ) / 48 :=
  ncrk_logstar alt3Classification X hX

end PaperIII

end
