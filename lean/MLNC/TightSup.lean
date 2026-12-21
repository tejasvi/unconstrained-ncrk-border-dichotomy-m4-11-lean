import MLNC.Spec3

/-!
# Theorem 1.1(2), the supremum of `PR_F(M)/CR(M)`, relative to the rank values

* Partition rank and commutative rank are invariant under reindexing rows and columns by equivalences.
* `M_{p,d}` (reindexed to `Fin a × Fin b`) is nonzero, and by the rank values of Theorem 1.1(2) its ratio is
  `(C(2p+1, p)/C(2p, p))^d = (2 − 1/(p+1))^d ≥ 2^d (1 − d/(2(p+1)))` (Bernoulli), which exceeds `2^d − ε` for large
  `p`.
* Over an infinite field, `PR_F(M) ≤ 2^d CR(M)` ([MZ26, Lemma 5.6]) bounds every ratio by `2^d` (if `CR(M) = 0`
  the ratio is `0` in Lean's convention), so the supremum is `2^d`.
-/

set_option linter.unusedSectionVars false

namespace MLNC

open Matrix Finset
open scoped BigOperators

namespace Sup

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} {α β α' β' : Type} [Fintype α] [Fintype β]
  [Fintype α'] [Fintype β']

/-- Reindexing the rows and columns of an `ℳ_d`-matrix. -/
def reidx (M : MdMatrix F n α β) (eα : α ≃ α') (eβ : β ≃ β') : MdMatrix F n α' β' :=
  fun a b j => M (eα.symm a) (eβ.symm b) j

theorem isPR1_reidx {P : MdMatrix F n α β} (h : IsPR1 P) (eα : α ≃ α') (eβ : β ≃ β') :
    IsPR1 (reidx P eα eβ) := by
  obtain ⟨S, u, v, huv⟩ := h
  exact ⟨S, fun a => u (eα.symm a), fun b => v (eβ.symm b), fun a b j => huv _ _ _⟩

theorem reidx_sum {R : ℕ} (P : Fin R → MdMatrix F n α β) (eα : α ≃ α') (eβ : β ≃ β') :
    reidx (∑ l, P l) eα eβ = ∑ l, reidx (P l) eα eβ := by
  funext a b j
  simp only [reidx, Finset.sum_apply]

theorem reidx_reidx (M : MdMatrix F n α β) (eα : α ≃ α') (eβ : β ≃ β') :
    reidx (reidx M eα eβ) eα.symm eβ.symm = M := by
  funext a b j
  simp [reidx]

theorem partitionRank_reidx (M : MdMatrix F n α β) (eα : α ≃ α') (eβ : β ≃ β') :
    partitionRank (reidx M eα eβ) = partitionRank M := by
  unfold partitionRank
  congr 1
  ext R
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, hP, hM⟩
    refine ⟨fun l => reidx (P l) eα.symm eβ.symm, fun l => isPR1_reidx (hP l) _ _, ?_⟩
    rw [← reidx_sum, ← hM, reidx_reidx]
  · rintro ⟨P, hP, hM⟩
    exact ⟨fun l => reidx (P l) eα eβ, fun l => isPR1_reidx (hP l) _ _, by rw [← reidx_sum, ← hM]⟩

theorem commRank_reidx (M : MdMatrix F n α β) (eα : α ≃ α') (eβ : β ≃ β') :
    commRank (reidx M eα eβ) = commRank M := by
  unfold commRank
  have e : generic (reidx M eα eβ) = (generic M).submatrix eα.symm eβ.symm := rfl
  rw [e, Matrix.rank_submatrix]

/-- `M_{p,d} ≠ 0`. -/
theorem kronX_ne_zero (p d : ℕ) : kronX F p d ≠ 0 := by
  intro h
  let v : Fin (2 * p + 1) := ⟨p, by omega⟩
  let S0 : {S : Finset (Fin (2 * p + 1)) // S.card = p} := ⟨Iio v, by rw [Fin.card_Iio]⟩
  have hvS : v ∉ S0.1 := by simp [S0]
  let T0 : {T : Finset (Fin (2 * p + 1)) // T.card = p + 1} :=
    ⟨insert v S0.1, by rw [Finset.card_insert_of_notMem hvS, S0.2]⟩
  have h1 := congrFun (congrFun (congrFun h (fun _ => T0)) (fun _ => S0)) (fun _ => v)
  simp only [kronX, Pi.zero_apply] at h1
  have hw : wedgeCoef p v T0 S0 = (-1) ^ (S0.1.filter (· < v)).card := by
    unfold wedgeCoef
    exact ite_eq_left ⟨hvS, rfl⟩
  rw [hw] at h1
  rw [Finset.prod_const] at h1
  have hne : (((-1 : ℤ) ^ (S0.1.filter (· < v)).card : ℤ) : F) ≠ 0 := by
    rcases neg_one_pow_eq_or ℤ (S0.1.filter (· < v)).card with h2 | h2
    · rw [h2]
      simp
    · rw [h2]
      simp
  exact pow_ne_zero _ hne h1

/-- `(C(2p+1, p)/C(2p, p))^d > 2^d − ε` for some `p ≥ 1`. -/
theorem ratio_close (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 1 ≤ p ∧ (2 : ℝ) ^ d - ε < ((Nat.choose (2 * p + 1) p : ℝ) / Nat.choose (2 * p) p) ^ d := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ d * d / ε)
  refine ⟨N + 1, by omega, ?_⟩
  set p := N + 1 with hp
  have hid : (Nat.choose (2 * p) p : ℝ) * (2 * p + 1) = Nat.choose (2 * p + 1) p * (p + 1) := by
    have := Nat.choose_mul_succ_eq (2 * p) p
    rw [show 2 * p + 1 - p = p + 1 by omega] at this
    exact_mod_cast this
  have hC0 : (0 : ℝ) < Nat.choose (2 * p) p := by exact_mod_cast Nat.choose_pos (by omega)
  have hp0 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hratio : (Nat.choose (2 * p + 1) p : ℝ) / Nat.choose (2 * p) p = 2 * (1 + (-(1 / (2 * ((p : ℝ) + 1))))) := by
    rw [div_eq_iff hC0.ne']
    field_simp
    nlinarith [hid]
  rw [hratio, mul_pow]
  have hb := one_add_mul_le_pow (a := -(1 / (2 * ((p : ℝ) + 1)))) (by
    have : (0 : ℝ) ≤ 1 / (2 * ((p : ℝ) + 1)) := by positivity
    have : 1 / (2 * ((p : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith) d
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have hkey : (2 : ℝ) ^ d * d / (2 * ((p : ℝ) + 1)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hNp : (N : ℝ) < 2 * ((p : ℝ) + 1) := by
      have : (p : ℝ) = N + 1 := by rw [hp]; push_cast; ring
      rw [this]
      linarith
    have h3 : (2 : ℝ) ^ d * d < N * ε := by
      rw [div_lt_iff₀ hε] at hN
      linarith
    nlinarith
  have hexp : (2 : ℝ) ^ d * (1 + d * (-(1 / (2 * ((p : ℝ) + 1))))) = 2 ^ d - 2 ^ d * d / (2 * ((p : ℝ) + 1)) := by
    field_simp
    ring
  calc (2 : ℝ) ^ d - ε < 2 ^ d - 2 ^ d * d / (2 * ((p : ℝ) + 1)) := by linarith
    _ = 2 ^ d * (1 + d * (-(1 / (2 * ((p : ℝ) + 1))))) := hexp.symm
    _ ≤ 2 ^ d * (1 + (-(1 / (2 * ((p : ℝ) + 1))))) ^ d := mul_le_mul_of_nonneg_left hb h2d.le

end Sup

open Sup

/-- **Theorem 1.1(2)**, the supremum, relative to the rank values of Theorem 1.1(2). -/
theorem thm_tight_sup_of (h2 : stmt_thm_tight_ranks) : stmt_thm_tight_sup := by
  intro F _ d hd
  have hpart1 : ∀ ε : ℝ, 0 < ε → ∃ x ∈ ratioSet F d, (2 : ℝ) ^ d - ε < x := by
    intro ε hε
    obtain ⟨p, hp, hlt⟩ := ratio_close d hε
    let eR := Fintype.equivFin (Fin d → {T : Finset (Fin (2 * p + 1)) // T.card = p + 1})
    let eC := Fintype.equivFin (Fin d → {S : Finset (Fin (2 * p + 1)) // S.card = p})
    let M' := reidx (kronX F p d) eR eC
    obtain ⟨-, hCR, hPR⟩ := h2 F p d hp hd
    refine ⟨(partitionRank M' : ℝ) / (commRank M' : ℝ), ⟨fun _ => 2 * p + 1, _, _, M', ?_, rfl⟩, ?_⟩
    · intro h0
      apply kronX_ne_zero (F := F) p d
      have := reidx_reidx (kronX F p d) eR eC
      rw [← this]
      show reidx M' eR.symm eC.symm = 0
      rw [h0]
      rfl
    · rw [partitionRank_reidx, commRank_reidx, hPR, hCR]
      push_cast
      rw [← div_pow]
      exact hlt
  refine ⟨hpart1, fun _ hub => ?_⟩
  have hupper : ∀ x ∈ ratioSet F d, x ≤ (2 : ℝ) ^ d := by
    rintro x ⟨n, a, b, M, -, rfl⟩
    have h := hub d n (Fin a) (Fin b) M
    by_cases hc : commRank M = 0
    · rw [hc, Nat.cast_zero, div_zero]
      positivity
    · have hc' : (0 : ℝ) < commRank M := by exact_mod_cast Nat.pos_of_ne_zero hc
      rw [div_le_iff₀ hc']
      exact_mod_cast h
  obtain ⟨x0, hx0, -⟩ := hpart1 1 one_pos
  have hne : (ratioSet F d).Nonempty := ⟨x0, hx0⟩
  have hbdd : BddAbove (ratioSet F d) := ⟨_, hupper⟩
  refine le_antisymm (csSup_le hne hupper) (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨x, hx, hlt⟩ := hpart1 ε hε
  have := le_csSup hbdd hx
  linarith

end MLNC
