module

public import PaperIII.Defs
public import PaperIII.H12

/-!
# Theorem 1.2 (1): `ncrk(L) ≤ H₁₂(crk L)` and `Δ(r) ≥ 3` for `r ≥ 7`

The induction of the paper ("Induction via Lemma 3.1 (2) and Propositions 3.3–3.5 proves
`M(r) ≤ H₁₂(r)`"), over a fixed field `K` and all finite index types.

* `NcrkBound K r b` — every matrix space over `K` of commutative rank `r` has `ncrk ≤ b`.
* `BlockStep K` — Lemma 3.1 (2) after a normal form: every space `L` with `crk L ≥ 1` has a space `L'`
  (a block `Q(L)` or `R(L)`) with `crk L' ≤ ⌊crk L / 2⌋` and `ncrk L ≤ crk L + ncrk L'`. (From
  `crk Q + crk R ≤ r` and `ncrk L ≤ r + min(ncrk Q, ncrk R)`. Over an infinite field `BlockStep K` is
  proved in `NormalForm.lean` (`blockStep`).)
* `ncrk_le_H12_of` — from `BlockStep K` and the base cases `r = 4, 5, 8, 12` (`r = 4`: the earlier
  paper; `r = 5`: Proposition 3.3; `r = 8, 12`: Proposition 3.5), `ncrk L ≤ H₁₂(crk L)` for all `L`.
* `ncrk_le_two_mul_sub_three_of` — hence `ncrk L ≤ 2 crk L − 3` whenever `crk L ≥ 7`.
-/

@[expose] public section

namespace PaperIII

open Module
open scoped Matrix

variable (K : Type*) [Field K]

/-- Every matrix space over `K` of commutative rank `r` has `ncrk ≤ b`. -/
def NcrkBound (r b : ℕ) : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (L : Submodule K (Matrix m n K)), crk L = r → ncrk L ≤ b

/-- Lemma 3.1 (2), in the form used by the induction. -/
def BlockStep : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (L : Submodule K (Matrix m n K)), 1 ≤ crk L →
    ∃ (m' n' : Type) (_ : Fintype m') (_ : Fintype n') (_ : DecidableEq m') (_ : DecidableEq n')
      (L' : Submodule K (Matrix m' n' K)), crk L' ≤ crk L / 2 ∧ ncrk L ≤ crk L + ncrk L'

variable {K}

/-- A space of commutative rank `0` has `ncrk = 0`. -/
theorem ncrk_eq_zero_of_crk_eq_zero {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (L : Submodule K (Matrix m n K)) (h : crk L = 0) : ncrk L = 0 := by
  have hL : ∀ A ∈ L, ∀ u : n → K, A *ᵥ u = 0 := by
    intro A hA u
    have h0 : finrank K (LinearMap.range A.mulVecLin) = 0 := by
      have := rank_le_crk L hA
      rw [h] at this
      exact Nat.eq_zero_of_le_zero this
    have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hmem := LinearMap.mem_range_self A.mulVecLin u
    rw [hbot, Matrix.mulVecLin_apply] at hmem
    exact (Submodule.mem_bot K).mp hmem
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨⊤, ⊥, fun A hA u _ => ?_, ?_⟩)
  · rw [hL A hA u]; exact Submodule.zero_mem _
  · simp [finrank_top]

/-- **Theorem 1.2 (1), upper bound:** `ncrk L ≤ H₁₂(crk L)`. -/
theorem ncrk_le_H12_of (hstep : BlockStep K) (h4 : NcrkBound K 4 6) (h5 : NcrkBound K 5 7)
    (h8 : NcrkBound K 8 13) (h12 : NcrkBound K 12 21) : ∀ r, NcrkBound K r (H12 r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro m n _ _ _ _ L hL
    by_cases hr0 : r = 0
    · subst hr0; rw [ncrk_eq_zero_of_crk_eq_zero L hL]; exact Nat.zero_le _
    by_cases hr4 : r = 4
    · subst hr4; rw [H12_four]; exact h4 m n L hL
    by_cases hr5 : r = 5
    · subst hr5; rw [H12_five]; exact h5 m n L hL
    by_cases hr8 : r = 8
    · subst hr8; rw [H12_eight]; exact h8 m n L hL
    by_cases hr12 : r = 12
    · subst hr12; rw [H12_twelve]; exact h12 m n L hL
    obtain ⟨m', n', _, _, _, _, L', hcrk, hncrk⟩ := hstep m n L (by omega)
    rw [hL] at hcrk hncrk
    have h1 := ih (crk L') (by omega) m' n' L' rfl
    have h2 := H12_strictMono.monotone hcrk
    rw [H12_rec hr0 hr4 hr5 hr8 hr12]
    omega

/-- **Theorem 1.2 (1), `Δ(r) ≥ 3` for `r ≥ 7`:** `ncrk L ≤ 2 crk L − 3`. -/
theorem ncrk_le_two_mul_sub_three_of (hstep : BlockStep K) (h4 : NcrkBound K 4 6)
    (h5 : NcrkBound K 5 7) (h8 : NcrkBound K 8 13) (h12 : NcrkBound K 12 21) {m n : Type}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (L : Submodule K (Matrix m n K))
    (hL : 7 ≤ crk L) : ncrk L + 3 ≤ 2 * crk L := by
  have h1 := ncrk_le_H12_of hstep h4 h5 h8 h12 (crk L) m n L rfl
  have h2 := H12_add_three_le (crk L) hL
  omega

end PaperIII

end
