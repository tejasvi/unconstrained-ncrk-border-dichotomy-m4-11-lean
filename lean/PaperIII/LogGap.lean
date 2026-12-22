module

public import PaperIII.NormalForm
public import PaperIII.Lemma41Three
public import PaperIII.Thm12Two

/-!
# Theorem 1.2 (2) for matrix spaces

Over an infinite field `K`, for all matrix spaces over `K`:

* `spaceBound_step` — the first assertion of Theorem 1.2 (2): if `D ≥ 1` and every space with
  `crk ≥ r₀` has `ncrk ≤ 2 crk − D`, then every space with `crk ≥ R_next(D, r₀)` has `ncrk ≤ 2 crk − D − 1`.
  Proof as in the paper: Lemma 4.1 (1)–(2) for a space in normal form, then Lemma 4.1 (3) for its block
  `Q(L)` (again in normal form) contradicts `d_Q = r`.
* `spaceBound_three` — `ncrk ≤ 2 crk − 3` for `crk ≥ 7` (Theorem 1.2 (1)), from the base cases
  `r = 4, 5, 8, 12`;
* `ncrk_log_bound` — **`ncrk(L) ≤ 2r − ⌊(log₂ r)/3⌋ − 2` for `r = crk L ≥ 8`**, and
  `ncrk_log_bound_all` — `ncrk(L) ≤ 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7}` for `r ≥ 1`.

The only inputs are the base cases `r = 4` (earlier paper), `r = 5` (Proposition 3.3), `r = 8, 12`
(Proposition 3.5) of Theorem 1.2 (1); `Δ ≥ 1` and the block step are proved (`NormalForm.lean`).
-/

@[expose] public section

namespace PaperIII

open Module Matrix

variable {K : Type*} [Field K] [Infinite K]

/-- **Theorem 1.2 (2), first assertion**, for all matrix spaces over an infinite field. -/
theorem spaceBound_step {D r₀ : ℕ} (hD : 1 ≤ D) (hgen : SpaceBound K D r₀) :
    SpaceBound K (D + 1) (rnext D r₀) := by
  intro p q _ _ _ _ X hX
  have hM1 : D + 1 ≤ max (D + 1) (max (2 * r₀ + 2 * D) (4 * r₀ + D - 2)) := le_max_left _ _
  have hM2 : 2 * r₀ + 2 * D ≤ max (D + 1) (max (2 * r₀ + 2 * D) (4 * r₀ + D - 2)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : 4 * r₀ + D - 2 ≤ max (D + 1) (max (2 * r₀ + 2 * D) (4 * r₀ + D - 2)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hXr : 2 * max (D + 1) (max (2 * r₀ + 2 * D) (4 * r₀ + D - 2)) ≤ crk X := hX
  have h1 := hgen p q X (by omega)
  by_contra hcon
  have hn : ncrk X + D = 2 * crk X := by omega
  -- Lemma 4.1 (1)–(2) for a normal form `L` of `X`
  obtain ⟨a, b, L, hA, hcrk, hncrk, -⟩ := exists_normal_form X
  have hnL : ncrk L + D = 2 * crk X := by rw [hncrk]; exact hn
  obtain ⟨-, hQ, hR, hnQ, hnR⟩ := lemma41_part1_normal L hA hcrk (r₀ := r₀) hnL (by omega) (by omega)
    (ncrk_le_add_ncrk_blkQ L hA hcrk) (ncrk_le_add_ncrk_blkR L hA hcrk)
    (spaceBound_one _ _ _) (spaceBound_one _ _ _) (hgen _ _ _) (hgen _ _ _)
  have hcol := lemma41_dQ L hA hcrk hQ hR hnQ hnR hgen (by omega)
  -- Lemma 4.1 (3) for a normal form `L''` of `Q(L)`
  obtain ⟨a', b', L'', hA'', hcrk'', hncrk'', hcol''⟩ := exists_normal_form (L.map blkQ)
  have h3 := finrank_lcol_add_le L'' hA'' hcrk'' hD (by rw [hncrk'']; omega) (by omega) (by omega)
    (by omega) spaceBound_one hgen
  -- `d_Q = r`
  have hle : colSpanQ L ≤ lcol (toLinSp (L.map blkQ)) := by
    refine iSup₂_le fun B hB => ?_
    have hmem : Matrix.toLin' (blkQ B) ∈ toLinSp (L.map blkQ) :=
      ⟨blkQ B, Submodule.mem_map_of_mem hB, rfl⟩
    have := le_iSup₂ (f := fun f (_ : f ∈ toLinSp (L.map blkQ)) => LinearMap.range f) _ hmem
    rw [Matrix.toLin'_apply'] at this
    exact this
  rw [hcol, top_le_iff] at hle
  rw [hle, finrank_top, Module.finrank_fin_fun] at hcol''
  omega

/-- **Theorem 1.2 (1)** in the form `Δ ≥ 3` for `crk ≥ 7`, from the base cases. -/
theorem spaceBound_three (h4 : NcrkBound K 4 6) (h5 : NcrkBound K 5 7) (h8 : NcrkBound K 8 13)
    (h12 : NcrkBound K 12 21) : SpaceBound K 3 7 := fun _ _ _ _ _ _ X hX =>
  ncrk_le_two_mul_sub_three_of blockStep h4 h5 h8 h12 X hX

/-- The thresholds `r̃₀(D)` of Theorem 1.2 (2), for matrix spaces. -/
theorem spaceBound_r0seq (h3 : SpaceBound K 3 7) : ∀ D, 3 ≤ D → SpaceBound K D (r0seq D) := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base => rw [r0seq_three]; exact h3
  | succ D hD ih => rw [r0seq_succ hD]; exact spaceBound_step (by omega) ih

/-- **Theorem 1.2 (2) for matrix spaces:** `ncrk(L) ≤ 2r − ⌊(log₂ r)/3⌋ − 2` for `r = crk L ≥ 8`. -/
theorem ncrk_log_bound (h4 : NcrkBound K 4 6) (h5 : NcrkBound K 5 7) (h8 : NcrkBound K 8 13)
    (h12 : NcrkBound K 12 21) {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) (hX : 8 ≤ crk X) :
    ncrk X + (Nat.log 2 (crk X) / 3 + 2) ≤ 2 * crk X := by
  set r := crk X with hr
  set D := Nat.log 2 r / 3 + 2 with hD
  have hD3 : 3 ≤ D := by
    have : 3 ≤ Nat.log 2 r := by
      have := Nat.log_mono_right (b := 2) hX
      have h8 : Nat.log 2 8 = 3 := by decide
      omega
    omega
  refine spaceBound_r0seq (spaceBound_three h4 h5 h8 h12) D hD3 p q X ?_
  refine (r0seq_le_pow D hD3).trans ?_
  rw [show D - 2 = Nat.log 2 r / 3 by omega, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
  calc 2 ^ (3 * (Nat.log 2 r / 3)) ≤ 2 ^ Nat.log 2 r :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ r := Nat.pow_log_le_self 2 (by omega)

/-- **Theorem 1.2 (2) for matrix spaces, all `r ≥ 1`:**
`ncrk(L) ≤ 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7}`. -/
theorem ncrk_log_bound_all (h4 : NcrkBound K 4 6) (h5 : NcrkBound K 5 7) (h8 : NcrkBound K 8 13)
    (h12 : NcrkBound K 12 21) {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) (hX : 1 ≤ crk X) :
    ncrk X + (Nat.log 2 (crk X) / 3 + 1 + if 7 ≤ crk X then 1 else 0) ≤ 2 * crk X := by
  rcases Nat.lt_or_ge (crk X) 7 with h7 | h7
  · rw [ite_eq_right (by omega)]
    have : Nat.log 2 (crk X) < 3 := by
      have := Nat.log_mono_right (b := 2) (show crk X ≤ 7 by omega)
      have h : Nat.log 2 7 = 2 := by decide
      omega
    have := spaceBound_one p q X hX
    omega
  · rw [ite_eq_left h7]
    rcases Nat.eq_or_lt_of_le h7 with h | h8'
    · have := spaceBound_three h4 h5 h8 h12 p q X h7
      have hl : Nat.log 2 (crk X) = 2 := by rw [← h]; decide
      omega
    · have := ncrk_log_bound h4 h5 h8 h12 X h8'
      omega

end PaperIII

end
