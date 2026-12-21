/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Thm13Part1
import TensorRanksII.NcrkPopcount

/-!
# Theorem 1.3(1), partition-rank consequences (`main.tex` lines 139–143, 478)

The paper obtains these from [Tom26c, Theorem 1.3(1)–(2)] (Paper III), whose finite-field hypothesis
`MRk_{F_q}(M) = CR(M)` is supplied by `MRk_eq_CR`. Paper III's theorem enters as the named hypothesis
`PaperIII_Thm13`.

Its defect `δ_M(k) = 2k − max_{x + y ≤ k} (min(k, M(x)) + min(k, M(y)))` uses Paper III's
`M(r)` (Paper IV line 114; Paper III lines 65, 80): the maximum of `ncrk(L) = ncrk_{F̄}(L)` over all
fields `F` and all matrix spaces `L` with `crk(L) = r`. Since `crk` and `ncrk_{F̄}` are unchanged by
passing from `L` to `L ⊗ F̄`, this is the maximum over algebraically closed fields `K` and spaces
`L ⊆ Mat(K)`. Over such `K`, the max-over-points `TensorRanksII.crk` is the generic rank and
`TensorRanksII.ncrk` is the minimal compression size over `K`. Fields may be restricted to `Type`
(universe 0): `L ⊗ F̄` is already defined over the algebraic closure, inside `F̄`, of the prime field
adjoined with the finitely many entries of a basis of `L`. That closure is a countable algebraically
closed field with the same `crk` (generic rank, unchanged by field extension: a nonzero minor stays
nonzero) and the same `ncrk` (by Paper III's filtration lemma, minimal compression size is invariant
under field extension). So `Mmax r = M(r)`, which makes `PaperIII_Thm13` a faithful
transcription. This equality is a mathematical remark and is not formalized; only the upper bound
`Mmax_le` (hence `two_le_deltaM`) is proved.

`two_le_deltaM` proves `δ_M(k) ≥ 2` from Paper II's bound `ncrk ≤ 2 crk − s₂(crk)`
(`ncrk_le_two_mul_sub_popcount`). Hence `PR_{F_q}(M) < 2^d k` for `2 ≤ k ≤ q` (`PR_consequences`).
-/

open scoped BigOperators
open MvPolynomial

namespace PaperIV

/-- Paper III's `M(r)` (Paper IV `main.tex` line 114): the largest `ncrk L` over algebraically closed fields
`K : Type` and matrix spaces `L ⊆ Mat_{m×n}(K)` with `crk L = r`. -/
noncomputable def Mmax (r : ℕ) : ℕ :=
  sSup {s | ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (m n : Type) (_ : Fintype m)
    (_ : Fintype n) (L : Submodule K (Matrix m n K)),
    TensorRanksII.crk L = r ∧ TensorRanksII.ncrk L = s}

/-- `δ_M(k) = 2k − max_{x, y ≥ 0, x + y ≤ k} (min(k, M(x)) + min(k, M(y)))` (`main.tex` line 133). -/
noncomputable def deltaM (k : ℕ) : ℕ :=
  2 * k - ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun xy => xy.1 + xy.2 ≤ k)).sup
    (fun xy => min k (Mmax xy.1) + min k (Mmax xy.2))

lemma popc_pos {r : ℕ} (hr : 1 ≤ r) : 1 ≤ TensorRanksII.popc r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rw [TensorRanksII.popc_of_pos (by omega)]
  by_cases h : r % 2 = 1
  · omega
  · have h2 : 1 ≤ r / 2 := by omega
    have := ih (r / 2) (by omega) h2
    omega

lemma Mmax_zero : Mmax 0 = 0 := by
  refine Nat.le_zero.mp (csSup_le' fun s hs => ?_)
  obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
  rw [TensorRanksII.ncrk_eq_zero_of_crk_eq_zero hc]

lemma Mmax_le {r : ℕ} (hr : 1 ≤ r) : Mmax r ≤ 2 * r - 1 := by
  refine csSup_le' fun s hs => ?_
  obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
  have h := TensorRanksII.ncrk_le_two_mul_sub_popcount L
  have hp := popc_pos hr
  rw [hc] at h
  change TensorRanksII.ncrk L ≤ 2 * r - TensorRanksII.popc r at h
  omega

/-- `δ_M(k) ≥ 2` for `k ≥ 2` (`main.tex` line 143, "so `PR < 2^d k`"). -/
theorem two_le_deltaM {k : ℕ} (hk : 2 ≤ k) : 2 ≤ deltaM k := by
  have hsup : ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun xy => xy.1 + xy.2 ≤ k)).sup
      (fun xy => min k (Mmax xy.1) + min k (Mmax xy.2)) ≤ 2 * k - 2 := by
    refine Finset.sup_le fun xy hxy => ?_
    rw [Finset.mem_filter] at hxy
    obtain ⟨-, hxy⟩ := hxy
    rcases Nat.eq_zero_or_pos xy.1 with h1 | h1
    · rw [h1, Mmax_zero, Nat.min_zero, zero_add]
      exact (min_le_left k _).trans (by omega)
    rcases Nat.eq_zero_or_pos xy.2 with h2 | h2
    · rw [h2, Mmax_zero, Nat.min_zero, add_zero]
      exact (min_le_left k _).trans (by omega)
    have e1 := (min_le_right k (Mmax xy.1)).trans (Mmax_le h1)
    have e2 := (min_le_right k (Mmax xy.2)).trans (Mmax_le h2)
    omega
  unfold deltaM
  omega

variable {d : ℕ} {n : Fin d → ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- **[Tom26c, Theorem 1.3(1)–(2)]** (Paper III, named hypothesis), finite-field case: for an
`𝓜_d`-matrix with `r = CR(M)`, `r = 1 ⇒ PR(M) = 1`; and if `r ≥ 2` and `MRk_F(M) = CR(M) = r`, then
`PR(M) ≤ 4r − δ_M(r)` (`d = 2`) and `PR(M) ≤ 2^d r − d δ_M(r)` (`d ≥ 3`). -/
def PaperIII_Thm13 (F : Type*) [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (n : Fin d → ℕ)
    (a b : Type*) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] : Prop :=
  ∀ M : Matrix a b (MvPolynomial (Var n) F), IsMdMatrix M →
    (CR M = 1 → PR M = 1) ∧
    (2 ≤ CR M → MRk M = CR M →
      (d = 2 → PR M ≤ 4 * CR M - deltaM (CR M)) ∧
      (3 ≤ d → PR M ≤ 2 ^ d * CR M - d * deltaM (CR M)))

/-- **Theorem 1.3(1), partition-rank part** (`main.tex` lines 139–143): over `F_q`, for an `𝓜_d`-matrix
with `k = CR(M) ≤ q`: `PR = 1` at `k = 1`; for `2 ≤ k ≤ q`, `PR ≤ 4k − δ_M(k)` (`d = 2`),
`PR ≤ 2^d k − d δ_M(k)` (`d ≥ 3`), and `PR < 2^d k` (`d ≥ 2`), assuming Paper III's Theorem 1.3. -/
theorem PR_consequences (H : PaperIII_Thm13 F n a b) {M : Matrix a b (MvPolynomial (Var n) F)}
    (hM : IsMdMatrix M) (hkq : CR M ≤ Fintype.card F) :
    (CR M = 1 → PR M = 1) ∧
    (2 ≤ CR M → (d = 2 → PR M ≤ 4 * CR M - deltaM (CR M)) ∧
      (3 ≤ d → PR M ≤ 2 ^ d * CR M - d * deltaM (CR M)) ∧
      (2 ≤ d → PR M < 2 ^ d * CR M)) := by
  obtain ⟨h1, h2⟩ := H M hM
  refine ⟨h1, fun hk => ?_⟩
  obtain ⟨hd2, hd3⟩ := h2 hk (MRk_eq_CR hM hkq)
  have hδ := two_le_deltaM hk
  refine ⟨hd2, hd3, fun hd => ?_⟩
  rcases Nat.lt_or_ge d 3 with hlt | hge
  · have hd' : d = 2 := by omega
    have h4 : (2 : ℕ) ^ d = 4 := by rw [hd']; norm_num
    have := hd2 hd'
    rw [h4]
    omega
  · have := hd3 hge
    have hdδ := Nat.mul_le_mul_left d hδ
    have hX : 0 < 2 ^ d * CR M := Nat.mul_pos (pow_pos (by norm_num) d) (by omega)
    generalize d * deltaM (CR M) = P at this hdδ
    generalize 2 ^ d * CR M = X at this hX ⊢
    omega

end PaperIV
