/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Thm13Part1
import PaperIV.Cdq
import TensorRanksII.NcrkDefs

/-!
# Theorem 1.3(2): `PR_{F_q}(M) ≤ C_d(q) CR(M)` when `D_d(q) > 0` (`main.tex` lines 144–156, 486–525)

The proof averages Moshkovitz–Zhu's differential Schur-complement bound over `p ∈ Ω = ∏ F_q^{n_i}`.
Two results of [MZ26] (G. Moshkovitz and D. G. Zhu, *Schur complements for tensors and multilinear
commutative rank*, arXiv:2603.11038) enter as named hypotheses:

* `MZ_Lemma52` ([MZ26, Lemma 5.2]): for a matrix multilinear in a set `T` of modes and `j ∈ T`,
  `E_{p_j} CR(M[p_j]) ≥ (1 − 1/q) CR(M)` (stated with sums over all of `Ω`; only `p_j` matters);
* `MZ_Schur` ([MZ26, Definition 4.3, Propositions 4.4 and 4.5]): if an `r × r` submatrix of `M` is
  invertible at `p`, there is an `𝓜_d`-matrix `M' = [M/A]_p` with `PR(M − M') ≤ 2^d r` and
  `CR(M') ≤ ∑_{S ⊆ [d]} (CR(M[p_S]) − r)`.

From these, `sum_le_of_Lemma52` derives the conditional-expectation bound
`E_p[CR(M[p_S])] ≤ (q/(q−1))^{d−|S|} E_p[rank M(p)]` (iterating Lemma 5.2 over the modes outside `S`,
`main.tex` lines 492–496), and `PR_le_Cdq` is Theorem 1.3(2).

[MZ26] works with one block length `n` for all modes, whereas here `n : Fin d → ℕ` may vary. The two
hypotheses follow from MZ's versions by padding every block to a common length with dummy variables. In
`MZ_Schur`, substituting `0` for the dummy variables in `[M/A]_p` keeps it an `𝓜_d`-matrix, does not
increase `CR` or `PR`, and leaves `M` unchanged.
-/

open scoped BigOperators Matrix
open MvPolynomial

namespace PaperIV

variable {d : ℕ} {n : Fin d → ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `merge S p p'`: the coordinates of the modes in `S` from `p'`, the others from `p`. -/
def merge (S : Finset (Fin d)) (p p' : Var n → F) : Var n → F :=
  fun v => if v.1 ∈ S then p' v else p v

omit [Field F] [Fintype F] [DecidableEq F] in
lemma merge_self (S : Finset (Fin d)) (p : Var n → F) : merge S p p = p := by
  funext v; simp [merge]

omit [Field F] [DecidableEq F] in
/-- Averaging over `Ω × Ω` the merged point is the same as averaging over `Ω`. -/
lemma sum_merge (S : Finset (Fin d)) (G : (Var n → F) → ℝ) :
    ∑ p, ∑ p', G (merge S p p') = Fintype.card (Var n → F) * ∑ p, G p := by
  classical
  let Φ : (Var n → F) × (Var n → F) → (Var n → F) × (Var n → F) :=
    fun x => (merge S x.1 x.2, merge S x.2 x.1)
  have hΦ : Function.Involutive Φ := by
    intro x
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;>
      simp only [Φ, merge] <;> split_ifs <;> rfl
  calc ∑ p, ∑ p', G (merge S p p') = ∑ x : (Var n → F) × (Var n → F), G (Φ x).1 := by
        rw [Fintype.sum_prod_type]
    _ = ∑ x : (Var n → F) × (Var n → F), G x.1 :=
        Equiv.sum_comp hΦ.toPerm (fun x => G x.1)
    _ = Fintype.card (Var n → F) * ∑ p, G p := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [Finset.mul_sum]

omit [Fintype F] [DecidableEq F] in
lemma pevalM_pevalM_merge {a b : Type*} (S T : Finset (Fin d)) (hST : Disjoint S T)
    (p p' : Var n → F) (M : Matrix a b (MvPolynomial (Var n) F)) :
    pevalM T p' (pevalM S p M) = pevalM (S ∪ T) (merge T p p') M := by
  refine Matrix.ext fun x y => ?_
  simp only [pevalM, Matrix.map_apply]
  have h1 : ∀ v : Var n, v.1 ∈ S → p v = merge T p p' v := fun v hv => by
    have : v.1 ∉ T := Finset.disjoint_left.mp hST hv
    simp [merge, this]
  have h2 : ∀ v : Var n, v.1 ∈ T → p' v = merge T p p' v := fun v hv => by simp [merge, hv]
  rw [evalS_congr S h1, evalS_congr T h2, evalS_evalS]

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- **[MZ26, Lemma 5.2]** (named hypothesis): for `M` multilinear in the modes `T` and `j ∈ T`,
`E_{p_j}[CR(M[p_j])] ≥ (1 − 1/q) CR(M)`, written with sums over all `p ∈ Ω` (the summand depends only
on `p_j`). [MZ26] states it for the last mode of an `𝓜_d`-matrix; the modes can be relabelled. -/
def MZ_Lemma52 (F : Type*) [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (n : Fin d → ℕ)
    (a b : Type*) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] : Prop :=
  ∀ (T : Finset (Fin d)) (j : Fin d) (M : Matrix a b (MvPolynomial (Var n) F)), j ∈ T →
    (∀ x y, IsMultilinOn T (M x y)) →
      (1 - 1 / (Fintype.card F : ℝ)) * CR M * Fintype.card (Var n → F) ≤
        ∑ p : Var n → F, (CR (pevalM {j} p M) : ℝ)

/-- **[MZ26, Definition 4.3, Propositions 4.4 and 4.5]** (named hypothesis): if `A`, the `r × r`
submatrix of `M` on rows `f` and columns `g`, is invertible at `p`, then the differential Schur
complement `M' = [M/A]_p` is an `𝓜_d`-matrix with `PR(M − M') ≤ 2^d r` and
`CR(M') ≤ ∑_{S ⊆ [d]} (CR(M[p_S]) − r)`. -/
def MZ_Schur (F : Type*) [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (n : Fin d → ℕ)
    (a b : Type*) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] : Prop :=
  ∀ (M : Matrix a b (MvPolynomial (Var n) F)), IsMdMatrix M →
    ∀ (p : Var n → F) (r : ℕ) (f : Fin r → a) (g : Fin r → b),
      ((M.map (eval p)).submatrix f g).det ≠ 0 →
        ∃ M' : Matrix a b (MvPolynomial (Var n) F), IsMdMatrix M' ∧ PR (M - M') ≤ 2 ^ d * r ∧
          (CR M' : ℝ) ≤ ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
            ((CR (pevalM S p M) : ℝ) - r)

/-- Iterating [MZ26, Lemma 5.2] over the modes in `T`: `E_p[CR(N[p_T])] ≥ (1 − 1/q)^{|T|} CR(N)`. -/
lemma iter_Lemma52 (H : MZ_Lemma52 F n a b) (U : Finset (Fin d))
    (N : Matrix a b (MvPolynomial (Var n) F)) (hN : ∀ x y, IsMultilinOn U (N x y)) :
    ∀ T : Finset (Fin d), T ⊆ U →
      (1 - 1 / (Fintype.card F : ℝ)) ^ T.card * CR N * Fintype.card (Var n → F) ≤
        ∑ p : Var n → F, (CR (pevalM T p N) : ℝ) := by
  classical
  have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hc0 : 0 ≤ 1 - 1 / (Fintype.card F : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hq1
  have hΩ : (0 : ℝ) < Fintype.card (Var n → F) := by exact_mod_cast Fintype.card_pos
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.card_empty, pow_zero, one_mul]
    simp only [pevalM_empty, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm]
  | insert j T' hj ih =>
    intro hT
    have hT' : T' ⊆ U := (Finset.subset_insert j T').trans hT
    have hjU : j ∈ U := hT (Finset.mem_insert_self j T')
    have ih' := ih hT'
    -- Lemma 5.2 for `N₁ = N[p₁_{T'}]`, which is multilinear in `U \ T'`
    have hstep : ∀ p₁ : Var n → F, (1 - 1 / (Fintype.card F : ℝ)) * CR (pevalM T' p₁ N) *
        Fintype.card (Var n → F) ≤ ∑ p₂, (CR (pevalM {j} p₂ (pevalM T' p₁ N)) : ℝ) := by
      intro p₁
      refine H (U \ T') j _ (Finset.mem_sdiff.mpr ⟨hjU, hj⟩) fun x y => ?_
      exact isMultilinOn_evalS (hN x y) T' p₁
    have hmerge : ∀ p₁ p₂ : Var n → F, pevalM {j} p₂ (pevalM T' p₁ N) =
        pevalM (insert j T') (merge {j} p₁ p₂) N := by
      intro p₁ p₂
      rw [pevalM_pevalM_merge T' {j} (Finset.disjoint_singleton_right.mpr hj),
        Finset.union_comm, ← Finset.insert_eq]
    have hsum := Finset.sum_le_sum fun p₁ (_ : p₁ ∈ Finset.univ) => hstep p₁
    simp only [hmerge] at hsum
    rw [sum_merge {j} (fun m => (CR (pevalM (insert j T') m N) : ℝ)), ← Finset.sum_mul,
      ← Finset.mul_sum] at hsum
    rw [Finset.card_insert_of_notMem hj, pow_succ]
    have h1 := mul_le_mul_of_nonneg_left ih' hc0
    nlinarith [hsum, h1, hΩ]

/-- **The conditional-expectation bound** (`main.tex` lines 492–496):
`(1 − 1/q)^{d−|S|} ∑_p CR(M[p_S]) ≤ ∑_p rank M(p)`. -/
lemma sum_le_of_Lemma52 (H : MZ_Lemma52 F n a b) {M : Matrix a b (MvPolynomial (Var n) F)}
    (hM : IsMdMatrix M) (S : Finset (Fin d)) :
    (1 - 1 / (Fintype.card F : ℝ)) ^ (d - S.card) * ∑ p : Var n → F, (CR (pevalM S p M) : ℝ) ≤
      ∑ p : Var n → F, (rankAt M p : ℝ) := by
  classical
  have hΩ : (0 : ℝ) < Fintype.card (Var n → F) := by exact_mod_cast Fintype.card_pos
  set T := Finset.univ \ S with hT
  have hcard : T.card = d - S.card := by
    rw [hT, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hstep : ∀ p₁ : Var n → F, (1 - 1 / (Fintype.card F : ℝ)) ^ T.card * CR (pevalM S p₁ M) *
      Fintype.card (Var n → F) ≤ ∑ p₂, (rankAt M (merge T p₁ p₂) : ℝ) := by
    intro p₁
    have := iter_Lemma52 H T (pevalM S p₁ M) (fun x y => hM.pevalM S p₁ x y) T le_rfl
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun p₂ _ => ?_))
    rw [pevalM_pevalM_merge S T Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
      (Finset.subset_univ S), CR_pevalM_univ]
  have hsum := Finset.sum_le_sum fun p₁ (_ : p₁ ∈ Finset.univ) => hstep p₁
  rw [sum_merge T (fun m => (rankAt M m : ℝ)), ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  rw [← hcard]
  nlinarith [hsum, hΩ]

omit [Fintype F] [DecidableEq F] [Fintype a] [DecidableEq a] [DecidableEq b] in
lemma eq_zero_of_CR_eq_zero {M : Matrix a b (MvPolynomial (Var n) F)} (h : CR M = 0) : M = 0 := by
  have h0 := TensorRanksII.eq_zero_of_rank_eq_zero h
  refine Matrix.ext fun x y => ?_
  have := congrFun (congrFun h0 x) y
  simp only [Matrix.map_apply, Matrix.zero_apply] at this
  exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp this

/-- The induction of `main.tex` lines 486–518 for a fixed `C > C_d(q)`. -/
theorem PR_le_of_gt (hd : 1 ≤ d) (HL : MZ_Lemma52 F n a b) (HS : MZ_Schur F n a b)
    (hD : 0 < Dd d (Fintype.card F)) {C : ℝ} (hC : Cdq d (Fintype.card F) < C) :
    ∀ (k : ℕ) (M : Matrix a b (MvPolynomial (Var n) F)), IsMdMatrix M → CR M = k →
      (PR M : ℝ) ≤ C * k := by
  classical
  set q := Fintype.card F with hq
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hCpos : 0 < C := (Cdq_pos hq2 hD).trans hC
  have hΩ : (0 : ℝ) < Fintype.card (Var n → F) := by exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card (Var n → F) : ℝ) with hN
  set t : ℝ := (q : ℝ) / ((q : ℝ) - 1) with ht
  have hq1 : (q : ℝ) - 1 > 0 := by linarith
  have hc : 1 - 1 / (q : ℝ) = t⁻¹ := by rw [ht]; field_simp
  have htpos : 0 < t := div_pos (by linarith) hq1
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro M hM hk
  rcases Nat.eq_zero_or_pos k with h0 | hkpos
  · subst h0
    rw [eq_zero_of_CR_eq_zero hk, PR_zero]
    simp
  -- notation
  set R : ℝ := ∑ p : Var n → F, (rankAt M p : ℝ) with hR
  set A : Finset (Fin d) → ℝ := fun S => ∑ p : Var n → F, (CR (pevalM S p M) : ℝ) with hA
  have hAS : ∀ S : Finset (Fin d), A S ≤ t ^ (d - S.card) * R := by
    intro S
    have h := sum_le_of_Lemma52 HL hM S
    rw [hc, inv_pow] at h
    have htp : 0 < t ^ (d - S.card) := pow_pos htpos _
    have := (inv_mul_le_iff₀ htp).mp h
    simpa [hA] using this
  have hA0 : A ∅ = N * k := by
    simp only [hA, pevalM_empty, hk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have hRpos : 0 < R := by
    have h := hAS ∅
    rw [hA0, Finset.card_empty, Nat.sub_zero] at h
    have : 0 < N * k := mul_pos hΩ (by exact_mod_cast hkpos)
    have htd : 0 < t ^ d := pow_pos htpos d
    by_contra hR0
    push Not at hR0
    nlinarith
  -- proper subsets and the function `G`
  set P' : Finset (Finset (Fin d)) := (Finset.univ : Finset (Fin d)).powerset.erase Finset.univ
    with hP'
  set P'' : Finset (Finset (Fin d)) := P'.erase ∅ with hP''
  have h0P' : ∅ ∈ P' := by
    rw [hP', Finset.mem_erase]
    refine ⟨fun h => ?_, Finset.empty_mem_powerset _⟩
    have := congrArg Finset.card h
    rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at this
    omega
  set G : (Var n → F) → ℝ := fun p => 2 ^ d * (rankAt M p : ℝ) +
    C * ∑ S ∈ P', ((CR (pevalM S p M) : ℝ) - rankAt M p) with hG
  -- the binomial identity
  have hbinom : ∑ S ∈ P'', (t ^ (d - S.card) - 1) = (1 + t) ^ d - t ^ d - 1 - (2 ^ d - 2) := by
    have htot : ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, t ^ (d - S.card) = (1 + t) ^ d := by
      have := Finset.sum_pow_mul_eq_add_pow (1 : ℝ) t (Finset.univ : Finset (Fin d))
      simpa [Finset.card_univ, Fintype.card_fin] using this
    have hcnt : ((Finset.univ : Finset (Fin d)).powerset.card : ℝ) = 2 ^ d := by
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]; push_cast; ring
    have hsplit : ∀ f : Finset (Fin d) → ℝ, ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, f S =
        f Finset.univ + (f ∅ + ∑ S ∈ P'', f S) := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.subset_univ _)),
        ← Finset.add_sum_erase P' _ h0P']
    have h1 := hsplit fun S => t ^ (d - S.card)
    have h2 := hsplit fun _ => (1 : ℝ)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin,
      Nat.sub_self, pow_zero, Finset.card_empty, Nat.sub_zero] at h1 h2
    rw [htot] at h1
    rw [hcnt] at h2
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hident : (2 : ℝ) ^ d - (1 + t) ^ d + t ^ d = Dd d q / ((q : ℝ) - 1) ^ d := binom_Dd d hq2
  have hcoef : 2 ^ d - C * (Dd d q / ((q : ℝ) - 1) ^ d) < 0 := by
    have hpow : 0 < ((q : ℝ) - 1) ^ d := pow_pos hq1 d
    rw [Cdq, div_lt_iff₀ hD] at hC
    rw [sub_neg, mul_div_assoc', lt_div_iff₀ hpow]
    linarith
  -- `∑_p G(p) < C k N`
  have hsumG : ∑ p, G p < C * k * N := by
    have e1 : ∑ p, G p = 2 ^ d * R + C * ∑ S ∈ P', (A S - R) := by
      simp only [hG, hA, hR, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Finset.sum_sub_distrib]
    have e2 : ∑ S ∈ P', (A S - R) = (A ∅ - R) + ∑ S ∈ P'', (A S - R) :=
      (Finset.add_sum_erase P' _ h0P').symm
    have e3 : ∑ S ∈ P'', (A S - R) ≤ ∑ S ∈ P'', (t ^ (d - S.card) - 1) * R :=
      Finset.sum_le_sum fun S _ => by linarith [hAS S]
    rw [← Finset.sum_mul, hbinom] at e3
    rw [e1, e2, hA0]
    have e4 := mul_le_mul_of_nonneg_left e3 hCpos.le
    have e5 : (2 ^ d - C * ((2 : ℝ) ^ d - (1 + t) ^ d + t ^ d)) * R < 0 := by
      rw [hident]; exact mul_neg_of_neg_of_pos hcoef hRpos
    nlinarith [e4, e5]
  -- a good point `p*`
  obtain ⟨ps, -, hps⟩ : ∃ ps ∈ (Finset.univ : Finset (Var n → F)), G ps < C * k := by
    refine Finset.exists_lt_of_sum_lt ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  set r := rankAt M ps with hr
  have hrpos : 1 ≤ r := by
    by_contra h
    push Not at h
    have hr0 : r = 0 := by omega
    have : C * k ≤ G ps := by
      simp only [hG, ← hr, hr0, Nat.cast_zero, mul_zero, zero_add, sub_zero]
      rw [← Finset.add_sum_erase P' _ h0P', pevalM_empty, hk, mul_add]
      have : 0 ≤ C * ∑ S ∈ P'.erase ∅, (CR (pevalM S ps M) : ℝ) :=
        mul_nonneg hCpos.le (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      linarith
    linarith
  -- the Schur step at `p*`
  obtain ⟨f, g, hfg⟩ := exists_submatrix_det_ne_zero (M.map (eval ps))
  obtain ⟨M', hM', hPR, hCR⟩ := HS M hM ps _ f g hfg
  change (CR M' : ℝ) ≤ ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
    ((CR (pevalM S ps M) : ℝ) - r) at hCR
  rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.subset_univ _)),
    CR_pevalM_univ, ← hr, sub_self, zero_add] at hCR
  have hCRlt : CR M' < k := by
    have : C * (CR M' : ℝ) < C * k := by
      have hG' : G ps = 2 ^ d * (r : ℝ) + C * ∑ S ∈ P', ((CR (pevalM S ps M) : ℝ) - r) := rfl
      have : C * (CR M' : ℝ) ≤ C * ∑ S ∈ P', ((CR (pevalM S ps M) : ℝ) - r) :=
        mul_le_mul_of_nonneg_left hCR hCpos.le
      have : (0 : ℝ) ≤ 2 ^ d * (r : ℝ) := by positivity
      linarith
    exact_mod_cast lt_of_mul_lt_mul_left this hCpos.le
  have hIH := ih _ hCRlt M' hM' rfl
  have hsplitPR : PR M ≤ PR (M - M') + PR M' := by
    have := PR_add_le (hM.sub hM') hM'
    rwa [sub_add_cancel] at this
  have hPR' : (PR (M - M') : ℝ) ≤ 2 ^ d * r := by exact_mod_cast hPR
  have hG' : G ps = 2 ^ d * (r : ℝ) + C * ∑ S ∈ P', ((CR (pevalM S ps M) : ℝ) - r) := rfl
  have : C * (CR M' : ℝ) ≤ C * ∑ S ∈ P', ((CR (pevalM S ps M) : ℝ) - r) :=
    mul_le_mul_of_nonneg_left hCR hCpos.le
  have hcast : (PR M : ℝ) ≤ PR (M - M') + PR M' := by exact_mod_cast hsplitPR
  linarith

/-- **Theorem 1.3(2)** (`main.tex` lines 144–151): over `F_q` with `D_d(q) > 0`, every `𝓜_d`-matrix
satisfies `PR_{F_q}(M) ≤ C_d(q) CR(M)`, assuming [MZ26, Lemma 5.2] (`MZ_Lemma52`) and
[MZ26, Definition 4.3 and Propositions 4.4–4.5] (`MZ_Schur`). -/
theorem PR_le_Cdq (hd : 1 ≤ d) (HL : MZ_Lemma52 F n a b) (HS : MZ_Schur F n a b)
    (hD : 0 < Dd d (Fintype.card F)) {M : Matrix a b (MvPolynomial (Var n) F)}
    (hM : IsMdMatrix M) : (PR M : ℝ) ≤ Cdq d (Fintype.card F) * CR M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rcases Nat.eq_zero_or_pos (CR M) with h0 | hpos
  · have := PR_le_of_gt hd HL HS hD (lt_add_one (Cdq d (Fintype.card F))) _ M hM h0
    rw [h0]
    simp only [Nat.cast_zero, mul_zero, zero_add] at this ⊢
    linarith
  · have hkpos : (0 : ℝ) < CR M := by exact_mod_cast hpos
    have h := PR_le_of_gt hd HL HS hD (C := Cdq d (Fintype.card F) + ε / CR M)
      (lt_add_of_pos_right _ (div_pos hε hkpos)) _ M hM rfl
    rw [add_mul, div_mul_cancel₀ _ hkpos.ne'] at h
    exact h

/-- **Theorem 1.3(2), `d = 2`** (`main.tex` lines 152–155): for `q ≥ 4`,
`PR_{F_q}(M) ≤ 4(q−1)/(q−3) CR(M) = (4 + 8/(q−3)) CR(M)`. -/
theorem PR_le_d2 {n : Fin 2 → ℕ} (HL : MZ_Lemma52 F n a b) (HS : MZ_Schur F n a b)
    (hq : 4 ≤ Fintype.card F) {M : Matrix a b (MvPolynomial (Var n) F)} (hM : IsMdMatrix M) :
    (PR M : ℝ) ≤ 4 * ((Fintype.card F : ℝ) - 1) / ((Fintype.card F : ℝ) - 3) * CR M ∧
      (PR M : ℝ) ≤ (4 + 8 / ((Fintype.card F : ℝ) - 3)) * CR M := by
  have h := PR_le_Cdq (by norm_num) HL HS (Dd_two_pos hq) hM
  obtain ⟨e1, e2⟩ := Cdq_two hq
  exact ⟨e1 ▸ h, e2 ▸ h⟩

end PaperIV
