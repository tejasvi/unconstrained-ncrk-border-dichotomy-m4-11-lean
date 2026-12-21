import MLNC.Spec9
import MLNC.PopcountF
import MLNC.Popcount
import MLNC.CrOne
import MLNC.FieldInv
import MLNC.TightSup
import MLNC.PrReduce

/-!
# Consequences of Theorem 1.3(2): the defect bound, the [MZ26] upper bound, and the supremum

* `Mmax_le`, `le_Mmax`: `M(r) ≤ 2r − s_2(r)` (from the binary-digit-sum bound), so the set defining `M(r)` is bounded
  and every `ℳ_1`-matrix `L` has `ncrk_{K̄}(L) ≤ M(CR(L))`; `Mmax_zero`: `M(0) = 0`.
* `deltaM_lb : stmt_deltaM_lb`: `δ_M(r) ≥ max(2, s_2(r))` for `r ≥ 2`. For `x + y ≤ r`,
  `min(r, M(x)) + min(r, M(y)) ≤ f(x) + f(r − x) = 2r − s_2(x) − s_2(r − x) ≤ 2r − s_2(r)` with `f(t) = 2t − s_2(t)`
  monotone and `s_2` subadditive; and `≤ 2r − 2`, using `M(0) = 0` when `x = 0` or `y = 0`, and
  `s_2(x), s_2(r − x) ≥ 1` otherwise.
* `mz26_ub_of : stmt_thm_pr_ub → stmt_mz26_ub`: `PR_F(M) ≤ 2^d CR(M)` over an infinite field, by cases:
  `CR = 0` (then `M = 0`), `CR = 1` (Theorem 1.3(1)), `d = 0` (`PR ≤ rank ≤ CR`, the second step by
  `rank_evalAt_le` of `MLNC/PrReduce.lean`), `d = 1` (reindexing to `Fin` by `Sup.partitionRank_reidx` and
  `Sup.commRank_reidx` of `MLNC/TightSup.lean`, Lemma 2.1 and the binary-digit-sum bound), and `d ≥ 2`, `CR ≥ 2`
  (Theorem 1.3(2)).
* `sup_eq_of : stmt_thm_tight_sup → stmt_mz26_ub → stmt_thm_sup_eq`.
-/

namespace MLNC
namespace PrUb

open Matrix Finset

/-! ### The binary digit sum -/

/-- `s_2(n)`, the binary digit sum. -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem s2_rec (n : ℕ) : s2 n = n % 2 + s2 (n / 2) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [s2]
  · unfold s2
    rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

theorem s2_zero : s2 0 = 0 := by simp [s2]

theorem s2_one : s2 1 = 1 := by
  rw [s2_rec]
  norm_num [s2]

theorem s2_le (n : ℕ) : s2 n ≤ n := Nat.digit_sum_le 2 n

theorem s2_pos : ∀ n : ℕ, 0 < n → 1 ≤ s2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [s2_rec]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have := ih (n / 2) (by omega) (by omega)
      omega
    · omega

theorem s2_add_le (a b : ℕ) : s2 (a + b) ≤ s2 a + s2 b := by
  suffices key : ∀ N a b, a + b = N → s2 (a + b) ≤ s2 a + s2 b from key _ a b rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a b hab
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [Nat.zero_add, s2_zero, Nat.zero_add]
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [Nat.add_zero, s2_zero, Nat.add_zero]
    rw [s2_rec (a + b), s2_rec a, s2_rec b]
    rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2
    · have e1 : (a + b) / 2 = a / 2 + b / 2 := by omega
      rw [e1]
      have := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      omega
    · have e1 : (a + b) / 2 = a / 2 + b / 2 := by omega
      rw [e1]
      have := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      omega
    · have e1 : (a + b) / 2 = a / 2 + b / 2 := by omega
      rw [e1]
      have := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      omega
    · have e1 : (a + b) / 2 = a / 2 + b / 2 + 1 := by omega
      rw [e1]
      have h1 := ih (a / 2 + b / 2 + 1) (by omega) (a / 2 + b / 2) 1 rfl
      have h2 := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      have h3 := s2_one
      omega

/-- `f(t) = 2t − s_2(t)`. -/
def fpop (t : ℕ) : ℕ := 2 * t - s2 t

theorem fpop_mono : Monotone fpop := by
  apply monotone_nat_of_le_succ
  intro t
  have h1 := s2_add_le t 1
  rw [s2_one] at h1
  have h2 := s2_le t
  have h3 := s2_le (t + 1)
  show 2 * t - s2 t ≤ 2 * (t + 1) - s2 (t + 1)
  omega

/-! ### `M(r)` -/

/-- The binary-digit-sum bound over an arbitrary field. -/
theorem ncrk_popcount_all : stmt_ncrk_popcount := ncrk_popcount_of ncrk_popcount_inf

/-- The set whose supremum is `M(r)`. -/
def MSet (r : ℕ) : Set ℕ :=
  {s | ∃ (K : Type) (_ : Field K) (n : Fin 1 → ℕ) (c b : ℕ) (L : MdMatrix K n (Fin c) (Fin b)),
    commRank L = r ∧ s = ncrkOver (AlgebraicClosure K) (Set.range (coeffMats L))}

theorem Mmax_eq (r : ℕ) : Mmax r = sSup (MSet r) := rfl

theorem MSet_le (r : ℕ) : ∀ s ∈ MSet r, s ≤ 2 * r - s2 r := by
  rintro s ⟨K, inst, n, c, b, L, hL, rfl⟩
  have h := ncrk_popcount_all K n c b L
  rw [hL] at h
  exact h

theorem MSet_bddAbove (r : ℕ) : BddAbove (MSet r) :=
  ⟨2 * r - s2 r, by intro s hs; exact MSet_le r s hs⟩

/-- `M(r) ≤ 2r − s_2(r)`. -/
theorem Mmax_le (r : ℕ) : Mmax r ≤ 2 * r - s2 r := by
  rw [Mmax_eq]
  exact csSup_le' (by intro s hs; exact MSet_le r s hs)

/-- Every `ℳ_1`-matrix `L` over a field `K` has `ncrk_{K̄}(L) ≤ M(CR(L))`. -/
theorem le_Mmax {K : Type} [Field K] {n : Fin 1 → ℕ} {c b : ℕ} (L : MdMatrix K n (Fin c) (Fin b)) :
    ncrkOver (AlgebraicClosure K) (Set.range (coeffMats L)) ≤ Mmax (commRank L) := by
  rw [Mmax_eq]
  exact le_csSup (MSet_bddAbove _) ⟨K, inferInstance, n, c, b, L, rfl, rfl⟩

open MvPolynomial in
/-- A nonzero `ℳ_d`-matrix has positive commutative rank. -/
theorem commRank_pos {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] (M : MdMatrix F n α β) (hM : M ≠ 0) : 0 < commRank M := by
  classical
  obtain ⟨a₀, h1⟩ := Function.ne_iff.mp hM
  obtain ⟨b₀, h2⟩ := Function.ne_iff.mp h1
  obtain ⟨j₀, h3⟩ := Function.ne_iff.mp h2
  set σ := (i : Fin d) × Fin (n i)
  let f : ((i : Fin d) → Fin (n i)) → σ →₀ ℕ := fun j => ∑ i, Finsupp.single (⟨i, j i⟩ : σ) 1
  have hval : ∀ (j : (i : Fin d) → Fin (n i)) (i : Fin d), f j ⟨i, j₀ i⟩ = if j i = j₀ i then 1 else 0 := by
    intro j i
    simp only [f, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (eq_of_heq (Sigma.mk.inj_iff.mp h1).2) h2
      · exact absurd (by rw [h2]) h1
      · rfl
    · intro i' _ hi'
      rw [Finsupp.single_apply, ite_eq_right (fun h => hi' (congrArg Sigma.fst h))]
    · simp
  have hinj : ∀ j, f j = f j₀ → j = j₀ := by
    intro j hj
    funext i
    have := congrArg (fun g => g ⟨i, j₀ i⟩) hj
    simp only [hval] at this
    by_contra hne
    simp [hne] at this
  have hprod : ∀ j : (i : Fin d) → Fin (n i), (∏ i, X (⟨i, j i⟩ : σ) : MvPolynomial σ F) = monomial (f j) 1 := by
    intro j
    simp only [f]
    rw [monomial_sum_one]
    rfl
  have hcoeff : (∑ j, C (M a₀ b₀ j) * ∏ i, X (⟨i, j i⟩ : σ) : MvPolynomial σ F).coeff (f j₀) = M a₀ b₀ j₀ := by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j₀]
    · rw [hprod, coeff_C_mul, coeff_monomial, ite_eq_left rfl, mul_one]
    · intro j _ hj
      rw [hprod, coeff_C_mul, coeff_monomial, ite_eq_right (fun h => hj (hinj j h)), mul_zero]
    · simp
  have hent : generic M a₀ b₀ ≠ 0 := by
    intro h0
    have hP : (∑ j, C (M a₀ b₀ j) * ∏ i, X (⟨i, j i⟩ : σ) : MvPolynomial σ F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))
      rw [map_zero]
      exact h0
    have := congrArg (fun p : MvPolynomial σ F => p.coeff (f j₀)) hP
    rw [hcoeff] at this
    exact h3 (by simpa using this)
  unfold commRank Matrix.rank
  apply (Module.finrank_pos_iff_exists_ne_zero).mpr
  refine ⟨⟨(generic M).mulVecLin (Pi.single b₀ 1), LinearMap.mem_range_self _ _⟩, ?_⟩
  intro h0
  apply hent
  have := congrFun (congrArg Subtype.val h0) a₀
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using this

theorem partitionRank_zero {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} {α β : Type} :
    partitionRank (0 : MdMatrix F n α β) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  exact ⟨fun l => l.elim0, fun l => l.elim0, by simp⟩

/-- `M(0) = 0`. -/
theorem Mmax_zero : Mmax 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [Mmax_eq]
  apply csSup_le'
  rintro s ⟨K, inst, n, c, b, L, hL, rfl⟩
  have hL0 : L = 0 := by
    by_contra h
    have := commRank_pos L h
    omega
  subst hL0
  apply Nat.le_of_eq
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨⊤, ⊥, ?_, ?_⟩
  · rintro A ⟨j, rfl⟩ u _
    rw [Submodule.mem_bot]
    ext i
    simp [coeffMats, Matrix.mulVec, dotProduct]
  · simp [finrank_top]

/-! ### The defect bound -/

theorem pair_bound (r x y : ℕ) (hr : 2 ≤ r) (hxy : x + y ≤ r) :
    min r (Mmax x) + min r (Mmax y) ≤ 2 * r - s2 r ∧ min r (Mmax x) + min r (Mmax y) ≤ 2 * r - 2 := by
  have hx := Mmax_le x
  have hy := Mmax_le y
  have hfy : fpop y ≤ fpop (r - x) := fpop_mono (by omega)
  unfold fpop at hfy
  have hs := s2_add_le x (r - x)
  have e : x + (r - x) = r := by omega
  rw [e] at hs
  have sx := s2_le x
  have sr := s2_le (r - x)
  have sy := s2_le y
  have m1 := min_le_right r (Mmax x)
  have m2 := min_le_right r (Mmax y)
  have m3 := min_le_left r (Mmax x)
  have m4 := min_le_left r (Mmax y)
  refine ⟨by omega, ?_⟩
  have z := Mmax_zero
  rcases Nat.eq_zero_or_pos x with hx0 | hx0
  · subst hx0
    omega
  · rcases Nat.eq_zero_or_pos y with hy0 | hy0
    · subst hy0
      omega
    · have p1 := s2_pos x hx0
      have p2 := s2_pos (r - x) (by omega)
      omega

/-- **Theorem 1.3(2)**, first defect bound: `δ_M(r) ≥ max(2, s_2(r))` for every `r ≥ 2`. -/
theorem deltaM_lb : stmt_deltaM_lb := by
  intro r hr
  show max 2 (s2 r) ≤ deltaM r
  have hS : ∀ xy ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun xy => xy.1 + xy.2 ≤ r),
      min r (Mmax xy.1) + min r (Mmax xy.2) ≤ 2 * r - s2 r ∧
        min r (Mmax xy.1) + min r (Mmax xy.2) ≤ 2 * r - 2 := by
    intro xy hxy
    rw [Finset.mem_filter] at hxy
    exact pair_bound r xy.1 xy.2 hr hxy.2
  have h1 : ((Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun xy => xy.1 + xy.2 ≤ r)).sup
      (fun xy => min r (Mmax xy.1) + min r (Mmax xy.2)) ≤ 2 * r - s2 r :=
    Finset.sup_le (fun xy hxy => (hS xy hxy).1)
  have h2 : ((Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun xy => xy.1 + xy.2 ≤ r)).sup
      (fun xy => min r (Mmax xy.1) + min r (Mmax xy.2)) ≤ 2 * r - 2 :=
    Finset.sup_le (fun xy hxy => (hS xy hxy).2)
  have hsr := s2_le r
  unfold deltaM
  apply max_le
  · omega
  · omega

/-! ### The upper bound `PR_F(M) ≤ 2^d CR(M)` over an infinite field -/

/-- For `d = 0` the matrix is constant: `PR_F(M) ≤ rank_F(M)`, by writing `M` along a basis of its column space. -/
theorem pr_le_rank_d0 {F : Type} [Field F] {n : Fin 0 → ℕ} {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] (M : MdMatrix F n α β) :
    partitionRank M ≤ (Matrix.of fun a b => M a b (fun i => i.elim0) : Matrix α β F).rank := by
  classical
  set N : Matrix α β F := Matrix.of fun a b => M a b (fun i => i.elim0) with hN
  let W := LinearMap.range N.mulVecLin
  let bW := Module.finBasis F W
  have hcol : ∀ b, N.mulVecLin (Pi.single b 1) ∈ W := fun b => LinearMap.mem_range_self _ _
  let coef : Fin (Module.finrank F W) → β → F := fun l b => bW.repr ⟨_, hcol b⟩ l
  have hdec : ∀ a b, N a b = ∑ l, (bW l : α → F) a * coef l b := by
    intro a b
    have h1 := congrArg (fun w : W => (w : α → F) a) (bW.sum_repr ⟨_, hcol b⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : N.mulVecLin (Pi.single b 1) a = N a b := by
      show (N *ᵥ Pi.single b 1) a = N a b
      rw [Matrix.mulVec_single_one]
      rfl
    rw [h2] at h1
    rw [← h1]
    exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
  have hj : ∀ j : (i : Fin 0) → Fin (n i), j = fun i => i.elim0 := fun j => funext fun i => i.elim0
  have hmem : Module.finrank F W ∈
      {R | ∃ P : Fin R → MdMatrix F n α β, (∀ l, IsPR1 (P l)) ∧ M = ∑ l, P l} := by
    refine ⟨fun l a b _ => (bW l : α → F) a * coef l b,
      fun l => ⟨∅, fun a _ => (bW l : α → F) a, fun b _ => coef l b, fun a b j => rfl⟩, ?_⟩
    funext a b j
    simp only [Finset.sum_apply]
    rw [hj j]
    exact hdec a b
  exact Nat.sInf_le hmem

/-- For `d = 0`, `rank_F(M) ≤ CR(M)`: `M` is its own evaluation, whose rank is at most `CR(M)` (`rank_evalAt_le`). -/
theorem rank_d0_le {F : Type} [Field F] {n : Fin 0 → ℕ} {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (M : MdMatrix F n α β) :
    (Matrix.of fun a b => M a b (fun i => i.elim0) : Matrix α β F).rank ≤ commRank M := by
  have h : evalAt M (fun i => i.elim0) = Matrix.of fun a b => M a b (fun i => i.elim0) := by
    ext a b
    simp only [evalAt, Matrix.of_apply, Fin.prod_univ_zero, mul_one]
    exact Fintype.sum_eq_single _ (fun j hj => absurd (funext fun i => i.elim0) hj)
  rw [← h]
  exact rank_evalAt_le M _

/-- [MZ26, Lemma 5.6] over infinite fields, from Theorem 1.3. -/
theorem mz26_ub_of (h : stmt_thm_pr_ub) : stmt_mz26_ub := by
  intro F _ _ d n α β _ _ _ _ M
  rcases Nat.lt_or_ge (commRank M) 2 with hr | hr
  · rcases (show commRank M = 0 ∨ commRank M = 1 by omega) with h0 | h1
    · have hM : M = 0 := by
        by_contra hM
        have := commRank_pos M hM
        omega
      subst hM
      rw [partitionRank_zero]
      exact Nat.zero_le _
    · rw [thm_cr_one F d n α β M h1, h1, Nat.mul_one]
      exact Nat.one_le_two_pow
  · rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with rfl | rfl | hd
    · rw [pow_zero, Nat.one_mul]
      exact (pr_le_rank_d0 M).trans (rank_d0_le M)
    · rw [pow_one]
      have key : partitionRank (Sup.reidx M (Fintype.equivFin α) (Fintype.equivFin β)) ≤
          2 * commRank (Sup.reidx M (Fintype.equivFin α) (Fintype.equivFin β)) := by
        obtain ⟨h1, h2⟩ := lem_field_invariance F n _ _ (Sup.reidx M (Fintype.equivFin α) (Fintype.equivFin β))
        have h3 := ncrk_popcount_all F n _ _ (Sup.reidx M (Fintype.equivFin α) (Fintype.equivFin β))
        rw [h1, h2]
        exact h3.trans (Nat.sub_le _ _)
      rwa [Sup.partitionRank_reidx, Sup.commRank_reidx] at key
    · obtain ⟨h2, h3⟩ := h F d n α β M hr (Or.inl inferInstance)
      rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | h3d
      · exact (h2 rfl).trans ((Nat.sub_le _ _).trans (by norm_num))
      · exact (h3 h3d).trans (Nat.sub_le _ _)

/-- **Theorem 1.1(2)**, the supremum over an infinite field, from its relative form and [MZ26, Lemma 5.6]. -/
theorem sup_eq_of (h3 : stmt_thm_tight_sup) (hmz : stmt_mz26_ub) : stmt_thm_sup_eq := by
  intro F _ _ d hd
  exact (h3 F d hd).2 inferInstance (hmz F)

end PrUb
end MLNC
