import MLNC.CrOneAux

/-!
# Theorem 1.3(1): commutative rank one implies partition rank one

Let `M` be an `ℳ_d`-matrix with entries `P_{ab} = ∑_j M_{abj} x^j ∈ F[x]` and `CR(M) = 1`. Then `M ≠ 0` and every
`2 × 2` minor vanishes: `P_{ab} P_{a'b'} = P_{ab'} P_{a'b}`. Fix `P_{a₀b₀} ≠ 0`, and let `g` be a common divisor of
the column `(P_{ab₀})_a` of maximal total degree, `P_{ab₀} = g ũ_a`. The `ũ_a` have no common prime factor, and
`P_{ab} ũ_{a₀} = ũ_a P_{a₀b}`, so `ũ_{a₀} ∣ P_{a₀b}`, `P_{a₀b} = ũ_{a₀} ṽ_b` and `P_{ab} = ũ_a ṽ_b`. Since `g`
divides the multilinear `P_{a₀b₀}`, it is homogeneous of mode degree `0` or `1` in each mode; with `S` the modes of
degree `0`, every `ũ_a` is multilinear in the modes `S` and every `ṽ_b` in the complement. Comparing coefficients
of `x^j` gives `M_{abj} = u_a(j|_S) v_b(j|_{S̄})`, so `M` has partition rank one.
-/

namespace MLNC

open MvPolynomial Finset Matrix

namespace CR

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} {α β : Type}

/-- The entries of an `ℳ_d`-matrix as polynomials. -/
noncomputable def Pm (M : MdMatrix F n α β) (a : α) (b : β) : MvPolynomial (Var n) F :=
  ∑ j, monomial (mono j) (M a b j)

theorem generic_eq (M : MdMatrix F n α β) (a : α) (b : β) :
    generic M a b = algebraMap (MvPolynomial (Var n) F) _ (Pm M a b) := by
  simp only [generic, Pm, monomial_mono]

theorem coeff_Pm (M : MdMatrix F n α β) (a : α) (b : β) (j : (i : Fin d) → Fin (n i)) :
    (Pm M a b).coeff (mono j) = M a b j := by
  classical
  rw [Pm, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    exact ite_eq_right fun h => hj' (mono_injective h)
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem homDeg_Pm (M : MdMatrix F n α β) (a : α) (b : β) (i : Fin d) : HomDeg i 1 (Pm M a b) := by
  classical
  refine homDeg_of_coeff fun m hm => ?_
  rw [Pm, coeff_sum] at hm
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  simp only [coeff_monomial] at hj
  by_cases hjm : mono j = m
  · rw [← hjm, degI_mono]
  · exact absurd (ite_eq_right hjm) hj

theorem minors_of_commRank [Fintype β] (M : MdMatrix F n α β) (h : commRank M ≤ 1) (a a' : α) (b b' : β) :
    Pm M a b * Pm M a' b' = Pm M a b' * Pm M a' b := by
  have hsub := Matrix.rank_submatrix_le (generic M) ![a, a'] ![b, b']
  have hdet : ((generic M).submatrix ![a, a'] ![b, b']).det = 0 := by
    by_contra hne
    have hu : IsUnit ((generic M).submatrix ![a, a'] ![b, b']) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne)
    have h2 := Matrix.rank_of_isUnit _ hu
    rw [Fintype.card_fin] at h2
    unfold commRank at h
    omega
  rw [Matrix.det_fin_two] at hdet
  simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, generic_eq] at hdet
  apply IsFractionRing.injective (MvPolynomial (Var n) F) (FractionRing (MvPolynomial (Var n) F))
  rw [map_mul, map_mul]
  linear_combination hdet

theorem exists_ne_zero_of_commRank [Fintype β] (M : MdMatrix F n α β) (h : commRank M = 1) : ∃ a b, Pm M a b ≠ 0 := by
  by_contra hcon
  have hall : ∀ a b, Pm M a b = 0 := fun a b => not_not.1 fun hne => hcon ⟨a, b, hne⟩
  have hz : generic M = 0 := by
    ext a b
    rw [generic_eq, hall, map_zero]
    rfl
  rw [commRank, hz, Matrix.rank_zero] at h
  exact zero_ne_one h

theorem isPR1_of_minors (M : MdMatrix F n α β) (hmin : ∀ a a' b b', Pm M a b * Pm M a' b' = Pm M a b' * Pm M a' b)
    (a0 : α) (b0 : β) (h0 : Pm M a0 b0 ≠ 0) : IsPR1 M := by
  classical
  obtain ⟨g, hg, hmax⟩ := exists_maxDvd (fun a => Pm M a b0) a0 h0
  have hg' : ∀ a, g ∣ Pm M a b0 := hg
  have hmax' : ∀ p : MvPolynomial (Var n) F, Prime p → ∃ a, ¬p * g ∣ Pm M a b0 := hmax
  choose ut hut using hg'
  have hg0 : g ≠ 0 := by
    intro h
    apply h0
    rw [hut a0, h, zero_mul]
  have hu0 : ut a0 ≠ 0 := by
    intro h
    apply h0
    rw [hut a0, h, mul_zero]
  have hcop : ∀ p : MvPolynomial (Var n) F, Prime p → ∃ a, ¬p ∣ ut a := by
    intro p hp
    obtain ⟨a, ha⟩ := hmax' p hp
    refine ⟨a, fun hd => ha ?_⟩
    rw [hut a, mul_comm p g]
    exact mul_dvd_mul_left g hd
  have hrel : ∀ a b, Pm M a b * ut a0 = ut a * Pm M a0 b := by
    intro a b
    have h1 := hmin a a0 b b0
    rw [hut a0, hut a] at h1
    apply mul_left_cancel₀ hg0
    linear_combination h1
  have hdiv : ∀ b, ut a0 ∣ Pm M a0 b := fun b =>
    dvd_of_forall_dvd_mul ut a0 hu0 hcop (ut a0) (Pm M a0 b) fun a => ⟨Pm M a b, by rw [← hrel a b]; ring⟩
  choose vt hvt using hdiv
  have hfac : ∀ a b, Pm M a b = ut a * vt b := by
    intro a b
    apply mul_right_cancel₀ hu0
    rw [hrel a b, hvt b]
    ring
  have hgdeg : ∀ i, ∃ e, e ≤ 1 ∧ HomDeg i e g ∧ HomDeg i (1 - e) (ut a0) := by
    intro i
    have h1 := homDeg_Pm M a0 b0 i
    rw [hut a0] at h1
    exact homDeg_of_mul (by rw [← hut a0]; exact h0) h1
  choose eg heg1 hegg _ using hgdeg
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin d), ∀ i, i ∈ S ↔ eg i = 0 :=
    ⟨Finset.univ.filter fun i => eg i = 0, fun i => by simp⟩
  have hut_deg : ∀ a i, HomDeg i (if i ∈ S then 1 else 0) (ut a) := by
    intro a i
    have h1 : HomDeg i (1 - eg i) (ut a) := by
      by_cases hz : ut a = 0
      · rw [hz]
        exact homDeg_zero _ _
      · have h2 := homDeg_Pm M a b0 i
        rw [hut a] at h2
        exact homDeg_cancel hg0 (hegg i) h2 (heg1 i)
    convert h1 using 2
    have := heg1 i
    by_cases h : i ∈ S
    · rw [ite_eq_left h, (hS i).1 h]
    · rw [ite_eq_right h]
      have : eg i ≠ 0 := fun h' => h ((hS i).2 h')
      omega
  have hvt_deg : ∀ b i, HomDeg i (if i ∈ S then 0 else 1) (vt b) := by
    intro b i
    have h1 := homDeg_Pm M a0 b i
    rw [hvt b] at h1
    have h2 := homDeg_cancel hu0 (hut_deg a0 i) h1 (by split_ifs <;> omega)
    convert h2 using 2
    split_ifs <;> rfl
  have hut_coeff : ∀ a m, (ut a).coeff m ≠ 0 → ∀ i, degI i m = if i ∈ S then 1 else 0 :=
    fun a m hm i => by
      by_contra hne
      exact hm (coeff_eq_zero_of_homDeg (hut_deg a i) hne)
  have hvt_coeff : ∀ b m, (vt b).coeff m ≠ 0 → ∀ i, degI i m = if i ∈ S then 0 else 1 :=
    fun b m hm i => by
      by_contra hne
      exact hm (coeff_eq_zero_of_homDeg (hvt_deg b i) hne)
  refine ⟨S, fun a js => (ut a).coeff (monoP (· ∈ S) js), fun b js => (vt b).coeff (monoP (· ∉ S) js), ?_⟩
  intro a b j
  rw [← coeff_Pm M a b j, hfac a b, coeff_mul,
    Finset.sum_eq_single (monoP (· ∈ S) (fun i => j i.1), monoP (· ∉ S) (fun i => j i.1))]
  · intro x hx hne
    by_contra hprod
    have h1 : (ut a).coeff x.1 ≠ 0 := left_ne_zero_of_mul hprod
    have h2 : (vt b).coeff x.2 ≠ 0 := right_ne_zero_of_mul hprod
    have hsum : x.1 + x.2 = mono j := Finset.mem_antidiagonal.1 hx
    have e1 := eq_monoP_of_add (· ∈ S) j x.1 x.2 hsum (hut_coeff a x.1 h1)
    have e2 := eq_monoP_of_add (· ∉ S) j x.2 x.1 (by rw [add_comm]; exact hsum)
      fun i => by rw [hvt_coeff b x.2 h2 i, ite_not]
    exact hne (Prod.ext e1 e2)
  · intro hn
    exfalso
    apply hn
    rw [Finset.mem_antidiagonal]
    exact monoP_add_monoP (· ∈ S) j

theorem partitionRank_eq_one (M : MdMatrix F n α β) (h1 : IsPR1 M) (h0 : M ≠ 0) : partitionRank M = 1 := by
  have hmem : 1 ∈ {R | ∃ P : Fin R → MdMatrix F n α β, (∀ l, IsPR1 (P l)) ∧ M = ∑ l, P l} :=
    ⟨fun _ => M, fun _ => h1, by simp⟩
  have hnot : 0 ∉ {R | ∃ P : Fin R → MdMatrix F n α β, (∀ l, IsPR1 (P l)) ∧ M = ∑ l, P l} := by
    rintro ⟨P, -, hP⟩
    exact h0 (by simpa using hP)
  unfold partitionRank
  refine le_antisymm (Nat.sInf_le hmem) (Nat.one_le_iff_ne_zero.2 fun hz => hnot ?_)
  have := Nat.sInf_mem ⟨1, hmem⟩
  rwa [hz] at this

end CR

/-- **Theorem 1.3(1)**: an `ℳ_d`-matrix with `CR(M) = 1` has `PR_F(M) = 1`. -/
theorem thm_cr_one : stmt_thm_cr_one := by
  intro F _ d n α β _ _ _ _ M hCR
  obtain ⟨a0, b0, h0⟩ := CR.exists_ne_zero_of_commRank M hCR
  have hM0 : M ≠ 0 := by
    intro h
    apply h0
    simp [CR.Pm, h]
  exact CR.partitionRank_eq_one M (CR.isPR1_of_minors M (CR.minors_of_commRank M hCR.le) a0 b0 h0) hM0

end MLNC
