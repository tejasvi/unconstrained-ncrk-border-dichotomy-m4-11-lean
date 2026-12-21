import MLNC.PrPolyAux

/-!
# The polynomial decomposition (Theorem 1.3(2), core algebra)

Map the bordered-determinant identity `det(N₁₁) N₂₂ = N₂₁ adj(N₁₁) N₁₂` by the grading homomorphism `τ` to
`T = F[x][[t_1, …, t_d]]`. The constant coefficient of `τ(N₁₁)` is `M(p)₁₁ = I`, so `det τ(N₁₁)` is a unit and
`τ(N₂₂) = τ(N₂₁) · A⁻¹ · τ(N₁₂)` with `A⁻¹ := det⁻¹ adj τ(N₁₁)` of constant coefficient `I` (`exists_Ainv`). Writing
`τ(N₂₁) = ∑_S C_S t^{1_S}` and `τ(N₁₂) = ∑_{S'} B_{S'} t^{1_{S'}}`, the coefficient of `t^e` of the right side is
`∑ C_S [t^{e − 1_S − 1_{S'}}](A⁻¹) B_{S'}` over `1_S + 1_{S'} ≤ e` (`coeff_CAB`), while that of `τ(N₂₂)` is `D_S` for
`e = 1_S`. Since `C_∅ = B_∅ = 0`: at `e = 2e_i` only `S = S' = {i}` survives, so `C_{i} B_{i} = 0` (`part1`); at
`e = 1_{[d]}` only disjoint `S, S'` survive, giving `D = ∑_{∅ ≠ S ⊊ [d]} C_S Q̃_S` with
`Q̃_S = ∑_{S' ∩ S = ∅} [t^{1_{[d] ∖ (S ∪ S')}}](A⁻¹) B_{S'}`, and `Q̃_{[d] ∖ {i}} = B_{i}` (`part2`).
-/

namespace MLNC
namespace PrUb

open Matrix Finset

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} {r c b : ℕ}

theorem coeff_mono_mul_mono {σ R : Type} [CommSemiring R] (e u v : σ →₀ ℕ) (x y : R) (φ : MvPowerSeries σ R) :
    MvPowerSeries.coeff e (MvPowerSeries.monomial u x * φ * MvPowerSeries.monomial v y) =
      if u + v ≤ e then x * y * MvPowerSeries.coeff (e - (u + v)) φ else 0 := by
  rw [mul_right_comm, MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial_mul]

section Blocks

variable (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F)

theorem polyC_empty (heval : evalAt M p = Matrix.fromBlocks 1 0 0 0) (k : Fin c) (m : Fin r) :
    polyS ∅ (compS M p ∅ (Sum.inr k) (Sum.inl m)) = 0 := by
  rw [comp_empty, heval, fromBlocks_apply₂₁, Matrix.zero_apply, map_zero]

theorem polyB_empty (heval : evalAt M p = Matrix.fromBlocks 1 0 0 0) (m : Fin r) (l : Fin b) :
    polyS ∅ (compS M p ∅ (Sum.inl m) (Sum.inr l)) = 0 := by
  rw [comp_empty, heval, fromBlocks_apply₁₂, Matrix.zero_apply, map_zero]

theorem polyA_empty (heval : evalAt M p = Matrix.fromBlocks 1 0 0 0) (m m' : Fin r) :
    polyS ∅ (compS M p ∅ (Sum.inl m) (Sum.inl m')) = if m = m' then 1 else 0 := by
  rw [comp_empty, heval, fromBlocks_apply₁₁, one_apply]
  split_ifs <;> simp

/-- `τ(N₁₁)`. -/
noncomputable def Atau : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin d) (MvPolynomial ((i : Fin d) × Fin (n i)) F)) :=
  (shiftPoly M p).toBlocks₁₁.map tau

/-- `τ(N₁₂)`. -/
noncomputable def Btau : Matrix (Fin r) (Fin b) (MvPowerSeries (Fin d) (MvPolynomial ((i : Fin d) × Fin (n i)) F)) :=
  (shiftPoly M p).toBlocks₁₂.map tau

/-- `τ(N₂₁)`. -/
noncomputable def Ctau : Matrix (Fin c) (Fin r) (MvPowerSeries (Fin d) (MvPolynomial ((i : Fin d) × Fin (n i)) F)) :=
  (shiftPoly M p).toBlocks₂₁.map tau

/-- `τ(N₂₂)`. -/
noncomputable def Dtau : Matrix (Fin c) (Fin b) (MvPowerSeries (Fin d) (MvPolynomial ((i : Fin d) × Fin (n i)) F)) :=
  (shiftPoly M p).toBlocks₂₂.map tau

theorem mapped_identity
    (hid : (shiftPoly M p).toBlocks₁₁.det • (shiftPoly M p).toBlocks₂₂ =
      (shiftPoly M p).toBlocks₂₁ * (shiftPoly M p).toBlocks₁₁.adjugate * (shiftPoly M p).toBlocks₁₂) :
    (Atau M p).det • Dtau M p = Ctau M p * (Atau M p).adjugate * Btau M p := by
  have h1 : ((shiftPoly M p).toBlocks₁₁.det • (shiftPoly M p).toBlocks₂₂).map tau =
      ((shiftPoly M p).toBlocks₂₁ * (shiftPoly M p).toBlocks₁₁.adjugate * (shiftPoly M p).toBlocks₁₂).map tau := by
    rw [hid]
  rw [Matrix.map_mul, Matrix.map_mul] at h1
  have e1 : ((shiftPoly M p).toBlocks₁₁.det • (shiftPoly M p).toBlocks₂₂).map tau =
      tau ((shiftPoly M p).toBlocks₁₁.det) • (shiftPoly M p).toBlocks₂₂.map tau := by
    ext k l
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  have e2 : tau ((shiftPoly M p).toBlocks₁₁.det) = (Atau M p).det := RingHom.map_det tau _
  have e3 : (shiftPoly M p).toBlocks₁₁.adjugate.map tau = (Atau M p).adjugate := RingHom.map_adjugate tau _
  rw [e1, e2, e3] at h1
  exact h1

theorem const_Atau (heval : evalAt M p = Matrix.fromBlocks 1 0 0 0) :
    (Atau M p).map MvPowerSeries.constantCoeff = 1 := by
  refine Matrix.ext fun m m' => ?_
  show MvPowerSeries.constantCoeff (tau (shiftPoly M p (Sum.inl m) (Sum.inl m'))) = (1 : Matrix (Fin r) (Fin r) _) m m'
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_tau_shift,
    Fintype.sum_eq_single ∅ fun S hS => ite_eq_right fun h => hS (ind_eq_zero_iff.mp h.symm),
    ite_eq_left ind_empty.symm, polyA_empty M p heval, one_apply]

/-- **The formal inverse** of `τ(N₁₁)`. -/
theorem exists_Ainv (heval : evalAt M p = Matrix.fromBlocks 1 0 0 0)
    (hid : (shiftPoly M p).toBlocks₁₁.det • (shiftPoly M p).toBlocks₂₂ =
      (shiftPoly M p).toBlocks₂₁ * (shiftPoly M p).toBlocks₁₁.adjugate * (shiftPoly M p).toBlocks₁₂) :
    ∃ Ainv : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin d) (MvPolynomial ((i : Fin d) × Fin (n i)) F)),
      Dtau M p = Ctau M p * Ainv * Btau M p ∧
        ∀ m m', MvPowerSeries.coeff 0 (Ainv m m') = if m = m' then 1 else 0 := by
  have hT := mapped_identity M p hid
  have hdet : MvPowerSeries.constantCoeff (Atau M p).det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, const_Atau M p heval, det_one]
  have hu : IsUnit (Atau M p).det := MvPowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hdet]; exact isUnit_one)
  refine ⟨(↑hu.unit⁻¹ : MvPowerSeries (Fin d) (MvPolynomial ((i : Fin d) × Fin (n i)) F)) • (Atau M p).adjugate,
    ?_, fun m m' => ?_⟩
  · calc Dtau M p = (1 : MvPowerSeries (Fin d) (MvPolynomial ((i : Fin d) × Fin (n i)) F)) • Dtau M p :=
          (one_smul _ _).symm
      _ = ((↑hu.unit⁻¹ : MvPowerSeries (Fin d) (MvPolynomial ((i : Fin d) × Fin (n i)) F)) * (Atau M p).det) •
          Dtau M p := by rw [hu.val_inv_mul]
      _ = (↑hu.unit⁻¹ : MvPowerSeries (Fin d) (MvPolynomial ((i : Fin d) × Fin (n i)) F)) •
          ((Atau M p).det • Dtau M p) := mul_smul _ _ _
      _ = _ := by rw [hT, Matrix.mul_smul, Matrix.smul_mul]
  · have hinv : MvPowerSeries.constantCoeff
        (↑hu.unit⁻¹ : MvPowerSeries (Fin d) (MvPolynomial ((i : Fin d) × Fin (n i)) F)) = 1 := by
      have h := congrArg MvPowerSeries.constantCoeff hu.val_inv_mul
      rwa [map_mul, hdet, mul_one, map_one] at h
    have hadj := congrFun (congrFun (RingHom.map_adjugate MvPowerSeries.constantCoeff (Atau M p)) m) m'
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, const_Atau M p heval, adjugate_one] at hadj
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hinv, one_mul]
    rw [Matrix.map_apply] at hadj
    rw [hadj, one_apply]

/-- **The coefficients of `τ(N₂₁) · A⁻¹ · τ(N₁₂)`.** -/
theorem coeff_CAB (Ainv : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin d) (MvPolynomial ((i : Fin d) × Fin (n i)) F)))
    (e : Fin d →₀ ℕ) (k : Fin c) (l : Fin b) :
    MvPowerSeries.coeff e ((Ctau M p * Ainv * Btau M p) k l) =
      ∑ m', ∑ m, ∑ S, ∑ S₃, if ind S + ind S₃ ≤ e then
        polyS S (compS M p S (Sum.inr k) (Sum.inl m)) * polyS S₃ (compS M p S₃ (Sum.inl m') (Sum.inr l)) *
          MvPowerSeries.coeff (e - (ind S + ind S₃)) (Ainv m m') else 0 := by
  rw [Matrix.mul_apply, map_sum]
  refine sum_congr rfl fun m' _ => ?_
  rw [Matrix.mul_apply, sum_mul, map_sum]
  refine sum_congr rfl fun m _ => ?_
  have hC : Ctau M p k m = tau (shiftPoly M p (Sum.inr k) (Sum.inl m)) := rfl
  have hB : Btau M p m' l = tau (shiftPoly M p (Sum.inl m') (Sum.inr l)) := rfl
  rw [hC, hB, tau_shift, tau_shift, sum_mul, sum_mul, map_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum, map_sum]
  refine sum_congr rfl fun S₃ _ => ?_
  exact coeff_mono_mul_mono _ _ _ _ _ _

/-- **`C_{i} B_{i} = 0`.** -/
theorem part1 (heval : evalAt M p = Matrix.fromBlocks 1 0 0 0)
    (Ainv : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin d) (MvPolynomial ((i : Fin d) × Fin (n i)) F)))
    (hD : Dtau M p = Ctau M p * Ainv * Btau M p)
    (h0 : ∀ m m', MvPowerSeries.coeff 0 (Ainv m m') = if m = m' then 1 else 0) (i : Fin d) :
    polyC M p {i} * polyB M p {i} = 0 := by
  refine Matrix.ext fun k l => ?_
  have h := congrArg (fun X => MvPowerSeries.coeff (2 • Finsupp.single i 1) (X k l)) hD
  have hL : MvPowerSeries.coeff (2 • Finsupp.single i 1) (Dtau M p k l) = 0 := by
    show MvPowerSeries.coeff _ (tau (shiftPoly M p (Sum.inr k) (Sum.inr l))) = 0
    rw [coeff_tau_shift]
    exact sum_eq_zero fun S _ => ite_eq_right (ind_ne_two S i)
  rw [hL, coeff_CAB] at h
  have hpt : ∀ (m' m : Fin r) (S S₃ : Finset (Fin d)),
      (if ind S + ind S₃ ≤ 2 • Finsupp.single i 1 then
        polyS S (compS M p S (Sum.inr k) (Sum.inl m)) * polyS S₃ (compS M p S₃ (Sum.inl m') (Sum.inr l)) *
          MvPowerSeries.coeff (2 • Finsupp.single i 1 - (ind S + ind S₃)) (Ainv m m') else 0) =
      if S = {i} ∧ S₃ = {i} then
        polyS {i} (compS M p {i} (Sum.inr k) (Sum.inl m)) * polyS {i} (compS M p {i} (Sum.inl m') (Sum.inr l)) *
          (if m = m' then 1 else 0) else 0 := by
    intro m' m S S₃
    by_cases hS : S = {i} ∧ S₃ = {i}
    · obtain ⟨rfl, rfl⟩ := hS
      rw [ite_eq_left (le_of_eq (ind_two i)), ind_two, tsub_self, h0, ite_eq_left (And.intro rfl rfl)]
    · rw [ite_eq_right hS]
      by_cases hS0 : S = ∅
      · subst hS0
        rw [polyC_empty M p heval]
        simp
      by_cases hS30 : S₃ = ∅
      · subst hS30
        rw [polyB_empty M p heval]
        simp
      exact ite_eq_right fun hle => hS (ind_le_two hle hS0 hS30)
  have hsum : ∀ m' m : Fin r, (∑ S, ∑ S₃, if ind S + ind S₃ ≤ 2 • Finsupp.single i 1 then
        polyS S (compS M p S (Sum.inr k) (Sum.inl m)) * polyS S₃ (compS M p S₃ (Sum.inl m') (Sum.inr l)) *
          MvPowerSeries.coeff (2 • Finsupp.single i 1 - (ind S + ind S₃)) (Ainv m m') else 0) =
      polyS {i} (compS M p {i} (Sum.inr k) (Sum.inl m)) * polyS {i} (compS M p {i} (Sum.inl m') (Sum.inr l)) *
        (if m = m' then 1 else 0) := by
    intro m' m
    simp only [hpt m' m]
    rw [Fintype.sum_eq_single {i} (fun S hS => sum_eq_zero fun S₃ _ => ite_eq_right fun h => hS h.1),
      Fintype.sum_eq_single {i} (fun S₃ hS₃ => ite_eq_right fun h => hS₃ h.2), ite_eq_left (And.intro rfl rfl)]
  rw [sum_congr rfl fun m' _ => sum_congr rfl fun m _ => hsum m' m] at h
  have hfin : (∑ m' : Fin r, ∑ m : Fin r, polyS {i} (compS M p {i} (Sum.inr k) (Sum.inl m)) *
      polyS {i} (compS M p {i} (Sum.inl m') (Sum.inr l)) * (if m = m' then 1 else 0)) =
      ∑ m, polyS {i} (compS M p {i} (Sum.inr k) (Sum.inl m)) * polyS {i} (compS M p {i} (Sum.inl m) (Sum.inr l)) := by
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, ite_eq_left (mem_univ m)]
  rw [Matrix.mul_apply, Matrix.zero_apply]
  show (∑ m, polyS {i} (compS M p {i} (Sum.inr k) (Sum.inl m)) * polyS {i} (compS M p {i} (Sum.inl m) (Sum.inr l))) = 0
  rw [← hfin]
  exact h.symm

theorem sum_reorder {α β γ δ R : Type} [AddCommMonoid R] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → R) : ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ b, ∑ e, ∑ a, f a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ b, ∑ a, ∑ c, ∑ e, f a b c e := sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ e, f a b c e := sum_congr rfl fun b _ => sum_comm
    _ = ∑ b, ∑ c, ∑ e, ∑ a, f a b c e := sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_comm
    _ = ∑ c, ∑ b, ∑ e, ∑ a, f a b c e := sum_comm

/-- **`D = ∑_{∅ ≠ S ⊊ [d]} C_S Q̃_S` with `Q̃_{[d] ∖ {i}} = B_{i}`.** -/
theorem part2 (heval : evalAt M p = Matrix.fromBlocks 1 0 0 0)
    (Ainv : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin d) (MvPolynomial ((i : Fin d) × Fin (n i)) F)))
    (hD : Dtau M p = Ctau M p * Ainv * Btau M p)
    (h0 : ∀ m m', MvPowerSeries.coeff 0 (Ainv m m') = if m = m' then 1 else 0) :
    ∃ Qt : Finset (Fin d) → Matrix (Fin r) (Fin b) (MvPolynomial ((i : Fin d) × Fin (n i)) F),
      (∀ i : Fin d, Qt (univ.erase i) = polyB M p {i}) ∧
      polyD M p = ∑ S ∈ univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ), polyC M p S * Qt S := by
  refine ⟨fun S => Matrix.of fun m l => ∑ S₃, if Disjoint S S₃ then ∑ m',
    MvPowerSeries.coeff (ind univ - (ind S + ind S₃)) (Ainv m m') * polyS S₃ (compS M p S₃ (Sum.inl m') (Sum.inr l))
    else 0, fun i => ?_, ?_⟩
  · refine Matrix.ext fun m l => ?_
    simp only [polyB, Matrix.of_apply]
    rw [Fintype.sum_eq_single {i}]
    · rw [ite_eq_left (disjoint_singleton_right.mpr (notMem_erase i univ)), ind_erase_add, tsub_self]
      simp only [h0, ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq, ite_eq_left (mem_univ m)]
    · intro S₃ hS₃
      split_ifs with hdis
      · have hsub : S₃ ⊆ {i} := fun x hx => by
          have hx' := disjoint_right.mp hdis hx
          rw [mem_erase] at hx'
          exact mem_singleton.mpr (by_contra fun hne => hx' ⟨hne, mem_univ x⟩)
        rcases subset_singleton_iff.mp hsub with h | h
        · subst h
          simp only [polyB_empty M p heval, mul_zero, sum_const_zero]
        · exact absurd h hS₃
      · rfl
  · refine Matrix.ext fun k l => ?_
    have h := congrArg (fun X => MvPowerSeries.coeff (ind univ) (X k l)) hD
    have hL : MvPowerSeries.coeff (ind univ) (Dtau M p k l) =
        polyS univ (compS M p univ (Sum.inr k) (Sum.inr l)) := by
      show MvPowerSeries.coeff _ (tau (shiftPoly M p (Sum.inr k) (Sum.inr l))) = _
      rw [coeff_tau_shift, Fintype.sum_eq_single univ fun S hS => ite_eq_right fun h => hS (ind_inj h).symm,
        ite_eq_left rfl]
    rw [hL, coeff_CAB] at h
    simp only [polyD, polyC, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply]
    rw [h]
    have hg : ∀ (m' m : Fin r) (S S₃ : Finset (Fin d)), (if ind S + ind S₃ ≤ ind univ then
        polyS S (compS M p S (Sum.inr k) (Sum.inl m)) * polyS S₃ (compS M p S₃ (Sum.inl m') (Sum.inr l)) *
          MvPowerSeries.coeff (ind univ - (ind S + ind S₃)) (Ainv m m') else 0) =
        if Disjoint S S₃ then polyS S (compS M p S (Sum.inr k) (Sum.inl m)) *
          (MvPowerSeries.coeff (ind univ - (ind S + ind S₃)) (Ainv m m') *
            polyS S₃ (compS M p S₃ (Sum.inl m') (Sum.inr l))) else 0 := by
      intro m' m S S₃
      by_cases hdis : Disjoint S S₃
      · rw [ite_eq_left (ind_le_iff.mpr hdis), ite_eq_left hdis]
        ring
      · rw [ite_eq_right (fun h => hdis (ind_le_iff.mp h)), ite_eq_right hdis]
    have hT : ∀ (S : Finset (Fin d)) (m : Fin r), polyS S (compS M p S (Sum.inr k) (Sum.inl m)) *
        (∑ S₃, if Disjoint S S₃ then ∑ m', MvPowerSeries.coeff (ind univ - (ind S + ind S₃)) (Ainv m m') *
          polyS S₃ (compS M p S₃ (Sum.inl m') (Sum.inr l)) else 0) =
        ∑ S₃, ∑ m', if Disjoint S S₃ then polyS S (compS M p S (Sum.inr k) (Sum.inl m)) *
          (MvPowerSeries.coeff (ind univ - (ind S + ind S₃)) (Ainv m m') *
            polyS S₃ (compS M p S₃ (Sum.inl m') (Sum.inr l))) else 0 := by
      intro S m
      rw [mul_sum]
      refine sum_congr rfl fun S₃ _ => ?_
      split_ifs with hd
      · rw [mul_sum]
      · rw [mul_zero, sum_const_zero]
    simp only [hg, hT]
    rw [sum_subset (filter_subset _ univ) ?_]
    · exact sum_reorder _
    · intro S _ hS
      rw [mem_filter] at hS
      rcases not_and_or.mp (fun h => hS ⟨mem_univ S, h⟩) with h | h
      · rw [not_not] at h
        subst h
        refine sum_eq_zero fun m _ => sum_eq_zero fun S₃ _ => sum_eq_zero fun m' _ => ?_
        rw [polyC_empty M p heval, zero_mul, ite_self]
      · rw [not_not] at h
        subst h
        refine sum_eq_zero fun m _ => sum_eq_zero fun S₃ _ => sum_eq_zero fun m' _ => ?_
        split_ifs with hd
        · rw [eq_empty_of_forall_notMem fun x hx => disjoint_left.mp hd (mem_univ x) hx,
            polyB_empty M p heval, mul_zero, mul_zero]
        · rfl

end Blocks

/-- **The polynomial decomposition** (Theorem 1.3(2), core algebra). -/
theorem poly_decomp : stmt_poly_decomp := by
  intro F _ d n r c b M p heval hid
  obtain ⟨Ainv, hD, h0⟩ := exists_Ainv M p heval hid
  exact ⟨fun i => part1 M p heval Ainv hD h0 i, part2 M p heval Ainv hD h0⟩

end PrUb
end MLNC
