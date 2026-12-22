/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.Statements
import PaperIV.Rig4Gen
import PaperIV.Rig4F
import TensorRanksII.NcrkBlock

/-!
# Lemma 2.1 (Laurent-series rank lemma) and its pencil form

For matrices `N₀, N₁` over `K`, let `N̄₁ : ker N₀ → K^m / im N₀` be the induced map (`indMap`). Write
`c₀ = rank N₀` and `m' = rank N̄₁` (`indRank`).
* `exists_FE`: there are `F`, `E` with `F N₀ E = diag(I_{c₀}, 0)` and `F N₁ E = [[A, 0], [C, I_{m'}]]`.
  - The columns of `E` are preimages of a basis of `im N₀`, followed by lifts to `ker N₀` of a basis of `im N̄₁`.
  - `F` is a left inverse of the independent family made of that basis of `im N₀` and the `N₁`-images of the lifts.
* `pencil_rank` (pencil form, used for Proposition 2.2): over an infinite field,
  `rank(N₀ + ε N₁) ≥ c₀ + m'` for all but finitely many `ε`, because
  `det(F (N₀ + ε N₁) E) = det(1 + ε A) · ε^{m'}`.
* `laurent_rank` (**Lemma 2.1**): for `S ∈ Mat(K⟦X⟧)`, put `N₀ = S mod X` and `N₁ = coeff₁ S`. Then
  `F S E = diag(I, 0) + X W` with `W ≡ [[A, 0], [C, I]] (mod X)`. Its determinant is `X^{m'} · g` with
  `g(0) = det [[1, 0], [C, 1]] = 1`. So the `(c₀ + m')`-minor is nonzero in `K⟦X⟧ ⊆ K⸨X⸩`, and `σ ≥ c₀ + m'`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVII

variable {K : Type*} [Field K]

section FE

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The map `ker N₀ → K^m / im N₀` induced by `N₁`. -/
noncomputable def indMap (N₀ N₁ : Matrix m n K) :
    LinearMap.ker N₀.mulVecLin →ₗ[K] (m → K) ⧸ LinearMap.range N₀.mulVecLin :=
  (LinearMap.range N₀.mulVecLin).mkQ ∘ₗ N₁.mulVecLin ∘ₗ (LinearMap.ker N₀.mulVecLin).subtype

/-- The rank of the induced map `indMap N₀ N₁`. -/
noncomputable abbrev indRank (N₀ N₁ : Matrix m n K) : ℕ := finrank K (LinearMap.range (indMap N₀ N₁))

omit [DecidableEq m] in
lemma entry_eq_mulVec_single {α : Type*} (M : Matrix α n K) (t : α) (s : n) :
    M t s = (M *ᵥ Pi.single s 1) t := by
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

omit [DecidableEq n] in
/-- **Normal form of the pair `(N₀, N₁)`**: `F N₀ E = diag(I_{c₀}, 0)` and `F N₁ E = [[A, 0], [C, I_{m'}]]`. -/
theorem exists_FE (N₀ N₁ : Matrix m n K) :
    ∃ (F : Matrix (Fin N₀.rank ⊕ Fin (indRank N₀ N₁)) m K)
      (E : Matrix n (Fin N₀.rank ⊕ Fin (indRank N₀ N₁)) K)
      (A : Matrix (Fin N₀.rank) (Fin N₀.rank) K) (C : Matrix (Fin (indRank N₀ N₁)) (Fin N₀.rank) K),
      F * N₀ * E = Matrix.fromBlocks 1 0 0 0 ∧ F * N₁ * E = Matrix.fromBlocks A 0 C 1 := by
  classical
  set R0 := LinearMap.range N₀.mulVecLin with hR0
  let bR : Basis (Fin N₀.rank) K R0 := Module.finBasis K R0
  let bD : Basis (Fin (indRank N₀ N₁)) K (LinearMap.range (indMap N₀ N₁)) := Module.finBasis K _
  have hbR : ∀ i, ∃ y : n → K, N₀ *ᵥ y = (bR i : m → K) := fun i => by
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (bR i).2
    exact ⟨y, hy⟩
  choose e he using hbR
  have hbD : ∀ j, ∃ w : LinearMap.ker N₀.mulVecLin, indMap N₀ N₁ w = (bD j : _) := fun j =>
    LinearMap.mem_range.mp (bD j).2
  choose w hw using hbD
  have hwk : ∀ j, N₀ *ᵥ (w j : n → K) = 0 := fun j => (w j).2
  have hwD : ∀ j, R0.mkQ (N₁ *ᵥ (w j : n → K)) = (bD j : (m → K) ⧸ R0) := fun j => hw j
  let col : Fin N₀.rank ⊕ Fin (indRank N₀ N₁) → (m → K) :=
    Sum.elim (fun i => (bR i : m → K)) (fun j => N₁ *ᵥ (w j : n → K))
  let G0 : Matrix m (Fin N₀.rank ⊕ Fin (indRank N₀ N₁)) K := Matrix.of fun r s => col s r
  have hG0 : ∀ v, G0 *ᵥ v = ∑ s, v s • col s := by
    intro v
    ext r
    simp only [G0, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hker : LinearMap.ker G0.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    rw [Matrix.mulVecLin_apply, hG0, Fintype.sum_sum_type] at hv
    simp only [col, Sum.elim_inl, Sum.elim_inr] at hv
    have h2 : ∀ j, v (Sum.inr j) = 0 := by
      have hq := congrArg R0.mkQ hv
      rw [map_add, map_sum, map_sum, map_zero] at hq
      have h0 : ∀ i, R0.mkQ (v (Sum.inl i) • (bR i : m → K)) = 0 := fun i => by
        rw [map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R0).mpr (bR i).2, smul_zero]
      simp only [h0, Finset.sum_const_zero, zero_add, map_smul, hwD] at hq
      have hq' : ∑ j, v (Sum.inr j) • bD j = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simpa only [Submodule.coe_smul, Submodule.coe_zero] using hq
      exact fun j => Fintype.linearIndependent_iff.mp bD.linearIndependent _ hq' j
    have h1 : ∀ i, v (Sum.inl i) = 0 := by
      simp only [h2, zero_smul, Finset.sum_const_zero, add_zero] at hv
      have hv' : ∑ i, v (Sum.inl i) • bR i = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simpa only [Submodule.coe_smul, Submodule.coe_zero] using hv
      exact fun i => Fintype.linearIndependent_iff.mp bR.linearIndependent _ hv' i
    funext s
    cases s with
    | inl i => exact h1 i
    | inr j => exact h2 j
  obtain ⟨F, hF⟩ := exists_leftInv_mat hker
  let E : Matrix n (Fin N₀.rank ⊕ Fin (indRank N₀ N₁)) K :=
    Matrix.of fun c s => Sum.elim (fun i => e i c) (fun j => (w j : n → K) c) s
  have hEl : ∀ i, E *ᵥ Pi.single (Sum.inl i) 1 = e i := fun i => by
    rw [Matrix.mulVec_single_one]; ext c; simp [E]
  have hEr : ∀ j, E *ᵥ Pi.single (Sum.inr j) 1 = (w j : n → K) := fun j => by
    rw [Matrix.mulVec_single_one]; ext c; simp [E]
  have hFc : ∀ s, F *ᵥ col s = Pi.single s 1 := by
    intro s
    have hc : col s = G0 *ᵥ Pi.single s 1 := by
      rw [Matrix.mulVec_single_one]; ext r; simp [G0]
    rw [hc, Matrix.mulVec_mulVec, hF, Matrix.one_mulVec]
  have hentry : ∀ (M : Matrix m n K) t s,
      (F * M * E) t s = (F *ᵥ (M *ᵥ (E *ᵥ Pi.single s 1))) t := by
    intro M t s
    rw [entry_eq_mulVec_single (F * M * E) t s, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine ⟨F, E, (F * N₁ * E).toBlocks₁₁, (F * N₁ * E).toBlocks₂₁, ?_, ?_⟩
  · ext t s
    rw [hentry]
    cases s with
    | inl i =>
      rw [hEl, he i]
      have := hFc (Sum.inl i)
      simp only [col, Sum.elim_inl] at this
      rw [this]
      cases t with
      | inl i' => simp [Pi.single_apply, Matrix.one_apply]
      | inr j' => simp
    | inr j =>
      rw [hEr, hwk j, Matrix.mulVec_zero]
      cases t with
      | inl i' => simp
      | inr j' => simp
  · conv_lhs => rw [← Matrix.fromBlocks_toBlocks (F * N₁ * E)]
    have hr : ∀ j t, (F * N₁ * E) t (Sum.inr j) =
        (Pi.single (Sum.inr j) (1 : K) : Fin N₀.rank ⊕ Fin (indRank N₀ N₁) → K) t := by
      intro j t
      rw [hentry, hEr]
      have := hFc (Sum.inr j)
      simp only [col, Sum.elim_inr] at this
      rw [this]
    congr 1
    · ext i j
      simp only [Matrix.toBlocks₁₂, Matrix.of_apply, hr, Matrix.zero_apply]
      simp
    · ext i j
      simp only [Matrix.toBlocks₂₂, Matrix.of_apply, hr]
      simp [Pi.single_apply, Matrix.one_apply]

omit [DecidableEq n] in
/-- **Pencil form of Lemma 2.1**: over an infinite field, `rank(N₀ + ε N₁) ≥ rank N₀ + rank N̄₁` for all but
finitely many `ε`. -/
theorem pencil_rank [Infinite K] (N₀ N₁ : Matrix m n K) :
    {ε : K | ¬ N₀.rank + indRank N₀ N₁ ≤ (N₀ + ε • N₁).rank}.Finite := by
  classical
  obtain ⟨F, E, A, C, h0, h1⟩ := exists_FE N₀ N₁
  set p : Polynomial K := (1 + (Polynomial.X : Polynomial K) • A.map Polynomial.C).det with hp
  have hp0 : p ≠ 0 := by
    intro h
    have h' := eval_det_one_add_X_smul A 0
    rw [← hp, h, Polynomial.eval_zero, zero_smul, add_zero, Matrix.det_one] at h'
    exact zero_ne_one h'
  refine ((Set.finite_singleton (0 : K)).union (p.roots.toFinset.finite_toSet)).subset ?_
  intro ε hε
  by_contra hne
  simp only [Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, Multiset.mem_toFinset,
    not_or] at hne
  obtain ⟨hε0, hroot⟩ := hne
  rw [Polynomial.mem_roots hp0, Polynomial.IsRoot.def] at hroot
  apply hε
  have hM : F * (N₀ + ε • N₁) * E = Matrix.fromBlocks (1 + ε • A) 0 (ε • C) (ε • 1) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h0, h1,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    simp
  have hdet : (F * (N₀ + ε • N₁) * E).det ≠ 0 := by
    rw [hM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one]
    refine mul_ne_zero ?_ (pow_ne_zero _ hε0)
    rwa [← eval_det_one_add_X_smul]
  have h := Matrix.rank_of_det_ne_zero hdet
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  calc N₀.rank + indRank N₀ N₁ = (F * (N₀ + ε • N₁) * E).rank := h.symm
    _ ≤ (F * (N₀ + ε • N₁)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (N₀ + ε • N₁).rank := Matrix.rank_mul_le_right _ _

end FE

section Laurent

/-- `S = (S mod X) + X · shift(S)`, entrywise. -/
lemma shift_decomp {m₁ m₂ : Type*} (S : Matrix m₁ m₂ (PowerSeries K)) :
    S = (S.map (PowerSeries.constantCoeff (R := K))).map PowerSeries.C +
      (PowerSeries.X : PowerSeries K) • S.map (fun f => PowerSeries.mk fun p => PowerSeries.coeff (p + 1) f) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [add_comm, mul_comm]
  exact PowerSeries.eq_shift_mul_X_add_const (S i j)

/-- The determinant of `diag(I, 0) + X W` is nonzero when `W ≡ [[A, 0], [C, I]] (mod X)`. -/
lemma det_blocks_add_X_smul_ne_zero {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (W : Matrix (a ⊕ b) (a ⊕ b) (PowerSeries K)) (A : Matrix a a K) (C : Matrix b a K)
    (hW : W.map (PowerSeries.constantCoeff (R := K)) = Matrix.fromBlocks A 0 C 1) :
    (Matrix.fromBlocks 1 0 0 0 + (PowerSeries.X : PowerSeries K) • W).det ≠ 0 := by
  set X : PowerSeries K := PowerSeries.X with hX
  set W11 := W.toBlocks₁₁ with h11
  set W12 := W.toBlocks₁₂ with h12
  set W21 := W.toBlocks₂₁ with h21
  set W22 := W.toBlocks₂₂ with h22
  have hWb : W = Matrix.fromBlocks W11 W12 W21 W22 := (Matrix.fromBlocks_toBlocks W).symm
  have hfac : Matrix.fromBlocks 1 0 0 0 + X • W =
      Matrix.fromBlocks 1 0 0 (X • (1 : Matrix b b (PowerSeries K))) *
        Matrix.fromBlocks (1 + X • W11) (X • W12) W21 W22 := by
    rw [hWb, Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul]
  rw [hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_smul,
    Matrix.det_one, mul_one]
  refine mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) ?_
  intro h
  have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
  have e1 : (1 + X • W11).map (PowerSeries.constantCoeff (R := K)) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hX, hij, Matrix.one_apply]
  have e2 : (X • W12).map (PowerSeries.constantCoeff (R := K)) = 0 := by
    ext i j
    simp [hX]
  have e3 : W21.map (PowerSeries.constantCoeff (R := K)) = C := by
    ext i j
    have := congrArg (fun M => M (Sum.inr i) (Sum.inl j)) hW
    simpa [h21, Matrix.toBlocks₂₁] using this
  have e4 : W22.map (PowerSeries.constantCoeff (R := K)) = 1 := by
    ext i j
    have := congrArg (fun M => M (Sum.inr i) (Sum.inr j)) hW
    simpa [h22, Matrix.toBlocks₂₂] using this
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.fromBlocks_map, e1, e2, e3, e4,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one, map_zero] at h'
  exact one_ne_zero h'

/-- The core inequality of Lemma 2.1: `rank S₀ + rank S̄₁ ≤ σ`. -/
theorem laurent_rank_aux {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (S : Matrix m₁ m₂ (PowerSeries K)) :
    (S.map (PowerSeries.constantCoeff (R := K))).rank +
        indRank (S.map (PowerSeries.constantCoeff (R := K))) (S.map (PowerSeries.coeff (R := K) 1)) ≤
      (S.map (HahnSeries.ofPowerSeries ℤ K)).rank := by
  classical
  obtain ⟨F, E, A, C, h0, h1⟩ :=
    exists_FE (S.map (PowerSeries.constantCoeff (R := K))) (S.map (PowerSeries.coeff (R := K) 1))
  set T : Matrix m₁ m₂ (PowerSeries K) :=
    S.map (fun f => PowerSeries.mk fun p => PowerSeries.coeff (p + 1) f) with hT
  have hS := shift_decomp S
  rw [← hT] at hS
  have hTc : T.map (PowerSeries.constantCoeff (R := K)) = S.map (PowerSeries.coeff (R := K) 1) := by
    ext i j
    simp [hT]
  have hFc : (F.map (PowerSeries.C (R := K))).map (PowerSeries.constantCoeff (R := K)) = F := by
    ext i j; simp
  have hEc : (E.map (PowerSeries.C (R := K))).map (PowerSeries.constantCoeff (R := K)) = E := by
    ext i j; simp
  set W := F.map (PowerSeries.C (R := K)) * T * E.map (PowerSeries.C (R := K)) with hWdef
  have hW0 : W.map (PowerSeries.constantCoeff (R := K)) = Matrix.fromBlocks A 0 C 1 := by
    rw [hWdef, Matrix.map_mul, Matrix.map_mul, hTc, hFc, hEc, h1]
  have hfirst : F.map (PowerSeries.C (R := K)) *
      (S.map (PowerSeries.constantCoeff (R := K))).map PowerSeries.C * E.map (PowerSeries.C (R := K)) =
      Matrix.fromBlocks 1 0 0 0 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h0, Matrix.fromBlocks_map]
    simp
  have hFSE : F.map (PowerSeries.C (R := K)) * S * E.map (PowerSeries.C (R := K)) =
      Matrix.fromBlocks 1 0 0 0 + (PowerSeries.X : PowerSeries K) • W := by
    have e := congrArg (fun Z : Matrix m₁ m₂ (PowerSeries K) =>
      F.map (PowerSeries.C (R := K)) * Z * E.map (PowerSeries.C (R := K))) hS
    refine e.trans ?_
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hfirst]
  have hdet : (F.map (PowerSeries.C (R := K)) * S * E.map (PowerSeries.C (R := K))).det ≠ 0 := by
    rw [hFSE]
    exact det_blocks_add_X_smul_ne_zero W A C hW0
  set ι := HahnSeries.ofPowerSeries ℤ K with hι
  have hdetL : ((F.map (PowerSeries.C (R := K)) * S * E.map (PowerSeries.C (R := K))).map ι).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff ι HahnSeries.ofPowerSeries_injective).mpr hdet
  have h := Matrix.rank_of_det_ne_zero hdetL
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  rw [Matrix.map_mul, Matrix.map_mul] at h
  rw [← h]
  calc _ ≤ ((F.map (PowerSeries.C (R := K))).map ι * S.map ι).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (S.map ι).rank := Matrix.rank_mul_le_right _ _

/-- **Lemma 2.1** (Laurent-series rank lemma), over every field. -/
theorem laurent_rank : LaurentRank K := by
  intro m₁ m₂ _ _ _ _ S
  have h := laurent_rank_aux S
  refine ⟨le_trans (Nat.le_add_right _ _) h, ?_⟩
  have h2 : indRank (S.map (PowerSeries.constantCoeff (R := K))) (S.map (PowerSeries.coeff (R := K) 1)) ≤
      (S.map (HahnSeries.ofPowerSeries ℤ K)).rank - (S.map (PowerSeries.constantCoeff (R := K))).rank := by
    omega
  exact h2

end Laurent

end PaperVII
