import MLNC.PrShift
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Theorem 1.3(2): the Schur complement and the normal form

* General invariance: for constant matrices `P`, `Q`, `P ⋆ X ⋆ Q` (`tr`, applied to every coefficient matrix) has
  `PR(P ⋆ X ⋆ Q) ≤ PR(X)` (a partition-rank-`1` term `u vᵀ` goes to `(P u)(Qᵀ v)ᵀ`, `partitionRank_tr_le`),
  `(P ⋆ X ⋆ Q)(p) = P X(p) Q` (`evalAt_tr`), its generic matrix is `P · X(x) · Q` (`generic_tr`), so `CR` is unchanged
  for invertible `P`, `Q` (`commRank_tr_of_isUnit`); reindexing rows and columns (`reidx`) along maps does not
  increase `PR` (`partitionRank_reidx_le`) and along equivalences preserves `CR` (`commRank_reidx`).
* `exists_unit_minor`: a matrix of rank `r` over a field has an invertible `r × r` submatrix.
* The Schur complement `schur_zero` (`MLNC.PrShift`): if `A₁₁` is invertible and `rank A ≤ r`, then
  `A₂₂ = A₂₁ A₁₁⁻¹ A₁₂`.
* `rank_evalAt_le`: `rank M(p) ≤ CR(M)`, since specialization does not increase the rank (`Popcount.rank_map_le`).
* `exists_point`: if `F` is infinite or `MRk(M) = CR(M)`, some `M(p)` has rank `CR(M)`: a nonzero
  `CR(M)`-minor of the generic matrix is a nonzero polynomial, which does not vanish everywhere on `F`.
* `reduce`: choosing rows and columns of an invertible `r × r` block of `M(p)` and the block eliminations
  `P = [N₁₁⁻¹ 0; −N₂₁N₁₁⁻¹ 1]`, `Q = [1 −N₁₁⁻¹N₁₂; 0 1]`, `M' = P ⋆ M ⋆ Q` has `M'(p) = diag(I_r, 0)`.
-/

namespace MLNC
namespace PrUb

open Matrix Finset

section General

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} {α β α' β' : Type}

/-- The coefficient matrix of the monomial `j`. -/
def coefM (X : MdMatrix F n α β) (j : (i : Fin d) → Fin (n i)) : Matrix α β F := Matrix.of fun a b => X a b j

/-- `P ⋆ X ⋆ Q`: every coefficient matrix `X_j` is replaced by `P X_j Q`. -/
def tr [Fintype α] [Fintype β] (P : Matrix α' α F) (X : MdMatrix F n α β) (Q : Matrix β β' F) : MdMatrix F n α' β' :=
  fun a b j => (P * coefM X j * Q) a b

/-- Reindexing the rows and columns along maps. -/
def reidx (X : MdMatrix F n α' β') (f : α → α') (g : β → β') : MdMatrix F n α β :=
  fun a b j => X (f a) (g b) j

theorem coefM_tr [Fintype α] [Fintype β] (P : Matrix α' α F) (X : MdMatrix F n α β) (Q : Matrix β β' F)
    (j : (i : Fin d) → Fin (n i)) :
    coefM (tr P X Q) j = P * coefM X j * Q := by
  ext a b
  rfl

theorem tr_tr {α'' β'' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] (P' : Matrix α'' α' F)
    (P : Matrix α' α F) (X : MdMatrix F n α β) (Q : Matrix β β' F) (Q' : Matrix β' β'' F) :
    tr P' (tr P X Q) Q' = tr (P' * P) X (Q * Q') := by
  funext a b j
  show (P' * coefM (tr P X Q) j * Q') a b = (P' * P * coefM X j * (Q * Q')) a b
  rw [coefM_tr]
  simp only [Matrix.mul_assoc]

theorem tr_one [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (X : MdMatrix F n α β) : tr 1 X 1 = X := by
  funext a b j
  show ((1 : Matrix α α F) * coefM X j * (1 : Matrix β β F)) a b = X a b j
  rw [Matrix.one_mul, Matrix.mul_one]
  rfl

theorem isPR1_tr [Fintype α] [Fintype β] (P : Matrix α' α F) {Y : MdMatrix F n α β} (Q : Matrix β β' F) (h : IsPR1 Y) :
    IsPR1 (tr P Y Q) := by
  obtain ⟨S, u, v, huv⟩ := h
  refine ⟨S, fun a js => ∑ a', P a a' * u a' js, fun b js => ∑ b', v b' js * Q b' b, fun a b j => ?_⟩
  show (P * coefM Y j * Q) a b = _
  simp only [Matrix.mul_apply, coefM, Matrix.of_apply, huv, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem tr_sum [Fintype α] [Fintype β] {R : ℕ} (P : Matrix α' α F) (X : Fin R → MdMatrix F n α β) (Q : Matrix β β' F) :
    tr P (∑ l, X l) Q = ∑ l, tr P (X l) Q := by
  funext a b j
  have h : coefM (∑ l, X l) j = ∑ l, coefM (X l) j := by
    ext a' b'
    simp [coefM, Finset.sum_apply, Matrix.sum_apply]
  show (P * coefM (∑ l, X l) j * Q) a b = _
  rw [h, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.sum_apply, Finset.sum_apply]
  rfl

/-- Every `ℳ_d`-matrix is the sum of its rows, each of partition rank `≤ 1`. -/
theorem rowDecomp' [Fintype α] [DecidableEq α] (X : MdMatrix F n α β) :
    ∃ P : Fin (Fintype.card α) → MdMatrix F n α β, (∀ l, IsPR1 (P l)) ∧ X = ∑ l, P l := by
  let e := (Fintype.equivFin α).symm
  refine ⟨fun l a b j => if a = e l then X a b j else 0, fun l => ?_, ?_⟩
  · refine ⟨∅, fun a _ => if a = e l then 1 else 0, fun b y => X (e l) b fun i => y ⟨i, Finset.notMem_empty i⟩,
      fun a b j => ?_⟩
    by_cases h : a = e l
    · subst h
      simp
    · simp [h]
  · funext a b j
    simp only [Finset.sum_apply]
    rw [Equiv.sum_comp e (fun a' => if a = a' then X a b j else 0), Finset.sum_ite_eq]
    simp

theorem partitionRank_nonempty [Fintype α] [DecidableEq α] (X : MdMatrix F n α β) :
    {R | ∃ P : Fin R → MdMatrix F n α β, (∀ l, IsPR1 (P l)) ∧ X = ∑ l, P l}.Nonempty :=
  ⟨_, rowDecomp' X⟩

/-- **`PR(P ⋆ X ⋆ Q) ≤ PR(X)`.** -/
theorem partitionRank_tr_le [Fintype α] [Fintype β] [DecidableEq α] (P : Matrix α' α F) (X : MdMatrix F n α β)
    (Q : Matrix β β' F) :
    partitionRank (tr P X Q) ≤ partitionRank X := by
  obtain ⟨Ps, hPs, hX⟩ := Nat.sInf_mem (partitionRank_nonempty X)
  exact Nat.sInf_le ⟨fun l => tr P (Ps l) Q, fun l => isPR1_tr P Q (hPs l),
    (congrArg (fun Y => tr P Y Q) hX).trans (tr_sum P Ps Q)⟩

/-- **Reindexing along maps does not increase `PR`.** -/
theorem partitionRank_reidx_le [Fintype α'] [DecidableEq α'] (X : MdMatrix F n α' β') (f : α → α') (g : β → β') :
    partitionRank (reidx X f g) ≤ partitionRank X := by
  obtain ⟨Ps, hPs, hX⟩ := Nat.sInf_mem (partitionRank_nonempty X)
  refine Nat.sInf_le ⟨fun l => reidx (Ps l) f g, fun l => ?_, ?_⟩
  · obtain ⟨S, u, v, huv⟩ := hPs l
    exact ⟨S, fun a => u (f a), fun b => v (g b), fun a b j => huv _ _ _⟩
  · funext a b j
    have h := congrFun (congrFun (congrFun hX (f a)) (g b)) j
    simp only [Finset.sum_apply] at h
    simp only [reidx, Finset.sum_apply]
    exact h

theorem evalAt_tr [Fintype α] [Fintype β] (P : Matrix α' α F) (X : MdMatrix F n α β) (Q : Matrix β β' F)
    (p : (i : Fin d) → Fin (n i) → F) : evalAt (tr P X Q) p = P * evalAt X p * Q := by
  have h : ∀ {γ δ : Type} (Y : MdMatrix F n γ δ),
      evalAt Y p = ∑ j, (∏ i, p i (j i)) • coefM Y j := by
    intro γ δ Y
    ext a b
    simp only [evalAt, coefM, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h, h]
  simp only [coefM_tr, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem evalAt_reidx (X : MdMatrix F n α' β') (f : α → α') (g : β → β') (p : (i : Fin d) → Fin (n i) → F) :
    evalAt (reidx X f g) p = (evalAt X p).submatrix f g := rfl

/-- The constants `F → F(x)`. -/
noncomputable def cstF (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) :
    F →+* FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) F) :=
  (algebraMap (MvPolynomial ((i : Fin d) × Fin (n i)) F) _).comp MvPolynomial.C

theorem generic_tr [Fintype α] [Fintype β] (P : Matrix α' α F) (X : MdMatrix F n α β) (Q : Matrix β β' F) :
    generic (tr P X Q) = P.map (cstF F d n) * generic X * Q.map (cstF F d n) := by
  have h : ∀ {γ δ : Type} (Y : MdMatrix F n γ δ),
      generic Y = ∑ j, (algebraMap (MvPolynomial ((i : Fin d) × Fin (n i)) F)
        (FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) F))
        (∏ i, MvPolynomial.X ⟨i, j i⟩)) • (coefM Y j).map (cstF F d n) := by
    intro γ δ Y
    ext a b
    simp only [generic, coefM, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
      cstF, RingHom.comp_apply, map_sum, map_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h, h]
  simp only [coefM_tr, Matrix.map_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **`CR(P ⋆ X ⋆ Q) = CR(X)` for invertible `P`, `Q`.** -/
theorem commRank_tr_of_isUnit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (P : Matrix α α F)
    (X : MdMatrix F n α β) (Q : Matrix β β F) (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    commRank (tr P X Q) = commRank X := by
  have hP' : IsUnit (P.map (cstF F d n)).det := by
    rw [← show (cstF F d n) P.det = (P.map (cstF F d n)).det from RingHom.map_det _ _]
    exact hP.map _
  have hQ' : IsUnit (Q.map (cstF F d n)).det := by
    rw [← show (cstF F d n) Q.det = (Q.map (cstF F d n)).det from RingHom.map_det _ _]
    exact hQ.map _
  unfold commRank
  rw [generic_tr, rank_mul_eq_left_of_isUnit_det _ _ hQ', rank_mul_eq_right_of_isUnit_det _ _ hP']

/-- **`CR` is invariant under reindexing along equivalences.** -/
theorem commRank_reidx [Fintype β] [Fintype β'] (X : MdMatrix F n α' β') (f : α ≃ α') (g : β ≃ β') :
    commRank (reidx X f g) = commRank X := by
  unfold commRank
  have e : generic (reidx X f g) = (generic X).submatrix f g := rfl
  rw [e, Matrix.rank_submatrix]

end General

/-! ### Minors -/

/-- A matrix of rank `r` over a field has an invertible `r × r` submatrix. -/
theorem exists_unit_minor {K : Type} [Field K] {m m' : Type} [Fintype m] [Fintype m'] [DecidableEq m]
    [DecidableEq m'] (A : Matrix m m' K) :
    ∃ (f : Fin A.rank → m) (g : Fin A.rank → m'), Function.Injective f ∧ Function.Injective g ∧
      IsUnit (A.submatrix f g) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Fintype κ := Fintype.ofInjective a ha
  have hcardκ : Fintype.card κ = A.rank := by
    rw [rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  obtain ⟨κ', a', ha', hspan', hli'⟩ := exists_linearIndependent' K (A.submatrix id a).row
  have : Fintype κ' := Fintype.ofInjective a' ha'
  have hrank' : (A.submatrix id a).rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_cols]
    exact finrank_span_eq_card hli
  have hcardκ' : Fintype.card κ' = Fintype.card κ := by
    rw [← hrank', rank_eq_finrank_span_row, ← hspan', finrank_span_eq_card hli']
  let e : κ ≃ κ' := Fintype.equivOfCardEq hcardκ'.symm
  have hS : IsUnit (A.submatrix a' (a ∘ e.symm)) := by
    rw [← linearIndependent_row_iff_isUnit]
    have hrow : (A.submatrix a' (a ∘ e.symm)).row =
        LinearMap.funLeft K K e.symm ∘ ((A.submatrix id a).row ∘ a') := rfl
    rw [hrow]
    exact hli'.map' _ (LinearMap.ker_eq_bot.mpr (LinearMap.funLeft_injective_of_surjective _ _ _ e.symm.surjective))
  let eF : Fin A.rank ≃ κ' := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardκ', hcardκ])
  refine ⟨a' ∘ eF, a ∘ e.symm ∘ eF, ha'.comp eF.injective, ha.comp (e.symm.injective.comp eF.injective), ?_⟩
  have h2 : A.submatrix (a' ∘ eF) (a ∘ e.symm ∘ eF) = (A.submatrix a' (a ∘ e.symm)).submatrix eF eF := rfl
  rw [h2, isUnit_iff_isUnit_det, det_submatrix_equiv_self]
  exact (isUnit_iff_isUnit_det _).mp hS

/-! ### The normal form -/

/-- A matrix of rank `r` has an invertible `r × r` submatrix. -/
theorem exists_unit_minor' {K : Type} [Field K] {m m' : Type} [Fintype m] [Fintype m'] [DecidableEq m]
    [DecidableEq m'] (A : Matrix m m' K) {r : ℕ} (h : A.rank = r) :
    ∃ (f : Fin r → m) (g : Fin r → m'), Function.Injective f ∧ Function.Injective g ∧
      IsUnit (A.submatrix f g) := by
  subst h
  exact exists_unit_minor A

/-- An injection `Fin r → m` extends to an equivalence `Fin r ⊕ Fin c ≃ m`. -/
theorem exists_equiv_sum {m : Type} [Fintype m] {r : ℕ} (f : Fin r → m) (hf : Function.Injective f) :
    ∃ (c : ℕ) (e : Fin r ⊕ Fin c ≃ m), ∀ i, e (Sum.inl i) = f i := by
  classical
  exact ⟨_, (Equiv.sumCongr (Equiv.ofInjective f hf) (Fintype.equivFin {a // a ∉ Set.range f}).symm).trans
    (Equiv.sumCompl fun a => a ∈ Set.range f), fun i => rfl⟩

/-- Block elimination: `[A⁻¹ 0; −CA⁻¹ 1] [A B; C CA⁻¹B] [1 −A⁻¹B; 0 1] = diag(1, 0)`. -/
theorem block_elim {K m m' n' : Type} [Field K] [Fintype m] [Fintype m'] [Fintype n'] [DecidableEq m]
    [DecidableEq m'] [DecidableEq n'] (A : Matrix m m K) (B : Matrix m n' K) (C : Matrix m' m K)
    (hA : IsUnit A.det) :
    fromBlocks A⁻¹ 0 (-(C * A⁻¹)) 1 * fromBlocks A B C (C * A⁻¹ * B) * fromBlocks 1 (-(A⁻¹ * B)) 0 1 =
      (fromBlocks 1 0 0 0 : Matrix (m ⊕ m') (m ⊕ n') K) := by
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc, nonsing_inv_mul _ hA, Matrix.neg_mul, Matrix.mul_neg]

/-- The normal form at a point `p` where `M(p)` has rank `r = CR(M)`. -/
theorem reduce_of_point {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : MdMatrix F n α β) (p : (i : Fin d) → Fin (n i) → F) {r : ℕ}
    (hr : commRank M = r) (hp : (evalAt M p).rank = r) :
    ∃ (c b : ℕ) (M' : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)),
      evalAt M' p = fromBlocks 1 0 0 0 ∧ commRank M' = r ∧ partitionRank M ≤ partitionRank M' := by
  obtain ⟨f, g, hf, hg, hu⟩ := exists_unit_minor' (evalAt M p) hp
  obtain ⟨c, Eα, hEα⟩ := exists_equiv_sum f hf
  obtain ⟨b, Eβ, hEβ⟩ := exists_equiv_sum g hg
  let N' := (evalAt M p).submatrix Eα Eβ
  have h11 : N'.toBlocks₁₁ = (evalAt M p).submatrix f g := by
    ext i j
    show evalAt M p (Eα (Sum.inl i)) (Eβ (Sum.inl j)) = evalAt M p (f i) (g j)
    rw [hEα, hEβ]
  have hA : IsUnit N'.toBlocks₁₁.det := by
    rw [h11]
    exact (isUnit_iff_isUnit_det _).mp hu
  have hrk : N'.rank ≤ r := by
    rw [Matrix.rank_submatrix, hp]
  have hD := schur_zero F r c b N' hA hrk
  have hN' : N' = fromBlocks N'.toBlocks₁₁ N'.toBlocks₁₂ N'.toBlocks₂₁
      (N'.toBlocks₂₁ * N'.toBlocks₁₁⁻¹ * N'.toBlocks₁₂) := by
    rw [← hD, fromBlocks_toBlocks]
  let P : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) F :=
    fromBlocks N'.toBlocks₁₁⁻¹ 0 (-(N'.toBlocks₂₁ * N'.toBlocks₁₁⁻¹)) 1
  let Q : Matrix (Fin r ⊕ Fin b) (Fin r ⊕ Fin b) F := fromBlocks 1 (-(N'.toBlocks₁₁⁻¹ * N'.toBlocks₁₂)) 0 1
  have hP : IsUnit P.det := by
    show IsUnit (fromBlocks _ _ _ _).det
    rw [det_fromBlocks_zero₁₂, det_one, mul_one]
    exact isUnit_nonsing_inv_det _ hA
  have hQ : IsUnit Q.det := by
    show IsUnit (fromBlocks _ _ _ _).det
    rw [det_fromBlocks_zero₂₁, det_one, det_one, mul_one]
    exact isUnit_one
  have hPNQ : P * N' * Q = fromBlocks 1 0 0 0 := by
    rw [hN']
    exact block_elim _ _ _ hA
  let M₀ : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) := reidx M Eα Eβ
  refine ⟨c, b, tr P M₀ Q, ?_, ?_, ?_⟩
  · rw [evalAt_tr]
    exact hPNQ
  · rw [commRank_tr_of_isUnit P M₀ Q hP hQ, commRank_reidx, hr]
  · have e1 : M = reidx M₀ Eα.symm Eβ.symm := by
      funext a b' j
      simp [M₀, reidx]
    have e2 : M₀ = tr P⁻¹ (tr P M₀ Q) Q⁻¹ := by
      rw [tr_tr, nonsing_inv_mul P hP, mul_nonsing_inv Q hQ, tr_one]
    calc partitionRank M = partitionRank (reidx M₀ Eα.symm Eβ.symm) := congrArg partitionRank e1
      _ ≤ partitionRank M₀ := partitionRank_reidx_le _ _ _
      _ = partitionRank (tr P⁻¹ (tr P M₀ Q) Q⁻¹) := congrArg partitionRank e2
      _ ≤ _ := partitionRank_tr_le _ _ _

section Point

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
  [DecidableEq β]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem evalAt_eq_map (M : MdMatrix F n α β) (x : ((i : Fin d) × Fin (n i)) → F) :
    evalAt M (fun i t => x ⟨i, t⟩) = (mpoly M).map (MvPolynomial.eval x) :=
  (mpoly_eval M fun i t => x ⟨i, t⟩).symm

/-- `rank M(p) ≤ CR(M)`. -/
theorem rank_evalAt_le (M : MdMatrix F n α β) (p : (i : Fin d) → Fin (n i) → F) :
    (evalAt M p).rank ≤ commRank M := by
  have h1 : evalAt M p = (mpoly M).map (MvPolynomial.eval fun s => p s.1 s.2) := (mpoly_eval M p).symm
  have h2 : commRank M = ((mpoly M).map (algebraMap _ (FractionRing _))).rank := rfl
  rw [h1, h2]
  exact Popcount.rank_map_le _ _

/-- **A point of maximal rank.** -/
theorem exists_point (M : MdMatrix F n α β) (h : Infinite F ∨ maxRank M = commRank M) :
    ∃ p : (i : Fin d) → Fin (n i) → F, (evalAt M p).rank = commRank M := by
  rcases h with hinf | hmax
  · obtain ⟨f, g, -, -, hu⟩ := exists_unit_minor (generic M)
    have hD : ((mpoly M).submatrix f g).det ≠ 0 := by
      intro h0
      have h1 : ((generic M).submatrix f g).det = algebraMap (MvPolynomial ((i : Fin d) × Fin (n i)) F)
          (FractionRing _) ((mpoly M).submatrix f g).det := (RingHom.map_det _ ((mpoly M).submatrix f g)).symm
      rw [h0, map_zero] at h1
      exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero h1
    have hx : ∃ x, MvPolynomial.eval x ((mpoly M).submatrix f g).det ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hD (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
    obtain ⟨x, hx⟩ := hx
    refine ⟨fun i t => x ⟨i, t⟩, le_antisymm (rank_evalAt_le M _) ?_⟩
    have hdet : ((evalAt M fun i t => x ⟨i, t⟩).submatrix f g).det ≠ 0 := by
      rw [evalAt_eq_map]
      have h1 : MvPolynomial.eval x ((mpoly M).submatrix f g).det =
          (((mpoly M).map (MvPolynomial.eval x)).submatrix f g).det := RingHom.map_det _ _
      rw [← h1]
      exact hx
    have hT : IsUnit ((evalAt M fun i t => x ⟨i, t⟩).submatrix f g) :=
      (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have h3 := rank_of_isUnit _ hT
    rw [Fintype.card_fin] at h3
    calc commRank M = _ := h3.symm
      _ ≤ _ := rank_submatrix_le _ f g
  · have hne : (Set.range fun x : (i : Fin d) → Fin (n i) → F => (evalAt M x).rank).Nonempty :=
      ⟨_, ⟨fun _ _ => 0, rfl⟩⟩
    have hbdd : BddAbove (Set.range fun x : (i : Fin d) → Fin (n i) → F => (evalAt M x).rank) := by
      refine ⟨commRank M, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact rank_evalAt_le M x
    obtain ⟨p, hp⟩ := Nat.sSup_mem hne hbdd
    exact ⟨p, hp.trans hmax⟩

end Point

/-- **The normal form** (`stmt_reduce`). -/
theorem reduce : stmt_reduce := by
  intro F _ d n α β _ _ _ _ M h
  obtain ⟨p, hp⟩ := exists_point M h
  obtain ⟨c, b, M', h1, h2, h3⟩ := reduce_of_point M p rfl hp
  exact ⟨c, b, M', p, h1, h2, h3⟩

end PrUb
end MLNC
