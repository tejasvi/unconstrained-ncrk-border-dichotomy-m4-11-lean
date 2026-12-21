import MLNC.PrIface
import MLNC.PopcountF

/-!
# The bordered-determinant identity for the shifted matrix

Let `P = ∑_j M_j ∏_i x_{i,j_i}` over `R = F[x]` (so `M(x) = P` over `K = Frac(R)`) and let `σ : R → R` be the shift
`x ↦ x + p`. Expanding `∏_i (x_{i,j_i} + p_{i,j_i}) = ∑_S ∏_{i ∈ S} x_{i,j_i} ∏_{i ∉ S} p_{i,j_i}` and grouping the sum
over `j` by `S` and `j|_S` gives `σ(P) = ∑_S M_S(x_S) = N`. Since `σ` followed by `R → K` is a specialization of `P`,
`rank_K N ≤ CR(M) ≤ r`. Evaluating at `x = 0` turns `N` into `M(p) = diag(I_r, 0)`, so `det N₁₁` evaluates to `1` and is
a unit in `K`. The Schur complement over `K` gives `N₂₂ = N₂₁ N₁₁⁻¹ N₁₂`, i.e. `det(N₁₁) N₂₂ = N₂₁ adj(N₁₁) N₁₂`, an
identity over `R` because `R → K` is injective.
-/

namespace MLNC
namespace PrUb

open Matrix Finset MvPolynomial

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ}

/-- The polynomial matrix `P = ∑_j M_j ∏_i x_{i,j_i}` over `F[x]`. -/
noncomputable def mpoly {α β : Type} (M : MdMatrix F n α β) : Matrix α β (MvPolynomial ((i : Fin d) × Fin (n i)) F) :=
  fun a b => ∑ j : (i : Fin d) → Fin (n i), C (M a b j) * ∏ i, X ⟨i, j i⟩

/-- The shift `x ↦ x + p`. -/
noncomputable def shiftHom (p : (i : Fin d) → Fin (n i) → F) :
    MvPolynomial ((i : Fin d) × Fin (n i)) F →ₐ[F] MvPolynomial ((i : Fin d) × Fin (n i)) F :=
  aeval fun v => X v + C (p v.1 v.2)

theorem prod_shift (p : (i : Fin d) → Fin (n i) → F) (j : (i : Fin d) → Fin (n i)) :
    shiftHom p (∏ i, X ⟨i, j i⟩) =
      ∑ S : Finset (Fin d), (∏ i ∈ S, X ⟨i, j i⟩) * ∏ i ∈ univ.filter (· ∉ S), C (p i (j i)) := by
  rw [map_prod]
  simp only [shiftHom, aeval_X]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext i
  simp

theorem polyS_comp {α β : Type} (M : MdMatrix F n α β) (p : (i : Fin d) → Fin (n i) → F) (S : Finset (Fin d))
    (a : α) (b : β) :
    polyS S (compS M p S a b) =
      ∑ j, C (M a b j) * ((∏ i ∈ S, X ⟨i, j i⟩) * ∏ i ∈ univ.filter (· ∉ S), C (p i (j i))) := by
  unfold polyS compS
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (fun i : {i // i ∈ S} => j i.1)]
  · split_ifs with hc
    · beta_reduce
      rw [map_mul, map_prod,
        Finset.prod_coe_sort S (fun i : Fin d => (X ⟨i, j i⟩ : MvPolynomial ((i : Fin d) × Fin (n i)) F))]
      ring
    · exact absurd (fun _ => rfl) hc
  · intro js _ hjs
    split_ifs with hc
    · exact absurd (funext fun i => (hc i).symm) hjs
    · rw [map_zero, zero_mul]
  · intro h
    exact absurd (mem_univ _) h

theorem shift_entry {α β : Type} (M : MdMatrix F n α β) (p : (i : Fin d) → Fin (n i) → F) (a : α) (b : β) :
    shiftHom p (mpoly M a b) = shiftPoly M p a b := by
  have hC : ∀ x : F, shiftHom p (C x) = C x := fun x => by simp [shiftHom]
  simp only [mpoly, shiftPoly, map_sum, map_mul, hC, prod_shift, polyS_comp, Finset.mul_sum]
  exact Finset.sum_comm

theorem shiftPoly_eq {α β : Type} (M : MdMatrix F n α β) (p : (i : Fin d) → Fin (n i) → F) :
    shiftPoly M p = (mpoly M).map (shiftHom p) :=
  Matrix.ext fun a b => (shift_entry M p a b).symm

theorem eval_shift (p : (i : Fin d) → Fin (n i) → F) :
    (MvPolynomial.eval 0).comp (shiftHom p).toRingHom = MvPolynomial.eval fun v => p v.1 v.2 := by
  refine MvPolynomial.ringHom_ext (fun x => ?_) (fun v => ?_)
  · simp [shiftHom]
  · simp [shiftHom]

theorem mpoly_eval {α β : Type} (M : MdMatrix F n α β) (p : (i : Fin d) → Fin (n i) → F) :
    (mpoly M).map (MvPolynomial.eval fun v => p v.1 v.2) = evalAt M p := by
  ext a b
  simp [mpoly, evalAt, Matrix.map_apply, map_prod]

/-- Over a field, the Schur complement identity multiplied by `det A₁₁`. -/
theorem schur_adj {K : Type} [Field K] {r c b : ℕ} (A : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)
    (hdet : IsUnit A.toBlocks₁₁.det) (h : A.toBlocks₂₂ = A.toBlocks₂₁ * A.toBlocks₁₁⁻¹ * A.toBlocks₁₂) :
    A.toBlocks₁₁.det • A.toBlocks₂₂ = A.toBlocks₂₁ * A.toBlocks₁₁.adjugate * A.toBlocks₁₂ := by
  have hadj : A.toBlocks₁₁.det • A.toBlocks₁₁⁻¹ = A.toBlocks₁₁.adjugate := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hdet, one_smul]
  rw [h, ← hadj, Matrix.mul_smul, Matrix.smul_mul]

/-- The identity pulls back along an injective ring homomorphism. -/
theorem pullback {R K : Type} [CommRing R] [CommRing K] (ι : R →+* K) (hι : Function.Injective ι) {r c b : ℕ}
    (N : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) R)
    (h : (N.map ι).toBlocks₁₁.det • (N.map ι).toBlocks₂₂ =
      (N.map ι).toBlocks₂₁ * (N.map ι).toBlocks₁₁.adjugate * (N.map ι).toBlocks₁₂) :
    N.toBlocks₁₁.det • N.toBlocks₂₂ = N.toBlocks₂₁ * N.toBlocks₁₁.adjugate * N.toBlocks₁₂ := by
  apply Matrix.map_injective hι
  have e11 : (N.map ι).toBlocks₁₁ = ι.mapMatrix N.toBlocks₁₁ := Matrix.ext fun _ _ => rfl
  have e12 : (N.map ι).toBlocks₁₂ = N.toBlocks₁₂.map ι := Matrix.ext fun _ _ => rfl
  have e21 : (N.map ι).toBlocks₂₁ = N.toBlocks₂₁.map ι := Matrix.ext fun _ _ => rfl
  have e22 : (N.map ι).toBlocks₂₂ = N.toBlocks₂₂.map ι := Matrix.ext fun _ _ => rfl
  rw [e11, e12, e21, e22, ← RingHom.map_det, ← RingHom.map_adjugate] at h
  have hl : (N.toBlocks₁₁.det • N.toBlocks₂₂).map ι = ι N.toBlocks₁₁.det • N.toBlocks₂₂.map ι := by
    ext x y
    simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  show (N.toBlocks₁₁.det • N.toBlocks₂₂).map ι = (N.toBlocks₂₁ * N.toBlocks₁₁.adjugate * N.toBlocks₁₂).map ι
  rw [hl, Matrix.map_mul, Matrix.map_mul]
  exact h

/-- **The bordered-determinant identity**, from the Schur complement over a field. -/
theorem shift_identity_of (hS : stmt_schur_zero) : stmt_shift_identity := by
  intro F _ d n r c b M p hcr hp
  have hinj : Function.Injective (algebraMap (MvPolynomial ((i : Fin d) × Fin (n i)) F)
      (FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) F))) :=
    IsFractionRing.injective _ _
  -- `det N₁₁` evaluates to `1` at `x = 0`
  have hN0 : (shiftPoly M p).map (MvPolynomial.eval 0) = Matrix.fromBlocks 1 0 0 0 := by
    rw [shiftPoly_eq, Matrix.map_map]
    have e : (MvPolynomial.eval 0 ∘ shiftHom p) = ⇑(MvPolynomial.eval fun v => p v.1 v.2) := by
      funext x
      exact RingHom.congr_fun (eval_shift p) x
    rw [e, mpoly_eval, hp]
  have hdet0 : (shiftPoly M p).toBlocks₁₁.det ≠ 0 := by
    have h1 : MvPolynomial.eval 0 (shiftPoly M p).toBlocks₁₁.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      have e : (shiftPoly M p).toBlocks₁₁.map (MvPolynomial.eval 0) =
          ((shiftPoly M p).map (MvPolynomial.eval 0)).toBlocks₁₁ := Matrix.ext fun _ _ => rfl
      rw [e, hN0, Matrix.toBlocks_fromBlocks₁₁, Matrix.det_one]
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  -- the rank of `N` over `K` is at most `r`
  have hrank : ((shiftPoly M p).map (algebraMap (MvPolynomial ((i : Fin d) × Fin (n i)) F)
      (FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) F)))).rank ≤ r := by
    have h := Popcount.rank_map_le ((algebraMap (MvPolynomial ((i : Fin d) × Fin (n i)) F)
      (FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) F))).comp (shiftHom p).toRingHom) (mpoly M)
    have e1 : (mpoly M).map ((algebraMap (MvPolynomial ((i : Fin d) × Fin (n i)) F)
        (FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) F))).comp (shiftHom p).toRingHom) =
        (shiftPoly M p).map (algebraMap (MvPolynomial ((i : Fin d) × Fin (n i)) F)
          (FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) F))) := by
      rw [shiftPoly_eq, Matrix.map_map]
      rfl
    have e2 : ((mpoly M).map (algebraMap (MvPolynomial ((i : Fin d) × Fin (n i)) F)
        (FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) F)))).rank = commRank M := rfl
    rw [e1, e2] at h
    exact h.trans hcr
  have hdetK : IsUnit ((shiftPoly M p).map (algebraMap (MvPolynomial ((i : Fin d) × Fin (n i)) F)
      (FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) F)))).toBlocks₁₁.det := by
    have e : ((shiftPoly M p).map (algebraMap (MvPolynomial ((i : Fin d) × Fin (n i)) F)
        (FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) F)))).toBlocks₁₁ =
        (algebraMap (MvPolynomial ((i : Fin d) × Fin (n i)) F)
          (FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) F))).mapMatrix (shiftPoly M p).toBlocks₁₁ :=
      Matrix.ext fun _ _ => rfl
    rw [e, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hinj).mpr hdet0)
  exact pullback _ hinj _ (schur_adj _ hdetK (hS _ r c b _ hdetK hrank))

/-- **Schur complement over a field**: if `A₁₁` is invertible and `rank A ≤ r`, then `A₂₂ = A₂₁ A₁₁⁻¹ A₁₂`; otherwise
some entry `(x, y)` of the Schur complement is nonzero and the `(r+1)`-submatrix on rows `{1, …, r, x}` and columns
`{1, …, r, y}` has determinant `det A₁₁ · (A₂₂ − A₂₁ A₁₁⁻¹ A₁₂)_{xy} ≠ 0`. -/
theorem schur_zero : stmt_schur_zero := by
  intro K _ r c b A hdet hrank
  refine Matrix.ext fun x y => ?_
  by_contra hne
  let f : Fin r ⊕ Unit → Fin r ⊕ Fin c := Sum.elim Sum.inl fun _ => Sum.inr x
  let g : Fin r ⊕ Unit → Fin r ⊕ Fin b := Sum.elim Sum.inl fun _ => Sum.inr y
  have hB : A.submatrix f g = Matrix.fromBlocks A.toBlocks₁₁ (Matrix.of fun i (_ : Unit) => A (Sum.inl i) (Sum.inr y))
      (Matrix.of fun (_ : Unit) j => A (Sum.inr x) (Sum.inl j))
      (Matrix.of fun (_ : Unit) (_ : Unit) => A (Sum.inr x) (Sum.inr y)) := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | _ <;> rcases j with j | _ <;> rfl
  let _inst : Invertible A.toBlocks₁₁ := Matrix.invertibleOfIsUnitDet _ hdet
  have hdetB : (A.submatrix f g).det ≠ 0 := by
    rw [hB, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    refine mul_ne_zero hdet.ne_zero fun h0 => hne ?_
    rw [Matrix.det_unique, Matrix.sub_apply, sub_eq_zero] at h0
    exact h0
  have hu : IsUnit (A.submatrix f g) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetB)
  have h1 := rank_of_isUnit _ hu
  have h2 := rank_submatrix_le A f g
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1
  omega

/-- **The bordered-determinant identity** `det(N₁₁) N₂₂ = N₂₁ adj(N₁₁) N₁₂` for `N = M(p + x)`. -/
theorem shift_identity : stmt_shift_identity := shift_identity_of schur_zero

end PrUb
end MLNC
