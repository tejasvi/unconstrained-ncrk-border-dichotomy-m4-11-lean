import MLNC.Spec8
import MLNC.FieldInv

/-!
# The bound `ncrk_{F̄}(L) ≤ 2r − s_2(r)` over an arbitrary field, from the infinite-field case

Let `K = F̄` (infinite) and `L_K = span_K {A_j}`.

* Every `N = ∑_j w_j A_j ∈ L_K` is the specialization `φ(P)` of the polynomial matrix
  `P = ∑_j A_j x_{1,j}` under `φ : F[x] → K`, `x_{1,j} ↦ w_j`, and the generic matrix is `P` over `F(x)`.
  A specialization does not increase the rank (`rank_map_le`): `N` has a square submatrix of size `rank N` with
  linearly independent rows, its determinant is `φ` of the corresponding minor of `P`, which is therefore nonzero
  in `F[x] ⊆ F(x)`. Hence `rank N ≤ CR(M)`.
* A compression of `L_K` over `K` is one of `{A_j}` over `K`, so `ncrk_{F̄}({A_j}) ≤ ncrk_K(L_K)`.
-/

namespace MLNC

open Matrix Module

namespace Popcount

/-- A specialization `φ : R → K` of a matrix over a domain `R` has rank at most the rank over `Frac(R)`. -/
theorem rank_map_le {R K : Type} [CommRing R] [IsDomain R] [Field K] (φ : R →+* K) {m n : Type} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (P : Matrix m n R) :
    (P.map φ).rank ≤ (P.map (algebraMap R (FractionRing R))).rank := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K (P.map φ).col
  have : Fintype κ := Fintype.ofInjective a ha
  have hcardκ : Fintype.card κ = (P.map φ).rank := by
    rw [rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  obtain ⟨κ', a', ha', hspan', hli'⟩ := exists_linearIndependent' K ((P.map φ).submatrix id a).row
  have : Fintype κ' := Fintype.ofInjective a' ha'
  have hrank' : ((P.map φ).submatrix id a).rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_cols]
    exact finrank_span_eq_card hli
  have hcardκ' : Fintype.card κ' = Fintype.card κ := by
    rw [← hrank', rank_eq_finrank_span_row, ← hspan', finrank_span_eq_card hli']
  let e : κ ≃ κ' := Fintype.equivOfCardEq hcardκ'.symm
  have hS : IsUnit ((P.submatrix a' (a ∘ e.symm)).map φ) := by
    rw [← linearIndependent_row_iff_isUnit]
    have hrow : ((P.submatrix a' (a ∘ e.symm)).map φ).row =
        LinearMap.funLeft K K e.symm ∘ (((P.map φ).submatrix id a).row ∘ a') := rfl
    rw [hrow]
    exact hli'.map' _ (LinearMap.ker_eq_bot.mpr (LinearMap.funLeft_injective_of_surjective _ _ _ e.symm.surjective))
  have hdetK : φ (P.submatrix a' (a ∘ e.symm)).det ≠ 0 := by
    rw [RingHom.map_det]
    exact ((isUnit_iff_isUnit_det _).mp hS).ne_zero
  have hdetR : (P.submatrix a' (a ∘ e.symm)).det ≠ 0 := fun h0 => hdetK (by rw [h0, map_zero])
  have hT : IsUnit ((P.submatrix a' (a ∘ e.symm)).map (algebraMap R (FractionRing R))) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have h1 : ((P.submatrix a' (a ∘ e.symm)).map (algebraMap R (FractionRing R))).det =
        algebraMap R (FractionRing R) (P.submatrix a' (a ∘ e.symm)).det := (RingHom.map_det _ _).symm
    rw [h1]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hdetR
  have hrT := rank_of_isUnit _ hT
  have hle := rank_submatrix_le (P.map (algebraMap R (FractionRing R))) a' (a ∘ e.symm)
  rw [← hcardκ, ← hcardκ']
  calc Fintype.card κ' = ((P.submatrix a' (a ∘ e.symm)).map (algebraMap R (FractionRing R))).rank := hrT.symm
    _ ≤ _ := hle

end Popcount

open FieldInv Popcount in
/-- The bound `ncrk(L) = ncrk_{F̄}(L) ≤ 2r − s_2(r)` with `r = CR(M)`, over an arbitrary field, from the bound over
infinite fields. -/
theorem ncrk_popcount_of (h : stmt_ncrk_popcount_inf) : stmt_ncrk_popcount := by
  intro F _ n c b M
  let L : Submodule (AlgebraicClosure F) (Matrix (Fin c) (Fin b) (AlgebraicClosure F)) :=
    Submodule.span _ (Set.range fun j₀ => (coeffMats M j₀).map (algebraMap F (AlgebraicClosure F)))
  have hrank : ∀ N ∈ L, N.rank ≤ commRank M := by
    intro N hN
    obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hN
    let P : Matrix (Fin c) (Fin b) (MvPolynomial ((i : Fin 1) × Fin (n i)) F) :=
      fun a b' => ∑ j, MvPolynomial.C (M a b' j) * ∏ i, MvPolynomial.X ⟨i, j i⟩
    let φ := MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) fun x : (i : Fin 1) × Fin (n i) =>
      w (Fin.cast (congrArg n (Subsingleton.elim x.1 0)) x.2)
    let eJ : ((i : Fin 1) → Fin (n i)) ≃ Fin (n 0) := ⟨fun j => j 0, idx, idx_zero, fun _ => rfl⟩
    have hN' : ∑ j₀, w j₀ • (coeffMats M j₀).map (algebraMap F (AlgebraicClosure F)) = P.map φ := by
      ext a b'
      rw [Matrix.sum_apply]
      show ∑ j₀, w j₀ * algebraMap F (AlgebraicClosure F) (M a b' (idx j₀)) = φ (P a b')
      have hφ : φ (P a b') = ∑ j, algebraMap F (AlgebraicClosure F) (M a b' j) * w (j 0) := by
        simp only [P, φ, map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Fin.prod_univ_one]
        rfl
      rw [hφ]
      exact Fintype.sum_equiv eJ.symm _ _ fun j₀ => mul_comm _ _
    have hG : commRank M = (P.map (algebraMap _ (FractionRing (MvPolynomial ((i : Fin 1) × Fin (n i)) F)))).rank :=
      rfl
    rw [hN', hG]
    exact rank_map_le φ P
  have hK := h (AlgebraicClosure F) c b (commRank M) L hrank
  obtain ⟨U, V, hUV, hs⟩ := exists_ncrk (AlgebraicClosure F) (L : Set (Matrix (Fin c) (Fin b) (AlgebraicClosure F)))
  refine (ncrk_le (AlgebraicClosure F) (Set.range (coeffMats M)) U V ?_).trans (hs.symm.trans_le hK)
  rintro _ ⟨j₀, rfl⟩ u hu
  have hmem := hUV _ (Submodule.subset_span ⟨j₀, rfl⟩) u hu
  rwa [map_alg_id] at hmem

end MLNC
