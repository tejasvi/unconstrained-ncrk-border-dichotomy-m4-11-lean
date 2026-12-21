import MLNC.PrIface
import MLNC.CrOneAux
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Auxiliary results for the conversion from polynomial to array form (Theorem 1.3(2))

* Rank is preserved by field embeddings: a nonsingular square submatrix of maximal size stays nonsingular, and
  a nonsingular submatrix of the image comes from one with nonzero determinant. Hence for an injective ring map
  `φ : R → K` from a domain into a field, `rank (P.map φ) = rank_{Frac R} P`.
* The polynomial `polyS S A = ∑_{j_S} A(j_S) x^{j_S}` of an `S`-multilinear array: its coefficient at `x^{j_S}` is
  `A(j_S)`, all its monomials have mode degrees `[i ∈ S]`, and for such `f` and any `g` the coefficient of
  `x^j` in `f g` is `f_{x^{j|_S}} · g_{x^{j|_{S^c}}}`.
-/

namespace MLNC
namespace PrUb

open Matrix Finset MvPolynomial CR

/-! ### Rank under field embeddings -/

section Rank

variable {K₁ K : Type} [Field K₁] [Field K] {m n : Type} [Fintype m] [Fintype n]

theorem exists_unit_submatrix (A : Matrix m n K₁) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (a' : κ → m) (a : κ → n),
      IsUnit (A.submatrix a' a) ∧ Fintype.card κ = A.rank := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K₁ A.col
  have : Fintype κ := Fintype.ofInjective a ha
  have hcardκ : Fintype.card κ = A.rank := by
    rw [rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  obtain ⟨κ', a', ha', hspan', hli'⟩ := exists_linearIndependent' K₁ (A.submatrix id a).row
  have : Fintype κ' := Fintype.ofInjective a' ha'
  have hrank' : (A.submatrix id a).rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_cols]
    exact finrank_span_eq_card hli
  have hcardκ' : Fintype.card κ' = Fintype.card κ := by
    rw [← hrank', rank_eq_finrank_span_row, ← hspan', finrank_span_eq_card hli']
  let e : κ ≃ κ' := Fintype.equivOfCardEq hcardκ'.symm
  refine ⟨κ', inferInstance, inferInstance, a', a ∘ e.symm, ?_, hcardκ'.trans hcardκ⟩
  rw [← linearIndependent_row_iff_isUnit]
  have hrow : (A.submatrix a' (a ∘ e.symm)).row =
      LinearMap.funLeft K₁ K₁ e.symm ∘ ((A.submatrix id a).row ∘ a') := rfl
  rw [hrow]
  exact hli'.map' _ (LinearMap.ker_eq_bot.mpr (LinearMap.funLeft_injective_of_surjective _ _ _ e.symm.surjective))

/-- Field embeddings preserve rank. -/
theorem rank_map_field (ψ : K₁ →+* K) (A : Matrix m n K₁) : (A.map ψ).rank = A.rank := by
  apply le_antisymm
  · obtain ⟨κ, _, _, a', a, hu, hc⟩ := exists_unit_submatrix (A.map ψ)
    have hdet : (A.submatrix a' a).det ≠ 0 := by
      intro h0
      apply ((isUnit_iff_isUnit_det _).1 hu).ne_zero
      show (ψ.mapMatrix (A.submatrix a' a)).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    have hu' : IsUnit (A.submatrix a' a) := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    rw [← hc, ← rank_of_isUnit _ hu']
    exact rank_submatrix_le A a' a
  · obtain ⟨κ, _, _, a', a, hu, hc⟩ := exists_unit_submatrix A
    have hu' : IsUnit ((A.map ψ).submatrix a' a) := by
      rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      show (ψ.mapMatrix (A.submatrix a' a)).det ≠ 0
      rw [← RingHom.map_det]
      exact (map_ne_zero ψ).2 ((isUnit_iff_isUnit_det _).1 hu).ne_zero
    rw [← hc, ← rank_of_isUnit _ hu']
    exact rank_submatrix_le _ a' a

/-- For an injective ring map `φ : R → K` from a domain into a field, `rank (P.map φ) = rank_{Frac R} P`. -/
theorem rank_map_injective {R₁ : Type} [CommRing R₁] [IsDomain R₁] (φ : R₁ →+* K) (hφ : Function.Injective φ)
    (P : Matrix m n R₁) : (P.map φ).rank = (P.map (algebraMap R₁ (FractionRing R₁))).rank := by
  have hψ : P.map φ = (P.map (algebraMap R₁ (FractionRing R₁))).map (IsFractionRing.lift hφ) := by
    rw [Matrix.map_map]
    congr 1
    funext x
    simp [IsFractionRing.lift_algebraMap]
  rw [hψ, rank_map_field]

end Rank

/-! ### Polynomials of multilinear arrays -/

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ}

theorem term_eq_monomial (S : Finset (Fin d)) (js : (i : {i // i ∈ S}) → Fin (n i)) (c : F) :
    C c * ∏ i : {i // i ∈ S}, (X ⟨i.1, js i⟩ : MvPolynomial (Var n) F) = monomial (monoP (· ∈ S) js) c := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun v => pow_zero _, Fintype.prod_sigma]
  congr 1
  have h1 : ∀ i', ∏ k : Fin (n i'), (X ⟨i', k⟩ : MvPolynomial (Var n) F) ^ (monoP (· ∈ S) js ⟨i', k⟩) =
      if h : i' ∈ S then X ⟨i', js ⟨i', h⟩⟩ else 1 := by
    intro i'
    by_cases h : i' ∈ S
    · rw [dite_eq_left h, Finset.prod_eq_single (js ⟨i', h⟩)]
      · simp [monoP_apply, h]
      · intro k _ hk
        simp [monoP_apply, h, hk]
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    · rw [dite_eq_right h]
      exact Finset.prod_eq_one fun k _ => by simp [monoP_apply, h]
  rw [Finset.prod_congr rfl fun i' _ => h1 i', Fintype.prod_dite, Finset.prod_const_one, mul_one]
  convert rfl

theorem polyS_eq_sum (S : Finset (Fin d)) (A : ((i : {i // i ∈ S}) → Fin (n i)) → F) :
    polyS S A = ∑ js, monomial (monoP (· ∈ S) js) (A js) := by
  unfold polyS
  exact Finset.sum_congr rfl fun js _ => term_eq_monomial S js (A js)

theorem monoP_injective (P : Fin d → Prop) [DecidablePred P] :
    Function.Injective (monoP (n := n) P) := by
  intro js js' h
  funext ⟨i, hi⟩
  by_contra hne
  have := congrArg (fun m => m ⟨i, js ⟨i, hi⟩⟩) h
  simp [monoP_apply, hi, hne] at this

theorem coeff_polyS (S : Finset (Fin d)) (A : ((i : {i // i ∈ S}) → Fin (n i)) → F)
    (js : (i : {i // i ∈ S}) → Fin (n i)) : (polyS S A).coeff (monoP (· ∈ S) js) = A js := by
  classical
  rw [polyS_eq_sum, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single js]
  · simp
  · intro js' _ h
    exact ite_eq_right fun h' => h (monoP_injective _ h')
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem exists_of_coeff_polyS {S : Finset (Fin d)} {A : ((i : {i // i ∈ S}) → Fin (n i)) → F}
    {m : Var n →₀ ℕ} (h : (polyS S A).coeff m ≠ 0) : ∃ js, monoP (· ∈ S) js = m := by
  classical
  rw [polyS_eq_sum, coeff_sum] at h
  obtain ⟨js, -, hjs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [coeff_monomial] at hjs
  by_cases e : monoP (· ∈ S) js = m
  · exact ⟨js, e⟩
  · exact absurd (ite_eq_right e) hjs

theorem degI_monoP (P : Fin d → Prop) [DecidablePred P] (js : (i : {i // P i}) → Fin (n i)) (i : Fin d) :
    degI i (monoP P js) = if P i then 1 else 0 := by
  rw [degI_eq_sum]
  by_cases h : P i
  · rw [ite_eq_left h, Finset.sum_eq_single (js ⟨i, h⟩)]
    · simp [monoP_apply, h]
    · intro k _ hk
      simp [monoP_apply, h, hk]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun k _ => by simp [monoP_apply, h]

theorem degI_of_coeff_polyS {S : Finset (Fin d)} {A : ((i : {i // i ∈ S}) → Fin (n i)) → F}
    {m : Var n →₀ ℕ} (h : (polyS S A).coeff m ≠ 0) (i : Fin d) : degI i m = if i ∈ S then 1 else 0 := by
  obtain ⟨js, rfl⟩ := exists_of_coeff_polyS h
  exact degI_monoP _ js i

/-- The coefficient of `x^j` in `f g` for `f` with mode degrees `[i ∈ S]`. -/
theorem coeff_mono_mul (S : Finset (Fin d)) (f g : MvPolynomial (Var n) F)
    (hf : ∀ m, f.coeff m ≠ 0 → ∀ i, degI i m = if i ∈ S then 1 else 0) (j : (i : Fin d) → Fin (n i)) :
    (f * g).coeff (mono j) =
      f.coeff (monoP (· ∈ S) fun i => j i.1) * g.coeff (monoP (· ∉ S) fun i => j i.1) := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (monoP (· ∈ S) (fun i => j i.1), monoP (· ∉ S) (fun i => j i.1))]
  · intro x hx hne
    by_cases h1 : f.coeff x.1 = 0
    · rw [h1, zero_mul]
    · exfalso
      apply hne
      have hsum : x.1 + x.2 = mono j := Finset.mem_antidiagonal.1 hx
      have e1 := eq_monoP_of_add (· ∈ S) j x.1 x.2 hsum (hf x.1 h1)
      have e2 : x.2 = monoP (· ∉ S) (fun i => j i.1) := by
        have := monoP_add_monoP (· ∈ S) j
        rw [← hsum, e1] at this
        exact (add_left_cancel this).symm
      exact Prod.ext e1 e2
  · intro hn
    exfalso
    exact hn (Finset.mem_antidiagonal.2 (monoP_add_monoP (· ∈ S) j))

end PrUb
end MLNC
