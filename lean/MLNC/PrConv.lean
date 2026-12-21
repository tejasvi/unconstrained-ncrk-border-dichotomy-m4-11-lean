import MLNC.PrConvAux

/-!
# From the polynomial decomposition to coefficient arrays (Theorem 1.3(2))

Given `PolyConcl M p` over `R = F[x]`:

* (ranks) The one-mode blocks `C_{i}, B_{i}` over `F(x_i)` become `polyC M p {i}, polyB M p {i}` under the injective
  renaming `x_{1,k} ↦ x_{i,k}`; rank is preserved under the induced embedding into `Frac R`, and
  `C_{i} B_{i} = 0` gives `crk C_{i} + crk B_{i} ≤ r`.
* (arrays) Put `Q_S(m, l; y) :=` the coefficient of `x^y` (`y` an index on the modes outside `S`) in `Q̃_S(m, l)`.
  Comparing the coefficients of `x^j` in `D = ∑_S C_S Q̃_S` gives
  `M_{(k,l), j} = ∑_S ∑_m (C_S)_{k m}(j|_S) Q_S(m, l; j|_{S^c})`, since `C_S` has mode degrees `1_S`; for
  `S = [d] ∖ {i}`, `Q̃_S = B_{i}` gives `Q_S = B_{i}`.
-/

namespace MLNC
namespace PrUb

open Matrix Finset MvPolynomial CR

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ}

/-! ### Singleton index sets -/

/-- `k ↦ (i ↦ k)`, an index on the singleton `{i}`. -/
def toSub (i : Fin d) (k : Fin (n i)) : (i' : {i' // i' ∈ ({i} : Finset (Fin d))}) → Fin (n i') :=
  fun i' => Fin.cast (congrArg n (Finset.mem_singleton.1 i'.2).symm) k

theorem toSub_self (i : Fin d) (k : Fin (n i)) (h : i ∈ ({i} : Finset (Fin d))) : toSub i k ⟨i, h⟩ = k := rfl

/-- Indices on `{i}` are elements of `Fin (n i)`. -/
def singletonEquiv (i : Fin d) : Fin (n i) ≃ ((i' : {i' // i' ∈ ({i} : Finset (Fin d))}) → Fin (n i')) where
  toFun := toSub i
  invFun js := js ⟨i, Finset.mem_singleton_self i⟩
  left_inv _ := rfl
  right_inv js := by
    funext ⟨i', hi'⟩
    obtain rfl := Finset.mem_singleton.1 hi'
    rfl

theorem polyS_singleton (i : Fin d) (A : ((i' : {i' // i' ∈ ({i} : Finset (Fin d))}) → Fin (n i')) → F) :
    polyS {i} A = ∑ k : Fin (n i), C (A (toSub i k)) * X ⟨i, k⟩ := by
  unfold polyS
  refine (Fintype.sum_equiv (singletonEquiv i) _ _ fun k => ?_).symm
  show C (A (toSub i k)) * (X (⟨i, k⟩ : (i : Fin d) × Fin (n i)) : MvPolynomial (Var n) F) =
    C (A (toSub i k)) * ∏ i' : {i' // i' ∈ ({i} : Finset (Fin d))},
      (X (⟨i'.1, toSub i k i'⟩ : (i : Fin d) × Fin (n i)) : MvPolynomial (Var n) F)
  congr 1
  rw [Fintype.prod_eq_single ⟨i, Finset.mem_singleton_self i⟩]
  · rfl
  · intro x hx
    exact absurd (Subtype.ext (Finset.mem_singleton.1 x.2)) hx

theorem compS_singleton {α β : Type} [Fintype α] [Fintype β] (M : MdMatrix F n α β)
    (p : (i : Fin d) → Fin (n i) → F) (i : Fin d) (a : α) (b : β) (k : Fin (n i)) :
    compS M p {i} a b (toSub i k) = comp1 M p i a b (fun _ => k) := by
  unfold compS comp1
  have hf : univ.filter (· ∉ ({i} : Finset (Fin d))) = univ.erase i := by
    ext x
    simp
  rw [hf]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : (∀ i' : {i' // i' ∈ ({i} : Finset (Fin d))}, j i' = toSub i k i') ↔ j i = k := by
    constructor
    · intro h
      exact h ⟨i, Finset.mem_singleton_self i⟩
    · rintro h ⟨i', hi'⟩
      obtain rfl := Finset.mem_singleton.1 hi'
      exact h
  by_cases h : j i = k
  · rw [ite_eq_left (hc.2 h)]
    exact (ite_eq_left (show j i = k from h)).symm
  · rw [ite_eq_right (fun h' => h (hc.1 h'))]
    exact (ite_eq_right (show ¬j i = k from h)).symm

theorem compS_univ {α β : Type} [Fintype α] [Fintype β] (M : MdMatrix F n α β)
    (p : (i : Fin d) → Fin (n i) → F) (a : α) (b : β) (j : (i : Fin d) → Fin (n i)) :
    compS M p univ a b (fun i => j i.1) = M a b j := by
  unfold compS
  rw [Finset.sum_eq_single j]
  · have hf : univ.filter (· ∉ (univ : Finset (Fin d))) = ∅ := by
      ext x
      simp
    rw [ite_eq_left (fun _ => rfl), hf, Finset.prod_empty, mul_one]
  · intro j' _ hj'
    exact ite_eq_right fun h => hj' (funext fun i => h ⟨i, Finset.mem_univ i⟩)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mono_eq_monoP_univ (j : (i : Fin d) → Fin (n i)) :
    mono j = monoP (· ∈ (univ : Finset (Fin d))) (fun i => j i.1) := by
  ext v
  simp [mono_apply, monoP_apply]

theorem monoP_erase (i : Fin d) (y : (i' : {i' // i' ∉ univ.erase i}) → Fin (n i')) :
    monoP (· ∉ univ.erase i) y = monoP (· ∈ ({i} : Finset (Fin d))) (toSub i (y ⟨i, by simp⟩)) := by
  ext ⟨i', k⟩
  simp only [monoP_apply]
  by_cases hi : i' = i
  · subst hi
    simp [toSub_self]
    rfl
  · have h1 : ¬(i' ∉ univ.erase i) := by simp [hi]
    have h2 : i' ∉ ({i} : Finset (Fin d)) := by simp [hi]
    rw [dite_eq_right h1, dite_eq_right h2]

/-! ### Ranks -/

/-- The polynomial matrix of a one-mode array. -/
noncomputable def P1 {m : ℕ} {α β : Type} (X : MdMatrix F (fun _ : Fin 1 => m) α β) :
    Matrix α β (MvPolynomial ((t : Fin 1) × Fin ((fun _ : Fin 1 => m) t)) F) :=
  fun a b => ∑ j, C (X a b j) * ∏ t, MvPolynomial.X ⟨t, j t⟩

/-- The renaming `x_{1,k} ↦ x_{i,k}`. -/
noncomputable def ren (i : Fin d) :
    MvPolynomial ((t : Fin 1) × Fin ((fun _ : Fin 1 => n i) t)) F →ₐ[F] MvPolynomial ((i : Fin d) × Fin (n i)) F :=
  rename fun x => ⟨i, x.2⟩

theorem ren_injective (i : Fin d) : Function.Injective (ren (F := F) (n := n) i) := by
  refine rename_injective _ fun x y h => ?_
  obtain ⟨tx, kx⟩ := x
  obtain ⟨ty, ky⟩ := y
  have hk : kx = ky := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have ht : tx = ty := Subsingleton.elim tx ty
  subst ht
  subst hk
  rfl

theorem ren_P1 {α β : Type} (i : Fin d) (X : MdMatrix F (fun _ : Fin 1 => n i) α β) (a : α) (b : β) :
    ren i (P1 X a b) = ∑ k : Fin (n i), C (X a b fun _ => k) * MvPolynomial.X ⟨i, k⟩ := by
  simp only [P1, ren, map_sum, map_mul, rename_C, rename_X, Fin.prod_univ_one]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (n i))) _ _ fun j => ?_
  have hj : j = fun _ => j 0 := funext fun t => by rw [Fin.fin_one_eq_zero t]
  exact congrArg (fun j' : Fin 1 → Fin (n i) =>
    (C (X a b j') * MvPolynomial.X (⟨i, j' 0⟩ : (i : Fin d) × Fin (n i)) : MvPolynomial (Var n) F)) hj

theorem polyC_eq {r c b : ℕ} (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F)
    (i : Fin d) : polyC M p {i} = (P1 (blkC M p i)).map (ren i) := by
  ext k m
  simp only [polyC, Matrix.of_apply, Matrix.map_apply, ren_P1, polyS_singleton, compS_singleton]
  rfl

theorem polyB_eq {r c b : ℕ} (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F)
    (i : Fin d) : polyB M p {i} = (P1 (blkB M p i)).map (ren i) := by
  ext m l
  simp only [polyB, Matrix.of_apply, Matrix.map_apply, ren_P1, polyS_singleton, compS_singleton]
  rfl

theorem rank_part {r c b : ℕ} (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F)
    (i : Fin d) (h : polyC M p {i} * polyB M p {i} = 0) :
    commRank (blkC M p i) + commRank (blkB M p i) ≤ r := by
  classical
  let R := MvPolynomial ((i : Fin d) × Fin (n i)) F
  let φ := (algebraMap R (FractionRing R)).comp (ren (F := F) (n := n) i).toRingHom
  have hφ : Function.Injective φ := (IsFractionRing.injective R (FractionRing R)).comp (ren_injective i)
  have hC : commRank (blkC M p i) = ((polyC M p {i}).map (algebraMap R (FractionRing R))).rank := by
    rw [polyC_eq, Matrix.map_map, show (algebraMap R (FractionRing R)) ∘ (ren i) = φ from rfl,
      rank_map_injective φ hφ]
    rfl
  have hB : commRank (blkB M p i) = ((polyB M p {i}).map (algebraMap R (FractionRing R))).rank := by
    rw [polyB_eq, Matrix.map_map, show (algebraMap R (FractionRing R)) ∘ (ren i) = φ from rfl,
      rank_map_injective φ hφ]
    rfl
  have hmul : (polyC M p {i}).map (algebraMap R (FractionRing R)) *
      (polyB M p {i}).map (algebraMap R (FractionRing R)) = 0 := by
    rw [← Matrix.map_mul, h, Matrix.map_zero _ (map_zero _)]
  have hsum := Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul
  rw [Fintype.card_fin] at hsum
  rw [hC, hB]
  exact hsum

/-! ### The conversion -/

/-- From the polynomial decomposition to coefficient arrays and commutative ranks. -/
theorem decomp_of_poly : stmt_decomp_of_poly := by
  intro F _ d n r c b M p hP
  obtain ⟨hCB, Qt, hQt, hD⟩ := hP
  refine ⟨fun i => rank_part M p i (hCB i), fun S m l y => (Qt S m l).coeff (monoP (· ∉ S) y), ?_, ?_⟩
  · intro i m l y
    show (Qt (univ.erase i) m l).coeff (monoP (· ∉ univ.erase i) y) = _
    rw [hQt i, monoP_erase]
    simp only [polyB, Matrix.of_apply]
    rw [coeff_polyS, compS_singleton]
    rfl
  · intro k l j
    have h1 : M (Sum.inr k) (Sum.inr l) j = (polyD M p k l).coeff (mono j) := by
      simp only [polyD, Matrix.of_apply]
      rw [mono_eq_monoP_univ, coeff_polyS, compS_univ]
    rw [h1, hD, Matrix.sum_apply, coeff_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Matrix.mul_apply, coeff_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [polyC, Matrix.of_apply]
    rw [coeff_mono_mul S _ _ (fun m' hm' i => degI_of_coeff_polyS hm' i), coeff_polyS]

end PrUb
end MLNC
