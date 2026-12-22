module

public import PaperIII.FinalForms
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Paper III, Sections 3–4, over every field

Lemma 2.1 of the paper (the descent of minimal compressions along an algebraic extension) and its
consequence: the bounds of Theorem 1.2 (1)–(3) for matrix spaces over every field `F`, finite or infinite, with
the commutative rank taken over the algebraic closure.

* `bc K L` — the base change `L_K`, the `K`-span of `L` in `Mat(K)`.
* `act`, `blowup` — the filtration argument of Lemma 2.1: if `F`-matrices act coordinatewise on vectors with
  entries in a finite-dimensional `F`-space `V`, and map a subspace `U` into `W`, then
  `dim U − dim W ≤ dim V · (b − ncrk_F L)`.
* `ncrk_bc_le` — base extension: `ncrk_K(L_K) ≤ ncrk_F(L)` for every field extension `K/F`.
* `ncrk_le_ncrk_bc` — **Lemma 2.1, descent:** `ncrk_F(L) ≤ ncrk_K(L_K)` for every algebraic extension `K/F`.
* `ncrk_bc_eq` — Lemma 2.1 without `PR_F`: `ncrk_K(L_K) = ncrk_F(L)` for every algebraic extension `K/F`.
* `ncrk_le_H12_anyField`, `ncrk_le_two_mul_sub_three_anyField`, `ncrk_log_bound_anyField`,
  `ncrk_superlog_anyField`, `ncrk_superlog_tower_anyField`, `ncrk_logstar_anyField` — the bounds of
  Theorem 1.2 (1)–(3) for matrix spaces over every field `F`, with `crk = crk(L_{F̄})` (the commutative
  rank over the algebraic closure, as in the paper).
-/

@[expose] public section

namespace PaperIII

open Module Matrix

section BC

variable {F : Type*} [Field F] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The base change `L_K` of a matrix space: the `K`-span of the images of the members of `L`. -/
noncomputable def bc (K : Type*) [Field K] [Algebra F K] (L : Submodule F (Matrix m n F)) :
    Submodule K (Matrix m n K) :=
  Submodule.span K ((fun A : Matrix m n F => A.map (algebraMap F K)) '' (L : Set (Matrix m n F)))

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem map_mem_bc (K : Type*) [Field K] [Algebra F K] {L : Submodule F (Matrix m n F)}
    {A : Matrix m n F} (hA : A ∈ L) : A.map (algebraMap F K) ∈ bc K L :=
  Submodule.subset_span ⟨A, hA, rfl⟩

end BC

section Blowup

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {m n : Type} [Fintype m] [Fintype n]

/-- An `F`-matrix acting coordinatewise on vectors with entries in `V`. -/
def act (A : Matrix m n F) : (n → V) →ₗ[F] (m → V) where
  toFun z i := ∑ j, A i j • z j
  map_add' z z' := by funext i; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c z := by funext i; simp [Finset.smul_sum, smul_comm (A _ _) c]

omit [FiniteDimensional F V] [Fintype m] in
theorem act_apply (A : Matrix m n F) (z : n → V) (i : m) : act A z i = ∑ j, A i j • z j := rfl

/-- **The filtration argument of Lemma 2.1**, for vectors with entries in a subspace `S ⊆ V`. -/
theorem blowup_aux (L : Submodule F (Matrix m n F)) :
    ∀ (d : ℕ) (S : Submodule F V), finrank F S = d → ∀ (U : Submodule F (n → V)) (W : Submodule F (m → V)),
      (∀ z ∈ U, ∀ j, z j ∈ S) → (∀ A ∈ L, ∀ z ∈ U, act A z ∈ W) →
      finrank F U + d * ncrk L ≤ finrank F W + d * Fintype.card n := by
  intro d
  induction d with
  | zero =>
    intro S hS U W hUS _
    have hS0 : S = ⊥ := Submodule.finrank_eq_zero.mp hS
    have hU0 : U = ⊥ := by
      refine eq_bot_iff.mpr fun z hz => ?_
      rw [Submodule.mem_bot]
      funext j
      have := hUS z hz j
      rwa [hS0, Submodule.mem_bot] at this
    rw [hU0, finrank_bot]
    omega
  | succ d ih =>
    intro S hS U W hUS hUW
    -- a linear form `f` nonzero on `S`
    have hSne : S ≠ ⊥ := fun h => by rw [h, finrank_bot] at hS; omega
    obtain ⟨s, hsS, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual F V, f s ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hs0 ((Module.forall_dual_apply_eq_zero_iff F s).mp h)
    -- `S' = S ∩ ker f` has dimension `d`
    set S' : Submodule F V := S ⊓ LinearMap.ker f with hS'
    have hS'd : finrank F S' = d := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
      have hr : LinearMap.range (f.domRestrict S) = ⊤ := by
        refine LinearMap.range_eq_top.mpr fun c => ⟨(c / f s) • ⟨s, hsS⟩, ?_⟩
        simp [div_mul_cancel₀ c hf]
      rw [hr, finrank_top, Module.finrank_self] at h1
      have h2 : finrank F (LinearMap.ker (f.domRestrict S)) = finrank F S' := by
        rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
          hS']
      omega
    -- the projections `z ↦ f ∘ z`
    let πn : (n → V) →ₗ[F] (n → F) := LinearMap.pi fun j => f ∘ₗ LinearMap.proj j
    let πm : (m → V) →ₗ[F] (m → F) := LinearMap.pi fun i => f ∘ₗ LinearMap.proj i
    have hπn : ∀ z j, πn z j = f (z j) := fun _ _ => rfl
    have hπm : ∀ z i, πm z i = f (z i) := fun _ _ => rfl
    have hact : ∀ (A : Matrix m n F) z, πm (act A z) = A *ᵥ πn z := fun A z => by
      funext i
      rw [hπm, act_apply, map_sum]
      simp [Matrix.mulVec, dotProduct, hπn]
    -- `U' = U ∩ ker πn`, `W' = W ∩ ker πm`
    set U' := U ⊓ LinearMap.ker πn with hU'
    set W' := W ⊓ LinearMap.ker πm with hW'
    have hU'S : ∀ z ∈ U', ∀ j, z j ∈ S' := fun z hz j => by
      refine Submodule.mem_inf.mpr ⟨hUS z (Submodule.mem_inf.mp hz).1 j, ?_⟩
      have h := (Submodule.mem_inf.mp hz).2
      rw [LinearMap.mem_ker] at h ⊢
      exact (congrFun h j : πn z j = 0)
    have hU'W' : ∀ A ∈ L, ∀ z ∈ U', act A z ∈ W' := fun A hA z hz => by
      refine Submodule.mem_inf.mpr ⟨hUW A hA z (Submodule.mem_inf.mp hz).1, ?_⟩
      have h := (Submodule.mem_inf.mp hz).2
      rw [LinearMap.mem_ker] at h ⊢
      rw [hact, h, Matrix.mulVec_zero]
    have hIH := ih S' hS'd U' W' hU'S hU'W'
    -- `dim U = dim U' + dim πn(U)`, `dim W = dim W' + dim πm(W)`
    have hdimU : finrank F U = finrank F U' + finrank F (U.map πn) := by
      have h := LinearMap.finrank_range_add_finrank_ker (πn.domRestrict U)
      rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
      have h2 : finrank F ((LinearMap.ker πn).comap U.subtype) = finrank F U' := by
        rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, hU', inf_comm]
      omega
    have hdimW : finrank F W = finrank F W' + finrank F (W.map πm) := by
      have h := LinearMap.finrank_range_add_finrank_ker (πm.domRestrict W)
      rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
      have h2 : finrank F ((LinearMap.ker πm).comap W.subtype) = finrank F W' := by
        rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, hW', inf_comm]
      omega
    -- `(πn(U), πm(W))` is a compression of `L`
    have hcomp : IsCompression L (U.map πn) (W.map πm) := by
      intro A hA x hx
      obtain ⟨z, hz, rfl⟩ := hx
      rw [← hact]
      exact Submodule.mem_map_of_mem (hUW A hA z hz)
    have key : ncrk L ≤ finrank F (W.map πm) + (Fintype.card n - finrank F (U.map πn)) :=
      Nat.sInf_le ⟨_, _, hcomp, rfl⟩
    have hX : finrank F (U.map πn) ≤ Fintype.card n := by
      have := Submodule.finrank_le (U.map πn); simpa using this
    rw [hdimU, hdimW, add_one_mul, add_one_mul]
    omega

/-- **The filtration argument of Lemma 2.1:** if `F`-matrices of `L`, acting coordinatewise on vectors with
entries in `V`, map `U` into `W`, then `dim U − dim W ≤ dim V · (b − ncrk L)`. -/
theorem blowup (L : Submodule F (Matrix m n F)) (U : Submodule F (n → V)) (W : Submodule F (m → V))
    (h : ∀ A ∈ L, ∀ z ∈ U, act A z ∈ W) :
    finrank F U + finrank F V * ncrk L ≤ finrank F W + finrank F V * Fintype.card n := by
  have := blowup_aux L (finrank F (⊤ : Submodule F V)) ⊤ rfl U W (fun _ _ _ => Submodule.mem_top) h
  rwa [finrank_top] at this

end Blowup

section Descent

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
  {m n : Type} [Fintype m] [Fintype n]

/-- **Lemma 2.1, base extension:** for every field extension `K/F`, `ncrk_K(L_K) ≤ ncrk_F(L)`. -/
theorem ncrk_bc_le (L : Submodule F (Matrix m n F)) : ncrk (bc K L) ≤ ncrk L := by
  classical
  -- a minimal compression `(U, Y)` of `L`
  obtain ⟨U, Y, hc, hsize⟩ := Nat.sInf_mem (s := {k | ∃ U Y, IsCompression L U Y ∧
      finrank F Y + (Fintype.card n - finrank F U) = k}) ⟨_, ⊤, ⊤, fun _ _ _ _ => trivial, rfl⟩
  let bU := Module.finBasis F U
  let bY := Module.finBasis F Y
  let vU : Fin (finrank F U) → n → K := fun i => algebraMap F K ∘ (bU i : n → F)
  let vY : Fin (finrank F Y) → m → K := fun k => algebraMap F K ∘ (bY k : m → F)
  let UK : Submodule K (n → K) := Submodule.span K (Set.range vU)
  let YK : Submodule K (m → K) := Submodule.span K (Set.range vY)
  have hliU : LinearIndependent K vU :=
    linearIndependent_algebraMap_comp_iff.mpr (bU.linearIndependent.map' U.subtype U.ker_subtype)
  have hdimU : finrank K UK = finrank F U := by
    rw [finrank_span_eq_card hliU, Fintype.card_fin]
  have hdimY : finrank K YK ≤ finrank F Y :=
    (finrank_range_le_card (R := K) vY).trans_eq (Fintype.card_fin _)
  -- the image of `Y` lies in `Y_K`
  have hY : ∀ y ∈ Y, algebraMap F K ∘ y ∈ YK := by
    intro y hy
    have h := congrArg Subtype.val (bY.sum_repr ⟨y, hy⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    have heq : algebraMap F K ∘ y = ∑ k, algebraMap F K (bY.repr ⟨y, hy⟩ k) • vY k := by
      funext r
      have hr : ∑ k, bY.repr ⟨y, hy⟩ k * (bY k : m → F) r = y r := by
        have := congrFun h r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        exact this
      simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vY]
      rw [← hr, map_sum]
      simp only [map_mul]
    rw [heq]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  -- `(U_K, Y_K)` is a compression of `L_K`
  have hc' : IsCompression (bc K L) UK YK := by
    intro A hA u hu
    refine Submodule.span_induction (p := fun A _ => A *ᵥ u ∈ YK) ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨A0, hA0, rfl⟩
      refine Submodule.span_induction (p := fun u _ => A0.map (algebraMap F K) *ᵥ u ∈ YK)
        ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩
        have h1 : A0.map (algebraMap F K) *ᵥ vU i = algebraMap F K ∘ (A0 *ᵥ (bU i : n → F)) := by
          funext r
          simp [vU, Matrix.mulVec, dotProduct, map_sum]
        rw [h1]
        exact hY _ (hc A0 hA0 _ (bU i).2)
      · rw [Matrix.mulVec_zero]; exact YK.zero_mem
      · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact YK.add_mem hx hy
      · intro a x _ hx; rw [Matrix.mulVec_smul]; exact YK.smul_mem a hx
    · rw [Matrix.zero_mulVec]; exact YK.zero_mem
    · intro x y _ _ hx hy; rw [Matrix.add_mulVec]; exact YK.add_mem hx hy
    · intro a x _ hx; rw [Matrix.smul_mulVec]; exact YK.smul_mem a hx
  have h1 : ncrk (bc K L) ≤ finrank K YK + (Fintype.card n - finrank K UK) :=
    Nat.sInf_le ⟨UK, YK, hc', rfl⟩
  have h2 : ncrk L = finrank F Y + (Fintype.card n - finrank F U) := hsize.symm
  rw [hdimU] at h1
  omega

/-- **Lemma 2.1, descent:** for an algebraic extension `K/F`, `ncrk_F(L) ≤ ncrk_K(L_K)`. -/
theorem ncrk_le_ncrk_bc [Algebra.IsAlgebraic F K] (L : Submodule F (Matrix m n F)) :
    ncrk L ≤ ncrk (bc K L) := by
  classical
  -- a minimal compression `(U*, Y*)` of `L_K`
  obtain ⟨Us, Ys, hc, hsize⟩ := Nat.sInf_mem (s := {k | ∃ U Y, IsCompression (bc K L) U Y ∧
      finrank K Y + (Fintype.card n - finrank K U) = k}) ⟨_, ⊤, ⊤, fun _ _ _ _ => trivial, rfl⟩
  set u := finrank K Us with hu
  set w := finrank K Ys with hw
  let bU := Module.finBasis K Us
  let bY := Module.finBasis K Ys
  let bL := Module.finBasis F L
  -- the coordinates of `A_l u_i` in the basis of `Y*`
  have hAu : ∀ l i, (bL l : Matrix m n F).map (algebraMap F K) *ᵥ (bU i : n → K) ∈ Ys := fun l i =>
    hc _ (map_mem_bc K (bL l).2) _ (bU i).2
  let c : Fin (finrank F L) → Fin u → Fin w → K := fun l i k => bY.repr ⟨_, hAu l i⟩ k
  have hc_sum : ∀ l i, (bL l : Matrix m n F).map (algebraMap F K) *ᵥ (bU i : n → K) =
      ∑ k, c l i k • (bY k : m → K) := fun l i => by
    have := bY.sum_repr ⟨_, hAu l i⟩
    have h2 := congrArg Subtype.val this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm
  -- the finite subextension `K₀` generated by all coordinates
  let S : Set K := Set.range (fun p : Fin u × n => (bU p.1 : n → K) p.2) ∪
    Set.range (fun p : Fin w × m => (bY p.1 : m → K) p.2) ∪
    Set.range (fun p : Fin (finrank F L) × Fin u × Fin w => c p.1 p.2.1 p.2.2)
  have : Finite S := Set.Finite.to_subtype (by
    refine Set.Finite.union (Set.Finite.union ?_ ?_) ?_ <;> exact Set.finite_range _)
  let K₀ := IntermediateField.adjoin F S
  have : FiniteDimensional F K₀ := IntermediateField.finiteDimensional_adjoin fun x _ =>
    Algebra.IsIntegral.isIntegral x
  have hS : ∀ x ∈ S, x ∈ K₀ := fun x hx => IntermediateField.subset_adjoin F S hx
  -- the lifted vectors
  let u' : Fin u → n → K₀ := fun i j => ⟨(bU i : n → K) j, hS _ (Or.inl (Or.inl ⟨(i, j), rfl⟩))⟩
  let y' : Fin w → m → K₀ := fun k i => ⟨(bY k : m → K) i, hS _ (Or.inl (Or.inr ⟨(k, i), rfl⟩))⟩
  let c' : Fin (finrank F L) → Fin u → Fin w → K₀ := fun l i k =>
    ⟨c l i k, hS _ (Or.inr ⟨(l, i, k), rfl⟩)⟩
  have hu'v : ∀ i j, ((u' i j : K₀) : K) = (bU i : n → K) j := fun _ _ => rfl
  have hy'v : ∀ k i, ((y' k i : K₀) : K) = (bY k : m → K) i := fun _ _ => rfl
  -- `U = span_{K₀} u'`, `W = span_{K₀} y'`
  let U : Submodule K₀ (n → K₀) := Submodule.span K₀ (Set.range u')
  let W : Submodule K₀ (m → K₀) := Submodule.span K₀ (Set.range y')
  have hu'li : LinearIndependent K₀ u' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h : ∑ i, ((g i : K₀) : K) • (bU i : n → K) = 0 := by
      funext j
      have := congrFun hg j
      have h2 := congrArg (fun x : K₀ => (x : K)) this
      simpa [Finset.sum_apply, hu'v] using h2
    have hind := bU.linearIndependent
    rw [Fintype.linearIndependent_iff] at hind
    have h3 := hind (fun i => ((g i : K₀) : K)) (by
      apply Subtype.ext
      simpa [Submodule.coe_sum, Submodule.coe_smul] using h)
    exact_mod_cast h3 i
  have hdimU : finrank K₀ U = u := by
    rw [finrank_span_eq_card hu'li]; simp
  have hdimW : finrank K₀ W ≤ w := by
    exact (finrank_range_le_card (R := K₀) y').trans_eq (Fintype.card_fin w)
  -- the action of `L` maps `U` into `W`
  have hactK₀ : ∀ (A : Matrix m n F) (z : n → K₀), act A z = A.map (algebraMap F K₀) *ᵥ z :=
    fun A z => by
      funext i
      simp [act_apply, Matrix.mulVec, dotProduct, Algebra.smul_def]
  have hbase : ∀ l i, (bL l : Matrix m n F).map (algebraMap F K₀) *ᵥ u' i ∈ W := fun l i => by
    have heq : (bL l : Matrix m n F).map (algebraMap F K₀) *ᵥ u' i = ∑ k, c' l i k • y' k := by
      funext r
      apply Subtype.ext
      have h := congrFun (hc_sum l i) r
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at h ⊢
      simpa [IntermediateField.algebraMap_apply, hu'v, hy'v] using h
    rw [heq]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hUW : ∀ A ∈ L, ∀ z ∈ U.restrictScalars F, act A z ∈ W.restrictScalars F := by
    intro A hA z hz
    rw [hactK₀]
    -- `A = ∑ β_l bL_l`
    have hArep := bL.sum_repr ⟨A, hA⟩
    have hA' : A = ∑ l, bL.repr ⟨A, hA⟩ l • (bL l : Matrix m n F) := by
      have := congrArg Subtype.val hArep
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    show A.map (algebraMap F K₀) *ᵥ z ∈ W
    refine Submodule.span_induction (p := fun z _ => A.map (algebraMap F K₀) *ᵥ z ∈ W) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i, rfl⟩
      rw [hA']
      have hmap : (∑ l, bL.repr ⟨A, hA⟩ l • (bL l : Matrix m n F)).map (algebraMap F K₀) =
          ∑ l, algebraMap F K₀ (bL.repr ⟨A, hA⟩ l) • (bL l : Matrix m n F).map (algebraMap F K₀) := by
        refine Matrix.ext fun r s => ?_
        simp [Matrix.sum_apply, map_sum, Algebra.smul_def]
      rw [hmap, Matrix.sum_mulVec]
      exact Submodule.sum_mem _ fun l _ => by
        rw [Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ (hbase l i)
    · rw [Matrix.mulVec_zero]; exact W.zero_mem
    · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact W.add_mem hx hy
    · intro a x _ hx; rw [Matrix.mulVec_smul]; exact W.smul_mem a hx
  -- the blowup inequality
  have hb := blowup (V := K₀) L (U.restrictScalars F) (W.restrictScalars F) hUW
  have hFU : finrank F (U.restrictScalars F) = finrank F K₀ * u := by
    rw [← hdimU]; exact (Module.finrank_mul_finrank F K₀ U).symm
  have hFW : finrank F (W.restrictScalars F) = finrank F K₀ * finrank K₀ W :=
    (Module.finrank_mul_finrank F K₀ W).symm
  have he : 0 < finrank F K₀ := Module.finrank_pos
  have hUn : u ≤ Fintype.card n := by
    have := Submodule.finrank_le Us; simpa using this
  rw [hFU, hFW] at hb
  have h1 : finrank F K₀ * (u + ncrk L) ≤ finrank F K₀ * (w + Fintype.card n) := by
    have := Nat.mul_le_mul_left (finrank F K₀) hdimW
    nlinarith [hb, this]
  have h2 := Nat.le_of_mul_le_mul_left h1 he
  have hns : ncrk (bc K L) = w + (Fintype.card n - u) := hsize.symm
  omega

/-- **Lemma 2.1 (without `PR_F`):** for an algebraic extension `K/F`, `ncrk_K(L_K) = ncrk_F(L)`. -/
theorem ncrk_bc_eq [Algebra.IsAlgebraic F K] (L : Submodule F (Matrix m n F)) :
    ncrk (bc K L) = ncrk L :=
  le_antisymm (ncrk_bc_le L) (ncrk_le_ncrk_bc L)

end Descent

section Main

variable (F : Type*) [Field F] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Theorem 1.2 (1)** for matrix spaces over every field `F`: `ncrk_F(L) ≤ H₁₂(crk(L_{F̄}))`. -/
theorem ncrk_le_H12_anyField (L : Submodule F (Matrix m n F)) :
    ncrk L ≤ H12 (crk (bc (AlgebraicClosure F) L)) :=
  (ncrk_le_ncrk_bc L).trans (ncrk_le_H12_final _ m n (bc (AlgebraicClosure F) L) rfl)

/-- **Theorem 1.2 (1), `Δ(r) ≥ 3` for `r ≥ 7`**, for matrix spaces over every field `F`, with
`r = crk(L_{F̄})`. -/
theorem ncrk_le_two_mul_sub_three_anyField (L : Submodule F (Matrix m n F))
    (hL : 7 ≤ crk (bc (AlgebraicClosure F) L)) : ncrk L + 3 ≤ 2 * crk (bc (AlgebraicClosure F) L) := by
  have h1 := ncrk_le_ncrk_bc (K := AlgebraicClosure F) L
  have h2 := ncrk_le_two_mul_sub_three_final (bc (AlgebraicClosure F) L) hL
  omega

/-- **Theorem 1.2 (2)** for matrix spaces over every field `F`, with `r = crk(L_{F̄}) ≥ 1`:
`ncrk_F(L) ≤ 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7}`. -/
theorem ncrk_log_bound_anyField (L : Submodule F (Matrix m n F)) (hL : 1 ≤ crk (bc (AlgebraicClosure F) L)) :
    ncrk L + (Nat.log 2 (crk (bc (AlgebraicClosure F) L)) / 3 + 1 +
      if 7 ≤ crk (bc (AlgebraicClosure F) L) then 1 else 0) ≤ 2 * crk (bc (AlgebraicClosure F) L) := by
  have h1 := ncrk_le_ncrk_bc (K := AlgebraicClosure F) L
  have h2 := ncrk_log_bound_final (bc (AlgebraicClosure F) L) hL
  omega

/-- **Theorem 1.2 (3), main display**, for matrix spaces over every field `F`, with `r = crk(L_{F̄})`. -/
theorem ncrk_superlog_anyField (κ : ℕ) (hκ : 1 ≤ κ) (L : Submodule F (Matrix m n F))
    (hL : Rseq κ ≤ crk (bc (AlgebraicClosure F) L)) :
    cK κ * ∏ j ∈ Finset.range κ, ilog (j + 1) (crk (bc (AlgebraicClosure F) L) : ℝ) ≤
      ((2 * crk (bc (AlgebraicClosure F) L) - ncrk L : ℕ) : ℝ) := by
  have h1 := ncrk_le_ncrk_bc (K := AlgebraicClosure F) L
  have h2 := ncrk_superlog_final κ hκ (bc (AlgebraicClosure F) L) hL
  have h3 : ((2 * crk (bc (AlgebraicClosure F) L) - ncrk (bc (AlgebraicClosure F) L) : ℕ) : ℝ) ≤
      ((2 * crk (bc (AlgebraicClosure F) L) - ncrk L : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left h1 _
  linarith

/-- **Theorem 1.2 (3), every `r ≥ T_{κ+4}`**, for matrix spaces over every field `F`. -/
theorem ncrk_superlog_tower_anyField (κ : ℕ) (hκ : 1 ≤ κ) (L : Submodule F (Matrix m n F))
    (hL : tower (κ + 4) ≤ crk (bc (AlgebraicClosure F) L)) :
    cK κ * ∏ j ∈ Finset.range κ, ilog (j + 1) (crk (bc (AlgebraicClosure F) L) : ℝ) ≤
      ((2 * crk (bc (AlgebraicClosure F) L) - ncrk L : ℕ) : ℝ) :=
  ncrk_superlog_anyField F κ hκ L (by have := Rseq_add_le_tower κ hκ; omega)

/-- **Theorem 1.2 (3), the `log*` form**, for matrix spaces over every field `F`, with `r = crk(L_{F̄}) > T₅`. -/
theorem ncrk_logstar_anyField (L : Submodule F (Matrix m n F))
    (hL : tower 5 < crk (bc (AlgebraicClosure F) L)) :
    6 ≤ logstar (crk (bc (AlgebraicClosure F) L)) ∧
    (1 / 3 / 48 ^ (logstar (crk (bc (AlgebraicClosure F) L)) - 6) : ℝ) *
        ∏ j ∈ Finset.range (logstar (crk (bc (AlgebraicClosure F) L)) - 5),
          ilog (j + 1) (crk (bc (AlgebraicClosure F) L) : ℝ) ≤
      ((2 * crk (bc (AlgebraicClosure F) L) - ncrk L : ℕ) : ℝ) ∧
    ∀ j, 1 ≤ j → j ≤ logstar (crk (bc (AlgebraicClosure F) L)) - 5 →
      (1365 : ℝ) < ilog j (crk (bc (AlgebraicClosure F) L) : ℝ) / 48 := by
  obtain ⟨h1, h2, h3⟩ := ncrk_logstar_final (bc (AlgebraicClosure F) L) hL
  refine ⟨h1, h2.trans ?_, h3⟩
  exact_mod_cast Nat.sub_le_sub_left (ncrk_le_ncrk_bc L) _

end Main

end PaperIII

end
