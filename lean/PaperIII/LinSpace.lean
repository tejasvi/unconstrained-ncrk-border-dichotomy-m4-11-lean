module

public import PaperIII.Generic
public import PaperIII.Defs
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Spaces of linear maps: commutative rank and minimal compression size

For a subspace `X` of `V →ₗ[K] W` (`V`, `W` finite-dimensional):
* `lcrk X` — the largest rank of a map in `X`;
* `LIsComp X U Y` — `f(U) ⊆ Y` for all `f ∈ X`;
* `lncrk X` — the least `dim Y + codim U` over compressions `(U, Y)`;
* `lcol X` — the span of the images.

These are the coordinate-free forms of `crk`, `IsCompression`, `ncrk` of `Defs.lean`:
* `crk_eq_lcrk`, `ncrk_eq_lncrk` — for a matrix space `L`, `crk L` and `ncrk L` are those of
  `L.map toLin'`;
* `lcrk_map_arrowCongr`, `lncrk_map_arrowCongr` — invariance under changes of basis on both sides;
* `SpaceBound K D r₀` — every matrix space over `K` with `crk ≥ r₀` has `ncrk ≤ 2 crk − D`;
  `SpaceBound.lin` transfers it to spaces of linear maps;
* `RankCond.ofLin` — a rank condition on a linear-map-valued function, for `exists_common`.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

section Lin

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The commutative rank of a space of linear maps: the largest rank of a member. -/
noncomputable def lcrk (X : Submodule K (V →ₗ[K] W)) : ℕ :=
  sSup ((fun f : V →ₗ[K] W => finrank K (LinearMap.range f)) '' (X : Set (V →ₗ[K] W)))

/-- `(U, Y)` is a compression of `X`: `f(U) ⊆ Y` for all `f ∈ X`. -/
def LIsComp (X : Submodule K (V →ₗ[K] W)) (U : Submodule K V) (Y : Submodule K W) : Prop :=
  ∀ f ∈ X, ∀ u ∈ U, f u ∈ Y

/-- The minimal compression size `min (dim Y + codim U)`. -/
noncomputable def lncrk (X : Submodule K (V →ₗ[K] W)) : ℕ :=
  sInf {k | ∃ U Y, LIsComp X U Y ∧ finrank K Y + (finrank K V - finrank K U) = k}

/-- The span of the images of the members of `X`. -/
def lcol (X : Submodule K (V →ₗ[K] W)) : Submodule K W := ⨆ f ∈ X, LinearMap.range f

theorem lncrk_le {X : Submodule K (V →ₗ[K] W)} {U : Submodule K V} {Y : Submodule K W}
    (h : LIsComp X U Y) : lncrk X ≤ finrank K Y + (finrank K V - finrank K U) :=
  Nat.sInf_le ⟨U, Y, h, rfl⟩

theorem exists_min_comp (X : Submodule K (V →ₗ[K] W)) :
    ∃ U Y, LIsComp X U Y ∧ finrank K Y + (finrank K V - finrank K U) = lncrk X :=
  Nat.sInf_mem (s := {k | ∃ U Y, LIsComp X U Y ∧ finrank K Y + (finrank K V - finrank K U) = k})
    ⟨_, ⊤, ⊤, fun _ _ _ _ => Submodule.mem_top, rfl⟩

theorem lncrk_le_finrank_dom (X : Submodule K (V →ₗ[K] W)) : lncrk X ≤ finrank K V := by
  have h := lncrk_le (X := X) (U := ⊥) (Y := ⊥) (fun f _ u hu => by
    rw [Submodule.mem_bot] at hu ⊢; rw [hu, map_zero])
  simpa using h

theorem lncrk_le_finrank_cod [FiniteDimensional K V] (X : Submodule K (V →ₗ[K] W)) :
    lncrk X ≤ finrank K W := by
  have h := lncrk_le (X := X) (U := ⊤) (Y := ⊤) (fun _ _ _ _ => Submodule.mem_top)
  simpa using h

variable [FiniteDimensional K W]

theorem bddAbove_rank (X : Submodule K (V →ₗ[K] W)) :
    BddAbove ((fun f : V →ₗ[K] W => finrank K (LinearMap.range f)) '' (X : Set (V →ₗ[K] W))) :=
  ⟨finrank K W, by rintro _ ⟨f, -, rfl⟩; exact Submodule.finrank_le _⟩

theorem rank_le_lcrk {X : Submodule K (V →ₗ[K] W)} {f : V →ₗ[K] W} (hf : f ∈ X) :
    finrank K (LinearMap.range f) ≤ lcrk X :=
  le_csSup (bddAbove_rank X) ⟨f, hf, rfl⟩

theorem exists_rank_eq_lcrk (X : Submodule K (V →ₗ[K] W)) :
    ∃ f ∈ X, finrank K (LinearMap.range f) = lcrk X := by
  have hne : ((fun f : V →ₗ[K] W => finrank K (LinearMap.range f)) ''
      (X : Set (V →ₗ[K] W))).Nonempty := ⟨_, 0, X.zero_mem, rfl⟩
  obtain ⟨f, hf, h⟩ := Nat.sSup_mem hne (bddAbove_rank X)
  exact ⟨f, hf, h⟩

theorem eq_zero_of_lcrk_eq_zero {X : Submodule K (V →ₗ[K] W)} (h : lcrk X = 0) {f : V →ₗ[K] W}
    (hf : f ∈ X) : f = 0 := by
  have := rank_le_lcrk hf
  rw [h, Nat.le_zero, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at this
  exact this

theorem lncrk_eq_zero_of_lcrk_eq_zero {X : Submodule K (V →ₗ[K] W)} (h : lcrk X = 0) :
    lncrk X = 0 := by
  have hc : LIsComp X ⊤ ⊥ := fun f hf u _ => by
    rw [eq_zero_of_lcrk_eq_zero h hf, LinearMap.zero_apply]; exact Submodule.zero_mem _
  have := lncrk_le hc
  simp only [finrank_bot, finrank_top, Nat.sub_self, add_zero] at this
  omega

theorem one_le_lcrk_of_lncrk {X : Submodule K (V →ₗ[K] W)} (h : 1 ≤ lncrk X) : 1 ≤ lcrk X := by
  by_contra h0
  have := lncrk_eq_zero_of_lcrk_eq_zero (X := X) (by omega)
  omega

end Lin

/-! ### Change of basis on both sides -/

section Transport

variable {K : Type*} [Field K]
  {V W V₂ W₂ : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup W₂] [Module K W₂]

/-- Change of basis on both sides: `f ↦ e₂ ∘ f ∘ e₁⁻¹`. -/
noncomputable def conj (e₁ : V ≃ₗ[K] V₂) (e₂ : W ≃ₗ[K] W₂) : (V →ₗ[K] W) ≃ₗ[K] (V₂ →ₗ[K] W₂) :=
  LinearEquiv.arrowCongr e₁ e₂

@[simp] theorem conj_apply (e₁ : V ≃ₗ[K] V₂) (e₂ : W ≃ₗ[K] W₂) (f : V →ₗ[K] W) (x : V₂) :
    conj e₁ e₂ f x = e₂ (f (e₁.symm x)) := rfl

theorem range_arrowCongr (e₁ : V ≃ₗ[K] V₂) (e₂ : W ≃ₗ[K] W₂) (f : V →ₗ[K] W) :
    LinearMap.range (conj e₁ e₂ f) = (LinearMap.range f).map (e₂ : W →ₗ[K] W₂) := by
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_map, conj_apply]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨f (e₁.symm x), ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e₁ x, by simp⟩

theorem finrank_range_arrowCongr (e₁ : V ≃ₗ[K] V₂) (e₂ : W ≃ₗ[K] W₂) (f : V →ₗ[K] W) :
    finrank K (LinearMap.range (conj e₁ e₂ f)) = finrank K (LinearMap.range f) := by
  rw [range_arrowCongr]; exact LinearEquiv.finrank_map_eq e₂ _

theorem lcrk_map_arrowCongr (e₁ : V ≃ₗ[K] V₂) (e₂ : W ≃ₗ[K] W₂) (X : Submodule K (V →ₗ[K] W)) :
    lcrk (X.map (conj e₁ e₂).toLinearMap) = lcrk X := by
  unfold lcrk
  congr 1
  ext k
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, hf, (finrank_range_arrowCongr e₁ e₂ f).symm⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, ⟨f, hf, rfl⟩, finrank_range_arrowCongr e₁ e₂ f⟩

theorem lncrk_map_arrowCongr_le (e₁ : V ≃ₗ[K] V₂) (e₂ : W ≃ₗ[K] W₂) (X : Submodule K (V →ₗ[K] W)) :
    lncrk (X.map (conj e₁ e₂).toLinearMap) ≤ lncrk X := by
  obtain ⟨U, Y, hc, hsize⟩ := exists_min_comp X
  have hc' : LIsComp (X.map (conj e₁ e₂).toLinearMap)
      (U.map (e₁ : V →ₗ[K] V₂)) (Y.map (e₂ : W →ₗ[K] W₂)) := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨u, hu, rfl⟩
    refine ⟨f u, hc f hf u hu, ?_⟩
    simp
  have := lncrk_le hc'
  rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, ← LinearEquiv.finrank_eq e₁] at this
  omega

theorem map_arrowCongr_symm (e₁ : V ≃ₗ[K] V₂) (e₂ : W ≃ₗ[K] W₂) (X : Submodule K (V →ₗ[K] W)) :
    (X.map (conj e₁ e₂).toLinearMap).map
      (conj e₁.symm e₂.symm).toLinearMap = X := by
  ext g
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have e : (conj e₁.symm e₂.symm) ((conj e₁ e₂) f) = f := by ext x; simp
    show (conj e₁.symm e₂.symm) ((conj e₁ e₂) f) ∈ X
    rw [e]; exact hf
  · intro hg
    refine ⟨conj e₁ e₂ g, ⟨g, hg, rfl⟩, ?_⟩
    ext x
    simp

theorem lncrk_map_arrowCongr (e₁ : V ≃ₗ[K] V₂) (e₂ : W ≃ₗ[K] W₂) (X : Submodule K (V →ₗ[K] W)) :
    lncrk (X.map (conj e₁ e₂).toLinearMap) = lncrk X := by
  refine le_antisymm (lncrk_map_arrowCongr_le e₁ e₂ X) ?_
  have := lncrk_map_arrowCongr_le e₁.symm e₂.symm
    (X.map (conj e₁ e₂).toLinearMap)
  rwa [map_arrowCongr_symm] at this

theorem lcol_le_map_lcol (e₁ : V ≃ₗ[K] V₂) (e₂ : W ≃ₗ[K] W₂) (X : Submodule K (V →ₗ[K] W)) :
    lcol X ≤ (lcol (X.map (conj e₁ e₂).toLinearMap)).map
      (e₂.symm : W₂ →ₗ[K] W) := by
  refine iSup₂_le fun f hf => ?_
  rintro _ ⟨v, rfl⟩
  refine ⟨conj e₁ e₂ f (e₁ v), ?_, by simp⟩
  have hmem : conj e₁ e₂ f ∈
      X.map (conj e₁ e₂).toLinearMap := ⟨f, hf, rfl⟩
  exact (le_iSup₂ (f := fun g (_ : g ∈ X.map (conj e₁ e₂).toLinearMap) => LinearMap.range g) _ hmem) ⟨_, rfl⟩

end Transport

theorem map_symm_map_equiv {K : Type*} [Field K] {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (e : M ≃ₗ[K] N) (p : Submodule K N) : (p.map (e.symm : N →ₗ[K] M)).map (e : M →ₗ[K] N) = p := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩

/-! ### Matrix spaces -/

section Matrix

variable {K : Type*} [Field K] {m n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix space as a space of linear maps. -/
noncomputable abbrev toLinSp (L : Submodule K (Matrix m n K)) : Submodule K ((n → K) →ₗ[K] (m → K)) :=
  L.map (Matrix.toLin' : Matrix m n K ≃ₗ[K] ((n → K) →ₗ[K] (m → K))).toLinearMap

theorem crk_eq_lcrk (L : Submodule K (Matrix m n K)) : crk L = lcrk (toLinSp L) := by
  unfold crk lcrk
  congr 1
  ext k
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, ⟨A, hA, rfl⟩, by rw [Matrix.toLin'_apply']; rfl⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨A, hA, by rw [Matrix.toLin'_apply']; rfl⟩

theorem ncrk_eq_lncrk (L : Submodule K (Matrix m n K)) : ncrk L = lncrk (toLinSp L) := by
  unfold ncrk lncrk
  congr 1
  ext k
  have hcard : Fintype.card n = finrank K (n → K) := (Module.finrank_fintype_fun_eq_card K).symm
  constructor
  · rintro ⟨U, Y, hc, rfl⟩
    refine ⟨U, Y, ?_, by rw [hcard]⟩
    rintro _ ⟨A, hA, rfl⟩ u hu
    simpa [Matrix.toLin'_apply] using hc A hA u hu
  · rintro ⟨U, Y, hc, rfl⟩
    refine ⟨U, Y, fun A hA u hu => ?_, by rw [hcard]⟩
    simpa [Matrix.toLin'_apply] using hc _ ⟨A, hA, rfl⟩ u hu

end Matrix

/-! ### Bounds on all matrix spaces, and their transfer -/

/-- Every matrix space over `K` of commutative rank at least `r₀` has `ncrk ≤ 2 crk − D`. -/
def SpaceBound (K : Type*) [Field K] (D r₀ : ℕ) : Prop :=
  ∀ (p q : Type) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)), r₀ ≤ crk X → ncrk X + D ≤ 2 * crk X

section Transfer

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]

/-- The matrix space of a space of linear maps, in bases of `V` and `W`. -/
noncomputable def toMatSp (X : Submodule K (V →ₗ[K] W)) :
    Submodule K (Matrix (Fin (finrank K W)) (Fin (finrank K V)) K) :=
  (X.map (conj (Module.finBasis K V).equivFun (Module.finBasis K W).equivFun).toLinearMap).map
    (Matrix.toLin' : Matrix (Fin (finrank K W)) (Fin (finrank K V)) K ≃ₗ[K] _).symm.toLinearMap

theorem toLinSp_toMatSp (X : Submodule K (V →ₗ[K] W)) :
    toLinSp (toMatSp X) = X.map (conj (Module.finBasis K V).equivFun (Module.finBasis K W).equivFun).toLinearMap := by
  unfold toLinSp toMatSp
  exact map_symm_map_equiv _ _

theorem crk_toMatSp (X : Submodule K (V →ₗ[K] W)) : crk (toMatSp X) = lcrk X := by
  rw [crk_eq_lcrk, toLinSp_toMatSp, lcrk_map_arrowCongr]

theorem ncrk_toMatSp (X : Submodule K (V →ₗ[K] W)) : ncrk (toMatSp X) = lncrk X := by
  rw [ncrk_eq_lncrk, toLinSp_toMatSp, lncrk_map_arrowCongr]

/-- **Transfer** of `SpaceBound` to spaces of linear maps between finite-dimensional spaces. -/
theorem SpaceBound.lin {D r₀ : ℕ} (h : SpaceBound K D r₀) (X : Submodule K (V →ₗ[K] W))
    (hr : r₀ ≤ lcrk X) : lncrk X + D ≤ 2 * lcrk X := by
  have := h _ _ (toMatSp X) (by rw [crk_toMatSp]; exact hr)
  rwa [crk_toMatSp, ncrk_toMatSp] at this

end Transfer

/-! ### Rank conditions on linear-map-valued functions -/

section Cond

variable {K : Type*} [Field K] {m n : Type*}
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]

/-- The rank condition `rank φ(B) ≥ k` for `φ` with values in `V →ₗ[K] W`. -/
noncomputable def RankCond.ofLin (φ : Matrix m n K →ₗ[K] (V →ₗ[K] W)) (k : ℕ) : RankCond K m n :=
  ⟨Fin (finrank K W), Fin (finrank K V),
    (Matrix.toLin' : Matrix (Fin (finrank K W)) (Fin (finrank K V)) K ≃ₗ[K] _).symm.toLinearMap ∘ₗ
      (conj (Module.finBasis K V).equivFun (Module.finBasis K W).equivFun).toLinearMap ∘ₗ φ, k⟩

theorem RankCond.ofLin_holds (φ : Matrix m n K →ₗ[K] (V →ₗ[K] W)) (k : ℕ) (B : Matrix m n K) :
    (RankCond.ofLin φ k).Holds B ↔ k ≤ finrank K (LinearMap.range (φ B)) := by
  unfold RankCond.Holds RankCond.ofLin
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [Matrix.rank, ← Matrix.toLin'_apply', LinearEquiv.apply_symm_apply, finrank_range_arrowCongr]

end Cond

end PaperIII

end
