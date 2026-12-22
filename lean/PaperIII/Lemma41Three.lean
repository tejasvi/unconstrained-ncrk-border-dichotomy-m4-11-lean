module

public import PaperIII.Blocks

/-!
# Lemma 4.1 (3)

`L ∋ diag(I_r, 0)`, `crk L = r`, `ncrk L = 2r − D` over an infinite field `K`, with
* `SpaceBound K 1 1` (`Δ ≥ 1`: `ncrk X ≤ 2 crk X − 1` for `crk X ≥ 1`), and
* `SpaceBound K D r₀` (the hypothesis `Δ(t) ≥ D` for `t ≥ r₀`), both for all matrix spaces over `K`.

If `r ≥ max(D + 1, 2 r₀ + 2D, 4 r₀ + D − 2)` and `D ≥ 1`, then every minimal compression `(U, Y)` of `R(L)`
is `(r − D, 0)` (`lemma41_part3_min_comp`). Consequently `R(L)` maps into a subspace of dimension `r − D`
(`lemma41_part3`), and the images of the members of `L` span at most `2r − D` dimensions
(`finrank_lcol_add_le`).

The proof is the paper's, written with subspaces instead of coordinates:
* `C` is a complement of `U`;
* `R̄(B) : C → K^m/Y` is induced by `R(B)`, and `Q̄(B) : K^n → C` is `Q(B)` followed by the projection
  onto `C` along `U`;
* `(U₁, Y₁)` is a minimal compression of `Q̄(L)`;
* `Q₁₂(B) : U₁ → Y₁` and `R₂₁⁽¹⁾(B) : Y₁ → K^m/Y` are the restrictions, and
  `Q₃₂(B) : U₁ → U` is `Q(B)` followed by the projection onto `U` along `C`.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

section Gen

variable {K : Type*} [Field K]

/-- `B ↦ b ∘ φ(B) ∘ a`. -/
def sandw {E V W V' W' : Type*} [AddCommMonoid E] [Module K E] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] [AddCommMonoid V'] [Module K V'] [AddCommMonoid W'] [Module K W']
    (b : W →ₗ[K] W') (a : V' →ₗ[K] V) (φ : E →ₗ[K] (V →ₗ[K] W)) : E →ₗ[K] (V' →ₗ[K] W') where
  toFun B := b ∘ₗ φ B ∘ₗ a
  map_add' B B' := by ext; simp
  map_smul' c B := by ext; simp

theorem sandw_apply {E V W V' W' : Type*} [AddCommMonoid E] [Module K E] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] [AddCommMonoid V'] [Module K V'] [AddCommMonoid W'] [Module K W']
    (b : W →ₗ[K] W') (a : V' →ₗ[K] V) (φ : E →ₗ[K] (V →ₗ[K] W)) (B : E) (v : V') :
    sandw b a φ B v = b (φ B (a v)) := rfl

/-- If `h ∘ g = 0`, then `rank g + rank h ≤ dim` of the middle space. -/
theorem rank_add_rank_le_of_comp_eq_zero {A B C : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B] [AddCommGroup C] [Module K C]
    (g : A →ₗ[K] B) (h : B →ₗ[K] C) (hc : ∀ x, h (g x) = 0) :
    finrank K (LinearMap.range g) + finrank K (LinearMap.range h) ≤ finrank K B := by
  have hle : LinearMap.range g ≤ LinearMap.ker h := by
    rintro _ ⟨x, rfl⟩; exact hc x
  have h1 := LinearMap.finrank_range_add_finrank_ker h
  have h2 := Submodule.finrank_mono hle
  omega

/-- The block-triangular rank inequality: if `T` maps `U₁` into `U` (`W = U ⊕ C`), then
`rank (π_C ∘ T) + rank (π_U ∘ T|_{U₁}) ≤ rank T`. -/
theorem rank_proj_add_rank_le {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (T : V →ₗ[K] W) {U C : Submodule K W} (hUC : IsCompl U C)
    (U₁ : Submodule K V) (hT : ∀ x ∈ U₁, T x ∈ U) :
    finrank K (LinearMap.range (Submodule.projectionOnto C U hUC.symm ∘ₗ T)) +
      finrank K (LinearMap.range (Submodule.projectionOnto U C hUC ∘ₗ T ∘ₗ U₁.subtype)) ≤
      finrank K (LinearMap.range T) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((Submodule.projectionOnto C U hUC.symm).domRestrict (LinearMap.range T))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_projectionOnto] at hrn
  have h1 : LinearMap.range (Submodule.projectionOnto C U hUC.symm ∘ₗ T) =
      (LinearMap.range T).map (Submodule.projectionOnto C U hUC.symm) := LinearMap.range_comp _ _
  have h2 : finrank K (LinearMap.range (Submodule.projectionOnto U C hUC ∘ₗ T ∘ₗ U₁.subtype)) ≤
      finrank K (U.comap (LinearMap.range T).subtype) := by
    rw [← Submodule.finrank_map_subtype_eq U, ← Submodule.finrank_map_subtype_eq (LinearMap.range T),
      Submodule.map_comap_subtype]
    apply Submodule.finrank_mono
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    have hx := hT x x.2
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    rw [Submodule.projectionOnto_apply_of_mem_left hUC hx]
    exact Submodule.mem_inf.mpr ⟨⟨(x : V), rfl⟩, hx⟩
  rw [h1]
  omega

/-- Lifting compressions along injective maps: if `φ(B) ∘ a = b ∘ φ'(B)` for `B ∈ L`, then
`ncrk φ(L) ≤ (dim V − dim V') + ncrk φ'(L)`. -/
theorem lncrk_map_le_of_factor {E V W V' W' : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] [AddCommGroup W'] [Module K W']
    (L : Submodule K E) (φ : E →ₗ[K] (V →ₗ[K] W)) (φ' : E →ₗ[K] (V' →ₗ[K] W'))
    (a : V' →ₗ[K] V) (ha : Function.Injective a) (b : W' →ₗ[K] W) (hb : Function.Injective b)
    (h : ∀ B ∈ L, ∀ x, φ B (a x) = b (φ' B x)) :
    lncrk (L.map φ) + finrank K V' ≤ finrank K V + lncrk (L.map φ') := by
  obtain ⟨U', Y', hc', hs'⟩ := exists_min_comp (L.map φ')
  have hc : LIsComp (L.map φ) (U'.map a) (Y'.map b) := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨x, hx, rfl⟩
    rw [h B hB x]
    exact ⟨_, hc' _ (Submodule.mem_map_of_mem hB) x hx, rfl⟩
  have := lncrk_le hc
  rw [finrank_map_of_injective _ hb, finrank_map_of_injective _ ha] at this
  have h1 : finrank K U' ≤ finrank K V' := Submodule.finrank_le U'
  have h2 : finrank K V' ≤ finrank K V := LinearMap.finrank_le_finrank_of_injective ha
  omega

theorem rank_le_lcrk_map {E V W : Type*} [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {L : Submodule K E}
    (φ : E →ₗ[K] (V →ₗ[K] W)) {B : E} (hB : B ∈ L) :
    finrank K (LinearMap.range (φ B)) ≤ lcrk (L.map φ) :=
  rank_le_lcrk (Submodule.mem_map_of_mem hB)

theorem exists_rank_eq_lcrk_map {E V W : Type*} [AddCommGroup E] [Module K E] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (L : Submodule K E)
    (φ : E →ₗ[K] (V →ₗ[K] W)) : ∃ B ∈ L, finrank K (LinearMap.range (φ B)) = lcrk (L.map φ) := by
  obtain ⟨f, hf, h⟩ := exists_rank_eq_lcrk (L.map φ)
  obtain ⟨B, hB, rfl⟩ := hf
  exact ⟨B, hB, h⟩

/-- A common generic point for two linear-map-valued functions. -/
theorem exists_generic_lin2 [Infinite K] {a b : Type*} (L : Submodule K (Matrix a b K))
    {V₁ W₁ V₂ W₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup W₂] [Module K W₂] [FiniteDimensional K W₂]
    (φ₁ : Matrix a b K →ₗ[K] (V₁ →ₗ[K] W₁)) (φ₂ : Matrix a b K →ₗ[K] (V₂ →ₗ[K] W₂)) :
    ∃ B ∈ L, finrank K (LinearMap.range (φ₁ B)) = lcrk (L.map φ₁) ∧
      finrank K (LinearMap.range (φ₂ B)) = lcrk (L.map φ₂) := by
  obtain ⟨B₁, hB₁, h₁⟩ := exists_rank_eq_lcrk_map L φ₁
  obtain ⟨B₂, hB₂, h₂⟩ := exists_rank_eq_lcrk_map L φ₂
  obtain ⟨B, hB, hall⟩ := exists_common L
    [RankCond.ofLin φ₁ (lcrk (L.map φ₁)), RankCond.ofLin φ₂ (lcrk (L.map φ₂))] (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨B₁, hB₁, (RankCond.ofLin_holds _ _ _).mpr h₁.ge⟩
      · exact ⟨B₂, hB₂, (RankCond.ofLin_holds _ _ _).mpr h₂.ge⟩)
  have g₁ := (RankCond.ofLin_holds φ₁ _ _).mp (hall (RankCond.ofLin φ₁ (lcrk (L.map φ₁))) (by simp))
  have g₂ := (RankCond.ofLin_holds φ₂ _ _).mp (hall (RankCond.ofLin φ₂ (lcrk (L.map φ₂))) (by simp))
  exact ⟨B, hB, le_antisymm (rank_le_lcrk_map φ₁ hB) g₁, le_antisymm (rank_le_lcrk_map φ₂ hB) g₂⟩

end Gen

variable {K : Type*} [Field K] {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [DecidableEq m] in
theorem lcrk_Qlin (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) :
    lcrk (L.map Qlin) = crk (L.map blkQ) := by rw [crk_eq_lcrk, toLinSp_map_blkQ]

omit [Fintype m] [DecidableEq m] in
theorem lncrk_Qlin (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) :
    lncrk (L.map Qlin) = ncrk (L.map blkQ) := by rw [ncrk_eq_lncrk, toLinSp_map_blkQ]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem lncrk_Rlin (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) :
    lncrk (L.map Rlin) = ncrk (L.map blkR) := by rw [ncrk_eq_lncrk, toLinSp_map_blkR]

variable [Infinite K]

omit [DecidableEq m] in
/-- **The core of Lemma 4.1 (3):** a minimal compression `(U, Y)` of `R(L)` with `U ≠ everything` and
`Y ≠ 0` cannot exist. -/
theorem lemma41_part3_core (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {D r₀ : ℕ}
    (hQ : 2 * crk (L.map blkQ) = r) (hnQ : ncrk (L.map blkQ) + D = r)
    (hnR : ncrk (L.map blkR) + D = r) (hcol : colSpanQ L = ⊤) (hr3 : 4 * r₀ + D ≤ r + 2)
    (hone : SpaceBound K 1 1) (hgen : SpaceBound K D r₀)
    (U : Submodule K (Fin r → K)) (Y : Submodule K (m → K)) (hc : LIsComp (L.map Rlin) U Y)
    (hsize : finrank K Y + (r - finrank K U) + D = r) (hU : finrank K U < r)
    (hY : 1 ≤ finrank K Y) : False := by
  classical
  -- `R(B) Q(B) = 0` and `R(B) U ⊆ Y`
  have hRQ : ∀ B ∈ L, ∀ x, Rlin B (Qlin B x) = 0 := fun B hB x => by
    have h := (higher_id L hA hcrk hB).2 0
    rw [pow_zero, Matrix.mul_one] at h
    rw [Rlin_apply, Qlin_apply, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have hRU : ∀ B ∈ L, ∀ u ∈ U, Rlin B u ∈ Y := fun B hB u hu =>
    hc _ (Submodule.mem_map_of_mem hB) u hu
  -- a complement `C` of `U` and the two projections
  obtain ⟨C, hUC⟩ := Submodule.exists_isCompl U
  have hdimC : finrank K U + finrank K C = r := by
    have := Submodule.finrank_add_eq_of_isCompl hUC
    rwa [Module.finrank_fin_fun] at this
  obtain ⟨projC, hprojC⟩ : ∃ f : (Fin r → K) →ₗ[K] C, f = Submodule.projectionOnto C U hUC.symm :=
    ⟨_, rfl⟩
  obtain ⟨πU, hπU⟩ : ∃ f : (Fin r → K) →ₗ[K] U, f = Submodule.projectionOnto U C hUC := ⟨_, rfl⟩
  have hdec : ∀ v, ((πU v : U) : Fin r → K) + ((projC v : C) : Fin r → K) = v := fun v => by
    have := Submodule.projection_add_projection_eq_self hUC v
    rwa [Submodule.projection_apply, Submodule.projection_apply, ← hprojC, ← hπU] at this
  have hkerC : ∀ v, projC v = 0 ↔ v ∈ U := fun v => by
    rw [← LinearMap.mem_ker, hprojC, Submodule.ker_projectionOnto]
  have hπUfix : ∀ v (hv : v ∈ U), πU v = ⟨v, hv⟩ := fun v hv => by
    rw [hπU]; exact Submodule.projectionOnto_apply_of_mem_left hUC hv
  -- the spaces `R̄`, `Q̄`
  obtain ⟨Rbar, hRbar⟩ : ∃ φ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] (C →ₗ[K] ((m → K) ⧸ Y)),
      ∀ B c, φ B c = Y.mkQ (Rlin B c) := ⟨sandw Y.mkQ C.subtype Rlin, fun B c => rfl⟩
  obtain ⟨Qbar, hQbar⟩ : ∃ φ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] ((n → K) →ₗ[K] C),
      ∀ B x, φ B x = projC (Qlin B x) := ⟨sandw projC LinearMap.id Qlin, fun B x => rfl⟩
  have hRbarC : ∀ B ∈ L, ∀ v, Rbar B (projC v) = Y.mkQ (Rlin B v) := fun B hB v => by
    rw [hRbar]
    conv_rhs => rw [← hdec v, map_add, map_add]
    have h0 : Y.mkQ (Rlin B (πU v : Fin r → K)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hRU B hB _ (πU v).2
    rw [h0, zero_add]
  have hRQbar : ∀ B ∈ L, ∀ x, Rbar B (Qbar B x) = 0 := fun B hB x => by
    rw [hQbar, hRbarC B hB, hRQ B hB, map_zero]
  -- `ncrk R ≤ dim Y + ncrk R̄`
  have hRbar_ge : r - finrank K U ≤ lncrk (L.map Rbar) := by
    obtain ⟨U₃, Y₃, hc₃, hs₃⟩ := exists_min_comp (L.map Rbar)
    have hcomp : LIsComp (L.map Rlin) (U ⊔ U₃.map C.subtype) (Y₃.comap Y.mkQ) := by
      rintro _ ⟨B, hB, rfl⟩ w hw
      obtain ⟨u, hu, c, hc', rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨c₀, hc₀, rfl⟩ := hc'
      rw [Submodule.mem_comap, map_add, map_add, Submodule.subtype_apply]
      have h0 : Y.mkQ (Rlin B u) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hRU B hB u hu
      rw [h0, zero_add, ← hRbar]
      exact hc₃ _ (Submodule.mem_map_of_mem hB) c₀ hc₀
    have hle := lncrk_le hcomp
    have hY₃ : finrank K (Y₃.comap Y.mkQ) = finrank K Y₃ + finrank K Y := by
      rw [finrank_comap_of_surjective _ (Submodule.mkQ_surjective Y), Submodule.ker_mkQ]
    have hU₃ : finrank K ↥(U ⊔ U₃.map C.subtype) = finrank K U + finrank K U₃ := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U (U₃.map C.subtype)
      have hinf : U ⊓ U₃.map C.subtype = ⊥ := by
        refine eq_bot_iff.mpr fun x hx => ?_
        obtain ⟨hxU, c₀, -, rfl⟩ := Submodule.mem_inf.mp hx
        have : (c₀ : Fin r → K) ∈ U ⊓ C := Submodule.mem_inf.mpr ⟨hxU, c₀.2⟩
        rw [hUC.inf_eq_bot, Submodule.mem_bot] at this
        rw [Submodule.mem_bot]; exact this
      rw [hinf, finrank_bot, Submodule.finrank_map_subtype_eq] at h
      omega
    rw [hY₃, hU₃, Module.finrank_fin_fun] at hle
    have hlR : lncrk (L.map Rlin) + D = r := by rw [lncrk_Rlin]; exact hnR
    have hU₃C : finrank K U₃ ≤ finrank K C := Submodule.finrank_le U₃
    omega
  -- `Q̄ ≠ 0`
  have hk₁ : 1 ≤ lcrk (L.map Qbar) := by
    by_contra h0
    have h0' : lcrk (L.map Qbar) = 0 := by omega
    have hle : colSpanQ L ≤ U := by
      refine iSup₂_le fun B hB => ?_
      rintro _ ⟨x, rfl⟩
      have := eq_zero_of_lcrk_eq_zero h0' (Submodule.mem_map_of_mem (f := Qbar) hB)
      have hx : projC (Qlin B x) = 0 := by rw [← hQbar, this, LinearMap.zero_apply]
      rw [hkerC, Qlin_apply] at hx
      exact hx
    rw [hcol, top_le_iff] at hle
    rw [hle, finrank_top, Module.finrank_fin_fun] at hU
    omega
  -- a minimal compression `(U₁, Y₁)` of `Q̄`
  obtain ⟨U₁, Y₁, hc₁, hs₁⟩ := exists_min_comp (L.map Qbar)
  have hQbarU₁ : ∀ B ∈ L, ∀ x ∈ U₁, Qbar B x ∈ Y₁ := fun B hB x hx =>
    hc₁ _ (Submodule.mem_map_of_mem hB) x hx
  have hQbar_le : lncrk (L.map Qbar) ≤ finrank K C := lncrk_le_finrank_cod _
  -- `p₁ = 0`
  have hp₁ : finrank K Y₁ = 0 := by
    by_contra hp
    -- work with `Y₁' = Y₁` as a subspace of `K^r` (inside `C`)
    set Y₁' : Submodule K (Fin r → K) := Y₁.map C.subtype with hY₁'
    have hY₁'C : Y₁' ≤ C := Submodule.map_subtype_le C Y₁
    have hdimY₁' : finrank K Y₁' = finrank K Y₁ := Submodule.finrank_map_subtype_eq C Y₁
    have hQbarY₁' : ∀ B ∈ L, ∀ x ∈ U₁, ((Qbar B x : C) : Fin r → K) ∈ Y₁' := fun B hB x hx =>
      Submodule.mem_map_of_mem (hQbarU₁ B hB x hx)
    obtain ⟨Z, hYZ⟩ := Submodule.exists_isCompl Y₁'
    obtain ⟨projY, hprojY⟩ : ∃ f : (Fin r → K) →ₗ[K] Y₁', f = Submodule.projectionOnto Y₁' Z hYZ :=
      ⟨_, rfl⟩
    obtain ⟨Q12, hQ12⟩ : ∃ φ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] (U₁ →ₗ[K] Y₁'),
        ∀ B x, φ B x = projY (C.subtype (Qbar B x)) :=
      ⟨sandw (projY ∘ₗ C.subtype) U₁.subtype Qbar, fun B x => rfl⟩
    obtain ⟨R21, hR21⟩ : ∃ φ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] (Y₁' →ₗ[K] ((m → K) ⧸ Y)),
        ∀ B y, φ B y = Rbar B (Submodule.inclusion hY₁'C y) :=
      ⟨sandw LinearMap.id (Submodule.inclusion hY₁'C) Rbar, fun B y => rfl⟩
    have hfixY : ∀ B ∈ L, ∀ x : U₁, Submodule.inclusion hY₁'C (Q12 B x) = Qbar B x := fun B hB x => by
      apply Subtype.ext
      rw [Submodule.coe_inclusion, hQ12, hprojY, Submodule.subtype_apply,
        Submodule.projectionOnto_apply_of_mem_left hYZ (hQbarY₁' B hB x x.2)]
    have hcomp0 : ∀ B ∈ L, ∀ x, R21 B (Q12 B x) = 0 := fun B hB x => by
      rw [hR21, hfixY B hB x, hRQbar B hB]
    -- `ncrk Q₁₂ ≥ p₁`
    have h12 := lncrk_map_le_of_factor L Qbar Q12 U₁.subtype U₁.injective_subtype
      (Submodule.inclusion hY₁'C) (Submodule.inclusion_injective hY₁'C)
      (fun B hB x => (hfixY B hB x).symm)
    -- `ncrk R₂₁ ≥ p₁`
    have h21 := lncrk_map_le_of_factor L Rbar R21 (Submodule.inclusion hY₁'C)
      (Submodule.inclusion_injective hY₁'C) LinearMap.id Function.injective_id
      (fun B _ y => (hR21 B y).symm)
    have hdimN : finrank K U₁ ≤ finrank K (n → K) := Submodule.finrank_le U₁
    have hdimY₁ : finrank K Y₁ ≤ finrank K C := Submodule.finrank_le Y₁
    rw [hdimY₁'] at h21
    have hlQ12 : finrank K Y₁ ≤ lncrk (L.map Q12) := by omega
    have hlR21 : finrank K Y₁ ≤ lncrk (L.map R21) := by omega
    have hp1 : 1 ≤ finrank K Y₁ := by omega
    have a12 := hone.lin (L.map Q12) (one_le_lcrk_of_lncrk (by omega))
    have a21 := hone.lin (L.map R21) (one_le_lcrk_of_lncrk (by omega))
    obtain ⟨B, hB, e12, e21⟩ := exists_generic_lin2 L Q12 R21
    have := rank_add_rank_le_of_comp_eq_zero (Q12 B) (R21 B) (hcomp0 B hB)
    rw [hdimY₁'] at this
    omega
  have hY₁ : Y₁ = ⊥ := Submodule.finrank_eq_zero.mp hp₁
  have hQU : ∀ B ∈ L, ∀ x ∈ U₁, Qlin B x ∈ U := fun B hB x hx => by
    have h := hQbarU₁ B hB x hx
    rw [hY₁, Submodule.mem_bot, hQbar, hkerC] at h
    exact h
  -- the space `Q₃₂`
  obtain ⟨Q32, hQ32⟩ : ∃ φ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] (U₁ →ₗ[K] U),
      ∀ B x, φ B x = πU (Qlin B x) :=
    ⟨sandw πU U₁.subtype Qlin, fun B x => sandw_apply πU U₁.subtype Qlin B x⟩
  have hfixU : ∀ B ∈ L, ∀ x : U₁, ((Q32 B x : U) : Fin r → K) = Qlin B x := fun B hB x => by
    rw [hQ32, hπUfix _ (hQU B hB x x.2)]
  have h32 := lncrk_map_le_of_factor L Qlin Q32 U₁.subtype U₁.injective_subtype U.subtype
    U.injective_subtype (fun B hB x => (hfixU B hB x).symm)
  -- `k₁ + k₂ ≤ crk Q = r/2`
  have htri : lcrk (L.map Qbar) + lcrk (L.map Q32) ≤ lcrk (L.map Qlin) := by
    obtain ⟨B, hB, e1, e2⟩ := exists_generic_lin2 L Qbar Q32
    have hQbarB : Qbar B = Submodule.projectionOnto C U hUC.symm ∘ₗ Qlin B :=
      LinearMap.ext fun x => by simp only [hQbar, hprojC, LinearMap.comp_apply]
    have hQ32B : Q32 B = Submodule.projectionOnto U C hUC ∘ₗ Qlin B ∘ₗ U₁.subtype :=
      LinearMap.ext fun x => by simp only [hQ32, hπU, LinearMap.comp_apply, Submodule.subtype_apply]
    have := rank_proj_add_rank_le (Qlin B) hUC U₁ (hQU B hB)
    rw [← hQbarB, ← hQ32B] at this
    have := rank_le_lcrk_map Qlin hB
    omega
  -- the numbers
  have hlQ : lncrk (L.map Qlin) + D = r := by rw [lncrk_Qlin]; exact hnQ
  have hcQ : 2 * lcrk (L.map Qlin) = r := by rw [lcrk_Qlin]; exact hQ
  have hq₁ : lncrk (L.map Qbar) + finrank K U₁ = finrank K (n → K) := by
    rw [hp₁] at hs₁; have := Submodule.finrank_le U₁; omega
  have hdimN : finrank K U₁ ≤ finrank K (n → K) := Submodule.finrank_le U₁
  have hb1 := hone.lin (L.map Qbar) hk₁
  rcases Nat.eq_zero_or_pos (lcrk (L.map Q32)) with hk₂ | hk₂
  · have := lncrk_eq_zero_of_lcrk_eq_zero hk₂
    omega
  have hb2 := hone.lin (L.map Q32) hk₂
  rcases Nat.lt_or_ge (lcrk (L.map Qbar)) r₀ with h1 | h1
  · rcases Nat.lt_or_ge (lcrk (L.map Q32)) r₀ with h2 | h2
    · omega
    · have := hgen.lin (L.map Q32) h2
      omega
  · have := hgen.lin (L.map Qbar) h1
    omega

/-- **Lemma 4.1 (3).** If `r ≥ max(D + 1, 2 r₀ + 2D, 4 r₀ + D − 2)` and `D ≥ 1`, every minimal compression
`(U, Y)` of `R(L)` is `(r − D, 0)`: `U` is everything and `dim Y = r − D`. -/
theorem lemma41_part3_min_comp (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {D r₀ : ℕ} (hD : 1 ≤ D)
    (hn : ncrk L + D = 2 * r) (hr1 : D + 1 ≤ r) (hr2 : 2 * r₀ + 2 * D ≤ r) (hr3 : 4 * r₀ + D ≤ r + 2)
    (hone : SpaceBound K 1 1) (hgen : SpaceBound K D r₀)
    (U : Submodule K (Fin r → K)) (Y : Submodule K (m → K)) (hc : LIsComp (L.map Rlin) U Y)
    (hsize : finrank K Y + (finrank K (Fin r → K) - finrank K U) = lncrk (L.map Rlin)) :
    U = ⊤ ∧ finrank K Y + D = r := by
  obtain ⟨-, hQ, hR, hnQ, hnR⟩ := lemma41_part1_normal L hA hcrk (r₀ := r₀) hn hr1 (by omega)
    (ncrk_le_add_ncrk_blkQ L hA hcrk) (ncrk_le_add_ncrk_blkR L hA hcrk)
    (hone _ _ _) (hone _ _ _) (hgen _ _ _) (hgen _ _ _)
  have hker := lemma41_dR L hA hcrk hQ hR hnQ hnR hgen hr2
  have hcol := lemma41_dQ L hA hcrk hQ hR hnQ hnR hgen hr2
  rw [lncrk_Rlin, Module.finrank_fin_fun] at hsize
  have hUr : finrank K U ≤ r := by
    have := Submodule.finrank_le U; rwa [Module.finrank_fin_fun] at this
  rcases Nat.lt_or_ge (finrank K U) r with hU | hU
  · exfalso
    rcases Nat.eq_zero_or_pos (finrank K Y) with hY | hY
    · -- `Y = 0`: `U` lies in the common kernel of the `R(B)`, which is `0`
      have hY0 : Y = ⊥ := Submodule.finrank_eq_zero.mp hY
      have hUle : U ≤ kerR L := by
        intro u hu
        simp only [kerR, Submodule.mem_iInf, LinearMap.mem_ker]
        intro B hB
        have := hc _ (Submodule.mem_map_of_mem hB) u hu
        rw [hY0, Submodule.mem_bot, Rlin_apply] at this
        exact this
      rw [hker, le_bot_iff] at hUle
      rw [hUle, finrank_bot] at hU hsize
      omega
    · exact lemma41_part3_core L hA hcrk hQ hnQ hnR hcol hr3 hone hgen U Y hc (by omega) hU hY
  · exact ⟨Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega), by omega⟩

/-- **Lemma 4.1 (3), first consequence:** `R(L)` maps into a subspace `Y` with `dim Y = r − D`. -/
theorem lemma41_part3 (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {D r₀ : ℕ} (hD : 1 ≤ D)
    (hn : ncrk L + D = 2 * r) (hr1 : D + 1 ≤ r) (hr2 : 2 * r₀ + 2 * D ≤ r) (hr3 : 4 * r₀ + D ≤ r + 2)
    (hone : SpaceBound K 1 1) (hgen : SpaceBound K D r₀) :
    ∃ Y : Submodule K (m → K), finrank K Y + D = r ∧ ∀ B ∈ L, ∀ v, B.toBlocks₂₁ *ᵥ v ∈ Y := by
  obtain ⟨U, Y, hc, hsize⟩ := exists_min_comp (L.map Rlin)
  obtain ⟨hUtop, hY⟩ := lemma41_part3_min_comp L hA hcrk hD hn hr1 hr2 hr3 hone hgen U Y hc hsize
  refine ⟨Y, hY, fun B hB v => ?_⟩
  have := hc _ (Submodule.mem_map_of_mem hB) v (by rw [hUtop]; trivial)
  rwa [Rlin_apply] at this

/-- **Lemma 4.1 (3), second consequence:** the images of the members of `L` span at most `2r − D` dimensions. -/
theorem finrank_lcol_add_le (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {D r₀ : ℕ} (hD : 1 ≤ D)
    (hn : ncrk L + D = 2 * r) (hr1 : D + 1 ≤ r) (hr2 : 2 * r₀ + 2 * D ≤ r) (hr3 : 4 * r₀ + D ≤ r + 2)
    (hone : SpaceBound K 1 1) (hgen : SpaceBound K D r₀) :
    finrank K (lcol (toLinSp L)) + D ≤ 2 * r := by
  obtain ⟨Y, hY, hR⟩ := lemma41_part3 L hA hcrk hD hn hr1 hr2 hr3 hone hgen
  have := finrank_lcol_le L hA hcrk Y hR
  omega

end PaperIII

end
