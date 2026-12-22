module

public import PaperIII.Lemma41Three

/-!
# Blocks of a minimal compression

A general form of the block analysis in the proof of Lemma 4.1 (3), used again in Lemma 4.2. Let
`Rf(B) : V → M` and `Qf(B) : N → V` depend linearly on `B` in a matrix space `L` over an infinite field, with
`Rf(B) Qf(B) = 0` for `B ∈ L`, and assume `Δ ≥ 1` on all matrix spaces. For a minimal compression `(U, Y)` of
`Rf(L)` and a complement `C` of `U` (`compBlocks`):
* `R̄(B) : C → M/Y`, induced by `Rf(B)`, has `ncrk R̄(L) ≥ dim C`;
* `Q̄(B) : N → C`, `Qf(B)` followed by the projection onto `C` along `U`, has a minimal compression of the
  form `(U₁, 0)`, so `Qf(B)(U₁) ⊆ U` and `ncrk Q̄(L) = codim U₁`;
* `crk R̄(L) + crk Q̄(L) ≤ dim C`.

`rank_quot_add_rank_le` is the block-triangular rank inequality `rank R̄ + rank R|_U ≤ rank R`.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

variable {K : Type*} [Field K]

/-- If `T(U) ⊆ Y`, then `rank (T|_C mod Y) + rank (T|_U) ≤ rank T`. -/
theorem rank_quot_add_rank_le {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (T : V →ₗ[K] W) (U : Submodule K V) (Y : Submodule K W) (C : Submodule K V)
    (hT : ∀ u ∈ U, T u ∈ Y) :
    finrank K (LinearMap.range (Y.mkQ ∘ₗ T ∘ₗ C.subtype)) +
      finrank K (LinearMap.range (T ∘ₗ U.subtype)) ≤ finrank K (LinearMap.range T) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Y.mkQ.domRestrict (LinearMap.range T))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at hrn
  have h1 : finrank K (LinearMap.range (Y.mkQ ∘ₗ T ∘ₗ C.subtype)) ≤
      finrank K ((LinearMap.range T).map Y.mkQ) := by
    apply Submodule.finrank_mono
    rintro _ ⟨x, rfl⟩
    exact ⟨T (x : V), ⟨(x : V), rfl⟩, rfl⟩
  have h2 : finrank K (LinearMap.range (T ∘ₗ U.subtype)) ≤
      finrank K (Y.comap (LinearMap.range T).subtype) := by
    rw [← Submodule.finrank_map_subtype_eq (LinearMap.range T), Submodule.map_comap_subtype]
    apply Submodule.finrank_mono
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_inf.mpr ⟨⟨(x : V), rfl⟩, hT x x.2⟩
  omega

variable [Infinite K]

/-- **Blocks of a minimal compression** (see the module docstring). -/
theorem compBlocks {a b : Type*} {V N M : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (L : Submodule K (Matrix a b K)) (Rf : Matrix a b K →ₗ[K] (V →ₗ[K] M))
    (Qf : Matrix a b K →ₗ[K] (N →ₗ[K] V)) (hRQ : ∀ B ∈ L, ∀ x, Rf B (Qf B x) = 0)
    (hone : SpaceBound K 1 1) (U : Submodule K V) (Y : Submodule K M) (hc : LIsComp (L.map Rf) U Y)
    (hsize : finrank K Y + (finrank K V - finrank K U) = lncrk (L.map Rf)) :
    ∃ (C : Submodule K V) (hUC : IsCompl U C) (Rbar : Matrix a b K →ₗ[K] (C →ₗ[K] (M ⧸ Y)))
      (Qbar : Matrix a b K →ₗ[K] (N →ₗ[K] C)) (U₁ : Submodule K N),
      finrank K U + finrank K C = finrank K V ∧
      finrank K C ≤ lncrk (L.map Rbar) ∧
      (∀ B ∈ L, ∀ x ∈ U₁, Qf B x ∈ U) ∧
      lncrk (L.map Qbar) + finrank K U₁ = finrank K N ∧
      lcrk (L.map Rbar) + lcrk (L.map Qbar) ≤ finrank K C ∧
      (∀ B (c : C), Rbar B c = Y.mkQ (Rf B c)) ∧
      (∀ B x, Qbar B x = Submodule.projectionOnto C U hUC.symm (Qf B x)) := by
  classical
  have hRU : ∀ B ∈ L, ∀ u ∈ U, Rf B u ∈ Y := fun B hB u hu =>
    hc _ (Submodule.mem_map_of_mem hB) u hu
  -- a complement `C` of `U` and the two projections
  obtain ⟨C, hUC⟩ := Submodule.exists_isCompl U
  have hdimC : finrank K U + finrank K C = finrank K V := Submodule.finrank_add_eq_of_isCompl hUC
  obtain ⟨projC, hprojC⟩ : ∃ f : V →ₗ[K] C, f = Submodule.projectionOnto C U hUC.symm :=
    ⟨_, rfl⟩
  obtain ⟨πU, hπU⟩ : ∃ f : V →ₗ[K] U, f = Submodule.projectionOnto U C hUC := ⟨_, rfl⟩
  have hdec : ∀ v, ((πU v : U) : V) + ((projC v : C) : V) = v := fun v => by
    have := Submodule.projection_add_projection_eq_self hUC v
    rwa [Submodule.projection_apply, Submodule.projection_apply, ← hprojC, ← hπU] at this
  have hkerC : ∀ v, projC v = 0 ↔ v ∈ U := fun v => by
    rw [← LinearMap.mem_ker, hprojC, Submodule.ker_projectionOnto]
  have hπUfix : ∀ v (hv : v ∈ U), πU v = ⟨v, hv⟩ := fun v hv => by
    rw [hπU]; exact Submodule.projectionOnto_apply_of_mem_left hUC hv
  -- the spaces `R̄`, `Q̄`
  obtain ⟨Rbar, hRbar⟩ : ∃ φ : Matrix a b K →ₗ[K] (C →ₗ[K] (M ⧸ Y)),
      ∀ B c, φ B c = Y.mkQ (Rf B c) := ⟨sandw Y.mkQ C.subtype Rf, fun B c => rfl⟩
  obtain ⟨Qbar, hQbar⟩ : ∃ φ : Matrix a b K →ₗ[K] (N →ₗ[K] C),
      ∀ B x, φ B x = projC (Qf B x) := ⟨sandw projC LinearMap.id Qf, fun B x => rfl⟩
  have hRbarC : ∀ B ∈ L, ∀ v, Rbar B (projC v) = Y.mkQ (Rf B v) := fun B hB v => by
    rw [hRbar]
    conv_rhs => rw [← hdec v, map_add, map_add]
    have h0 : Y.mkQ (Rf B (πU v : V)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hRU B hB _ (πU v).2
    rw [h0, zero_add]
  have hRQbar : ∀ B ∈ L, ∀ x, Rbar B (Qbar B x) = 0 := fun B hB x => by
    rw [hQbar, hRbarC B hB, hRQ B hB, map_zero]
  -- `ncrk R ≤ dim Y + ncrk R̄`
  have hRbar_ge : finrank K C ≤ lncrk (L.map Rbar) := by
    obtain ⟨U₃, Y₃, hc₃, hs₃⟩ := exists_min_comp (L.map Rbar)
    have hcomp : LIsComp (L.map Rf) (U ⊔ U₃.map C.subtype) (Y₃.comap Y.mkQ) := by
      rintro _ ⟨B, hB, rfl⟩ w hw
      obtain ⟨u, hu, c, hc', rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨c₀, hc₀, rfl⟩ := hc'
      rw [Submodule.mem_comap, map_add, map_add, Submodule.subtype_apply]
      have h0 : Y.mkQ (Rf B u) = 0 := by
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
        have : (c₀ : V) ∈ U ⊓ C := Submodule.mem_inf.mpr ⟨hxU, c₀.2⟩
        rw [hUC.inf_eq_bot, Submodule.mem_bot] at this
        rw [Submodule.mem_bot]; exact this
      rw [hinf, finrank_bot, Submodule.finrank_map_subtype_eq] at h
      omega
    rw [hY₃, hU₃] at hle
    have hU₃C : finrank K U₃ ≤ finrank K C := Submodule.finrank_le U₃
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
    set Y₁' : Submodule K V := Y₁.map C.subtype with hY₁'
    have hY₁'C : Y₁' ≤ C := Submodule.map_subtype_le C Y₁
    have hdimY₁' : finrank K Y₁' = finrank K Y₁ := Submodule.finrank_map_subtype_eq C Y₁
    have hQbarY₁' : ∀ B ∈ L, ∀ x ∈ U₁, ((Qbar B x : C) : V) ∈ Y₁' := fun B hB x hx =>
      Submodule.mem_map_of_mem (hQbarU₁ B hB x hx)
    obtain ⟨Z, hYZ⟩ := Submodule.exists_isCompl Y₁'
    obtain ⟨projY, hprojY⟩ : ∃ f : V →ₗ[K] Y₁', f = Submodule.projectionOnto Y₁' Z hYZ :=
      ⟨_, rfl⟩
    obtain ⟨Q12, hQ12⟩ : ∃ φ : Matrix a b K →ₗ[K] (U₁ →ₗ[K] Y₁'),
        ∀ B x, φ B x = projY (C.subtype (Qbar B x)) :=
      ⟨sandw (projY ∘ₗ C.subtype) U₁.subtype Qbar, fun B x => rfl⟩
    obtain ⟨R21, hR21⟩ : ∃ φ : Matrix a b K →ₗ[K] (Y₁' →ₗ[K] (M ⧸ Y)),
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
    have hdimN : finrank K U₁ ≤ finrank K N := Submodule.finrank_le U₁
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
  have hQU : ∀ B ∈ L, ∀ x ∈ U₁, Qf B x ∈ U := fun B hB x hx => by
    have h := hQbarU₁ B hB x hx
    rw [hY₁, Submodule.mem_bot, hQbar, hkerC] at h
    exact h
  have hsum : lcrk (L.map Rbar) + lcrk (L.map Qbar) ≤ finrank K C := by
    obtain ⟨B, hB, e1, e2⟩ := exists_generic_lin2 L Qbar Rbar
    have := rank_add_rank_le_of_comp_eq_zero (Qbar B) (Rbar B) (hRQbar B hB)
    omega
  refine ⟨C, hUC, Rbar, Qbar, U₁, hdimC, hRbar_ge, hQU, ?_, hsum, hRbar, fun B x => by
    rw [hQbar, hprojC]⟩
  rw [hp₁] at hs₁
  have := Submodule.finrank_le U₁
  omega

end PaperIII

end
