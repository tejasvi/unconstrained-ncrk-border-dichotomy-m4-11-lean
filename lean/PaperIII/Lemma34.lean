module

public import PaperIII.Prop35

/-!
# Lemma 3.4: no `8 × 6` space with `crk = 4`, `ncrk = 6` and images spanning `K⁸`

Over an infinite field `K`, from the classification of matrix spaces of commutative rank at most 2
(`Alt3Classification K`):

* `lemma34_core` — for `L ∋ diag(I₄, 0)` with `crk L = 4`, `ncrk L = 6`, at most two columns outside the
  first block, the images of the members of `L` span at most `7` dimensions;
* `lemma34` — every matrix space with `6` columns, `crk = 4` and `ncrk = 6` has images spanning at most `7`
  dimensions; `lemma34_lin` — the same for spaces of linear maps from a `6`-dimensional space.

The proof follows the paper's first steps (`crk Q = crk R = 2`, `ncrk Q = 2`; the case `ncrk R = 3` is
`Alt₃` and its images span at most `3` dimensions). For `ncrk R = 2`, a minimal compression `(U, Y)` of `R(L)`
has size `2`, so it is one of the paper's types `(2, 0)`, `(1, 1)`, `(0, 2)`. Type `(2, 0)` is excluded by
the span of the images. For the types `(1, 1)` and `(0, 2)` the paper argues by coordinates (and, for
`(1, 1)`, with the gcd of the `2 × 2` minors); here one argument covers both:
* `R̄ : K⁴/U → K^m/Y` has full commutative rank, so `Q(L)` maps into `U`;
* `M(B) : U → K^m × K⁴/U`, `u ↦ (R(B) u, [P(B) u])`, vanishes on the image of `Q(B)` at a generic point
  (from `R Q ≡ 0` and `R P Q ≡ 0`), so `crk M(L) ≤ dim U − 2 ≤ 1`, hence `ncrk M(L) ≤ dim U − 2`;
* a compression of `M(L)` lifts to a compression of `L` of size `4` more, so `ncrk L ≤ 4 + dim U − 2 ≤ 5`.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

variable {K : Type*} [Field K]

section Gen

/-- A common generic point for three linear-map-valued functions. -/
theorem exists_generic_lin3 [Infinite K] {a b : Type*} (L : Submodule K (Matrix a b K))
    {V₁ W₁ V₂ W₂ V₃ W₃ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup W₂] [Module K W₂] [FiniteDimensional K W₂]
    [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₃]
    [AddCommGroup W₃] [Module K W₃] [FiniteDimensional K W₃]
    (φ₁ : Matrix a b K →ₗ[K] (V₁ →ₗ[K] W₁)) (φ₂ : Matrix a b K →ₗ[K] (V₂ →ₗ[K] W₂))
    (φ₃ : Matrix a b K →ₗ[K] (V₃ →ₗ[K] W₃)) :
    ∃ B ∈ L, finrank K (LinearMap.range (φ₁ B)) = lcrk (L.map φ₁) ∧
      finrank K (LinearMap.range (φ₂ B)) = lcrk (L.map φ₂) ∧
      finrank K (LinearMap.range (φ₃ B)) = lcrk (L.map φ₃) := by
  obtain ⟨B₁, hB₁, h₁⟩ := exists_rank_eq_lcrk_map L φ₁
  obtain ⟨B₂, hB₂, h₂⟩ := exists_rank_eq_lcrk_map L φ₂
  obtain ⟨B₃, hB₃, h₃⟩ := exists_rank_eq_lcrk_map L φ₃
  obtain ⟨B, hB, hall⟩ := exists_common L
    [RankCond.ofLin φ₁ (lcrk (L.map φ₁)), RankCond.ofLin φ₂ (lcrk (L.map φ₂)),
      RankCond.ofLin φ₃ (lcrk (L.map φ₃))] (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨B₁, hB₁, (RankCond.ofLin_holds _ _ _).mpr h₁.ge⟩
      · exact ⟨B₂, hB₂, (RankCond.ofLin_holds _ _ _).mpr h₂.ge⟩
      · exact ⟨B₃, hB₃, (RankCond.ofLin_holds _ _ _).mpr h₃.ge⟩)
  have g₁ := (RankCond.ofLin_holds φ₁ _ _).mp (hall (RankCond.ofLin φ₁ (lcrk (L.map φ₁))) (by simp))
  have g₂ := (RankCond.ofLin_holds φ₂ _ _).mp (hall (RankCond.ofLin φ₂ (lcrk (L.map φ₂))) (by simp))
  have g₃ := (RankCond.ofLin_holds φ₃ _ _).mp (hall (RankCond.ofLin φ₃ (lcrk (L.map φ₃))) (by simp))
  exact ⟨B, hB, le_antisymm (rank_le_lcrk_map φ₁ hB) g₁, le_antisymm (rank_le_lcrk_map φ₂ hB) g₂,
    le_antisymm (rank_le_lcrk_map φ₃ hB) g₃⟩

/-- **Normal form**, recording also the number of columns: `crk X + a` is the number of columns of `X`. -/
theorem exists_normal_form' {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) :
    ∃ (a b : ℕ) (L : Submodule K (Matrix (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a) K)),
      Matrix.fromBlocks 1 0 0 0 ∈ L ∧ crk L = crk X ∧ ncrk L = ncrk X ∧
      finrank K (lcol (toLinSp X)) ≤ finrank K (lcol (toLinSp L)) ∧ crk X + a = Fintype.card q := by
  obtain ⟨a, b, eV, eW, hmem⟩ := exists_normal_form_lin (toLinSp X) (crk X) (crk_eq_lcrk X).symm
  set Y := (toLinSp X).map (conj eV.symm eW).toLinearMap with hY
  refine ⟨a, b, Y.map (Matrix.toLin' : Matrix (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a) K ≃ₗ[K] _).symm.toLinearMap,
    ⟨_, hmem, by simp⟩, ?_, ?_, ?_, ?_⟩
  · rw [crk_eq_lcrk, toLinSp_map_toLin'_symm, hY, lcrk_map_arrowCongr, ← crk_eq_lcrk]
  · rw [ncrk_eq_lncrk, toLinSp_map_toLin'_symm, hY, lncrk_map_arrowCongr, ← ncrk_eq_lncrk]
  · rw [toLinSp_map_toLin'_symm]
    have h := Submodule.finrank_mono (lcol_le_map_lcol eV.symm eW (toLinSp X))
    rwa [LinearEquiv.finrank_map_eq] at h
  · have := LinearEquiv.finrank_eq eV
    simpa using this

end Gen

section L34

variable [Infinite K] {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
/-- **Lemma 3.4, core.** For `L ∋ diag(I₄, 0)` with `crk L = 4`, `ncrk L = 6` and at most two columns
outside the first block, the images of the members of `L` span at most `7` dimensions. -/
theorem lemma34_core (hcl : Alt3Classification K) (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hr : r = 4) (hn : ncrk L = 6)
    (hn2 : Fintype.card n ≤ 2) : finrank K (lcol (toLinSp L)) ≤ 7 := by
  classical
  by_contra hcol
  -- the numbers: `crk Q = crk R = 2`, `ncrk Q = 2`, `ncrk R ∈ {2, 3}`
  have hsum := crk_blkQ_add_crk_blkR_le L hA hcrk
  have hnQ := ncrk_le_add_ncrk_blkQ L hA hcrk
  have hnR := ncrk_le_add_ncrk_blkR L hA hcrk
  have hQcols : ncrk (L.map blkQ) ≤ Fintype.card n := by
    rw [ncrk_eq_lncrk]
    have := lncrk_le_finrank_dom (toLinSp (L.map blkQ))
    simpa using this
  have hQcrk : crk (L.map blkQ) ≤ Fintype.card n := by
    obtain ⟨B, -, hB⟩ := exists_rank_eq_crk_map L blkQ
    rw [← hB]; exact Matrix.rank_le_card_width _
  have hoQ := spaceBound_one (K := K) _ _ (L.map blkQ)
  have hoR := spaceBound_one (K := K) _ _ (L.map blkR)
  have hzQ := ncrk_eq_zero_of_crk_eq_zero (L.map blkQ)
  have hzR := ncrk_eq_zero_of_crk_eq_zero (L.map blkR)
  have h1Q : 1 ≤ crk (L.map blkQ) := by
    by_contra h
    have := hzQ (by omega)
    omega
  have h1R : 1 ≤ crk (L.map blkR) := by
    by_contra h
    have := hzR (by omega)
    omega
  have hoQ' := hoQ h1Q
  have hoR' := hoR h1R
  have hQ2 : crk (L.map blkQ) = 2 := by omega
  have hR2 : crk (L.map blkR) = 2 := by omega
  rcases Nat.lt_or_ge (ncrk (L.map blkR)) 3 with hR2' | hR3
  swap
  · -- `ncrk R = 3`: `R(L)` is of type `Alt₃`, and the images span at most `4 + 3` dimensions
    obtain ⟨W, hW, hmem⟩ := (hcl _ _ (L.map blkR) hR2 (by omega)).mulVec_mem
    have := finrank_lcol_le L hA hcrk W (fun B hB v => hmem _ (Submodule.mem_map_of_mem hB) v)
    omega
  -- `ncrk R = 2`: a minimal compression `(U, Y)` of `R(L)` has `dim Y + codim U = 2`
  obtain ⟨U, Y, hc, hsize⟩ := exists_min_comp (L.map Rlin)
  rw [lncrk_Rlin, Module.finrank_fin_fun] at hsize
  have hUr : finrank K U ≤ r := by
    have := Submodule.finrank_le U; rwa [Module.finrank_fin_fun] at this
  have hRU : ∀ B ∈ L, ∀ u ∈ U, Rlin B u ∈ Y := fun B hB u hu =>
    hc _ (Submodule.mem_map_of_mem hB) u hu
  rcases Nat.lt_or_ge (finrank K U) r with hU | hU
  swap
  · -- type `(2, 0)`: the images of `R(L)` lie in `Y`, of dimension `2`
    have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    have := finrank_lcol_le L hA hcrk Y (fun B hB v => by
      have := hRU B hB v (by rw [hUtop]; trivial)
      rwa [Rlin_apply] at this)
    omega
  -- types `(1, 1)` and `(0, 2)`: `codim U ∈ {1, 2}`
  have hRQ : ∀ B ∈ L, ∀ x, Rlin B (Qlin B x) = 0 := fun B hB x => by
    have h := (higher_id L hA hcrk hB).2 0
    rw [pow_zero, Matrix.mul_one] at h
    rw [Rlin_apply, Qlin_apply, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have hRPQ : ∀ B ∈ L, ∀ x, Rlin B (Plin B (Qlin B x)) = 0 := fun B hB x => by
    have h := (higher_id L hA hcrk hB).2 1
    rw [pow_one] at h
    rw [Rlin_apply, Plin_apply, Qlin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h,
      Matrix.zero_mulVec]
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
  -- `ncrk R ≤ dim Y + ncrk R̄`, so `codim U ≤ ncrk R̄`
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
    have hlR : lncrk (L.map Rlin) = ncrk (L.map blkR) := lncrk_Rlin L
    have hU₃C : finrank K U₃ ≤ finrank K C := Submodule.finrank_le U₃
    omega
  -- `R̄` has full commutative rank `codim U`
  have hRbar_le : lncrk (L.map Rbar) ≤ finrank K C := lncrk_le_finrank_dom _
  have hlcrk_le : lcrk (L.map Rbar) ≤ finrank K C := by
    obtain ⟨f, -, h⟩ := exists_rank_eq_lcrk (L.map Rbar)
    rw [← h]; exact LinearMap.finrank_range_le f
  have hRb1 : 1 ≤ lcrk (L.map Rbar) := one_le_lcrk_of_lncrk (by omega)
  have hb := (spaceBound_one (K := K)).lin (L.map Rbar) hRb1
  have hfull : lcrk (L.map Rbar) = finrank K C := by omega
  have hinj : ∀ B, finrank K (LinearMap.range (Rbar B)) = finrank K C → ∀ c, Rbar B c = 0 → c = 0 := by
    intro B hB c hc0
    have h := LinearMap.finrank_range_add_finrank_ker (Rbar B)
    have hk : LinearMap.ker (Rbar B) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have : c ∈ LinearMap.ker (Rbar B) := hc0
    rw [hk, Submodule.mem_bot] at this
    exact this
  -- so `Q(L)` maps into `U`
  have hQbar0 : lcrk (L.map Qbar) = 0 := by
    obtain ⟨B, hB, e1, e2⟩ := exists_generic_lin2 L Qbar Rbar
    have := rank_add_rank_le_of_comp_eq_zero (Qbar B) (Rbar B) (hRQbar B hB)
    omega
  have hQU : ∀ B ∈ L, ∀ x, Qlin B x ∈ U := fun B hB x => by
    have := eq_zero_of_lcrk_eq_zero hQbar0 (Submodule.mem_map_of_mem (f := Qbar) hB)
    have hx : projC (Qlin B x) = 0 := by rw [← hQbar, this, LinearMap.zero_apply]
    exact (hkerC _).mp hx
  -- the space `M(B) : U → K^m × K^r/U`, `u ↦ (R(B) u, [P(B) u])`
  obtain ⟨Mlin, hMlin⟩ : ∃ φ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K]
      (U →ₗ[K] ((m → K) × ((Fin r → K) ⧸ U))), ∀ B u, φ B u = (Rlin B u, U.mkQ (Plin B u)) :=
    ⟨{ toFun := fun B => (Rlin B ∘ₗ U.subtype).prod (U.mkQ ∘ₗ Plin B ∘ₗ U.subtype)
       map_add' := fun A B => by ext u <;> simp
       map_smul' := fun c A => by ext u <;> simp },
     fun B u => rfl⟩
  -- `M(B)` vanishes on the image of `Q(B)` where `R̄(B)` is injective
  have hMQ : ∀ B (hB : B ∈ L), finrank K (LinearMap.range (Rbar B)) = finrank K C →
      ∀ x, Mlin B ⟨Qlin B x, hQU B hB x⟩ = 0 := by
    intro B hB hfB x
    rw [hMlin]
    refine Prod.ext ?_ ?_
    · exact hRQ B hB x
    · show U.mkQ (Plin B (Qlin B x)) = 0
      have hc0 : Rbar B (projC (Plin B (Qlin B x))) = 0 := by
        rw [hRbarC B hB, hRPQ B hB x, map_zero]
      have := hinj B hfB _ hc0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact (hkerC _).mp this
  -- `crk M(L) ≤ dim U − 2`
  have hMrank : lcrk (L.map Mlin) + 2 ≤ finrank K U := by
    obtain ⟨B, hB, e1, e2, e3⟩ := exists_generic_lin3 L Qlin Rbar Mlin
    rw [lcrk_Qlin, hQ2] at e1
    obtain ⟨QU, hQU'⟩ : ∃ f : (n → K) →ₗ[K] U, ∀ x, (f x : Fin r → K) = Qlin B x :=
      ⟨(Qlin B).codRestrict U (hQU B hB), fun x => rfl⟩
    have hrange : LinearMap.range (Qlin B) = (LinearMap.range QU).map U.subtype := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨QU x, ⟨x, rfl⟩, hQU' x⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, (hQU' x).symm⟩
    have hrk : finrank K (LinearMap.range QU) = 2 := by
      rw [← e1, hrange, Submodule.finrank_map_subtype_eq]
    have hle : LinearMap.range QU ≤ LinearMap.ker (Mlin B) := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, show QU x = ⟨Qlin B x, hQU B hB x⟩ from Subtype.ext (hQU' x)]
      exact hMQ B hB (by omega) x
    have h1 := Submodule.finrank_mono hle
    have h2 := LinearMap.finrank_range_add_finrank_ker (Mlin B)
    omega
  have hMn : lncrk (L.map Mlin) ≤ lcrk (L.map Mlin) := by
    rcases Nat.eq_zero_or_pos (lcrk (L.map Mlin)) with h0 | h0
    · rw [lncrk_eq_zero_of_lcrk_eq_zero h0, h0]
    · have := (spaceBound_one (K := K)).lin (L.map Mlin) h0
      omega
  -- lifting a minimal compression of `M(L)`: `ncrk L ≤ r + ncrk M(L)`
  have hlift : ncrk L ≤ r + lncrk (L.map Mlin) := by
    obtain ⟨UM, YM, hcM, hsM⟩ := exists_min_comp (L.map Mlin)
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin r ⊕ m → K) →ₗ[K] ((m → K) × ((Fin r → K) ⧸ U)),
        ∀ w, Φ w = (w ∘ Sum.inr, U.mkQ (w ∘ Sum.inl)) :=
      ⟨(LinearMap.funLeft K K (Sum.inr : m → Fin r ⊕ m)).prod
        (U.mkQ ∘ₗ LinearMap.funLeft K K (Sum.inl : Fin r → Fin r ⊕ m)), fun w => rfl⟩
    set UX : Submodule K (Fin r ⊕ n → K) :=
      (UM.map U.subtype).comap (LinearMap.funLeft K K (Sum.inl : Fin r → Fin r ⊕ n)) with hUX
    set YX : Submodule K (Fin r ⊕ m → K) := YM.comap Φ with hYX
    have hcomp : IsCompression L UX YX := by
      intro B hB v hv
      have hS := (higher_id L hA hcrk hB).1
      obtain ⟨u, hu, hvu⟩ := hv
      have hvu' : (u : Fin r → K) = v ∘ Sum.inl := hvu
      have h0 : U.mkQ (B.toBlocks₁₂ *ᵥ (v ∘ Sum.inr)) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← Qlin_apply]
        exact hQU B hB _
      have e : Φ (B *ᵥ v) = Mlin B u := by
        rw [hΦ, hMlin, mulVec_blocks B hS v, Sum.elim_comp_inr, Sum.elim_comp_inl, hvu', Rlin_apply,
          Plin_apply, map_add, h0, add_zero]
      rw [hYX, Submodule.mem_comap, e]
      exact hcM _ (Submodule.mem_map_of_mem hB) u hu
    have hdUX : finrank K UX = finrank K UM + Fintype.card n := by
      rw [hUX, finrank_comap_inl, Submodule.finrank_map_subtype_eq]
    have hkerΦ : finrank K (LinearMap.ker Φ) ≤ finrank K U := by
      have hle : LinearMap.ker Φ ≤ U.map (inlExt K r m) := by
        intro w hw
        rw [LinearMap.mem_ker, hΦ, Prod.mk_eq_zero] at hw
        obtain ⟨h1, h2⟩ := hw
        refine ⟨w ∘ Sum.inl, ?_, ?_⟩
        · rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
        · funext i
          rcases i with i | i
          · rfl
          · exact (congrFun h1 i).symm
      calc finrank K (LinearMap.ker Φ) ≤ finrank K (U.map (inlExt K r m)) := Submodule.finrank_mono hle
        _ = finrank K U := finrank_map_of_injective _ inlExt_injective U
    have hdYX : finrank K YX ≤ finrank K YM + finrank K U := by
      have := finrank_comap_le Φ YM
      rw [hYX]; omega
    have key : ncrk L ≤ finrank K YX + (Fintype.card (Fin r ⊕ n) - finrank K UX) :=
      Nat.sInf_le ⟨UX, YX, hcomp, rfl⟩
    have hUMU : finrank K UM ≤ finrank K U := Submodule.finrank_le UM
    simp only [Fintype.card_sum, Fintype.card_fin] at key
    omega
  omega

/-- **Lemma 3.4** (matrix form): every matrix space with `6` columns, `crk = 4` and `ncrk = 6` has images
spanning at most `7` dimensions. In particular there is no such space of size `8 × 6` whose images span
`K⁸`. -/
theorem lemma34 (hcl : Alt3Classification K) {p q : Type} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (X : Submodule K (Matrix p q K)) (hq : Fintype.card q = 6) (hc : crk X = 4)
    (hn : ncrk X = 6) : finrank K (lcol (toLinSp X)) ≤ 7 := by
  obtain ⟨a, b, L, hA, hcrk, hncrk, hlcol, hcard⟩ := exists_normal_form' X
  have := lemma34_core hcl L hA hcrk hc (by rw [hncrk, hn]) (by simp; omega)
  omega

/-- **Lemma 3.4** (form for spaces of linear maps): a space of linear maps from a `6`-dimensional space with
`lcrk = 4` and `lncrk = 6` has images spanning at most `7` dimensions. -/
theorem lemma34_lin (hcl : Alt3Classification K) {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (X : Submodule K (V →ₗ[K] W)) (hV : finrank K V = 6) (hc : lcrk X = 4) (hn : lncrk X = 6) :
    finrank K (lcol X) ≤ 7 := by
  have h := lemma34 hcl (toMatSp X) (by simp [hV]) (by rw [crk_toMatSp, hc]) (by rw [ncrk_toMatSp, hn])
  have hle := Submodule.finrank_mono (lcol_le_map_lcol (Module.finBasis K V).equivFun
    (Module.finBasis K W).equivFun X)
  rw [LinearEquiv.finrank_map_eq, ← toLinSp_toMatSp] at hle
  omega

end L34

end PaperIII

end
