module

public import PaperIII.Lemma34

/-!
# Proposition 3.5, case `r = 8`: `M(8) ≤ 13`

Over an infinite field `K`, from the classification of matrix spaces of commutative rank at most 2
(`Alt3Classification K`) and `M(4) ≤ 6`:

* `top8_kerR`, `top8_colSpanQ` — for `L ∋ diag(I₈, 0)` with `crk L = 8`, `crk Q = crk R = 4` and
  `ncrk Q = ncrk R = 6`: `d_R = d_Q = 8`;
* `top8_core` — a minimal compression `(U, Y)` of `R(L)` with `U` not everything and `Y ≠ 0` cannot exist; so,
  with `d_R = 8`, every minimal compression of `R(L)` is `(6, 0)`, and `top8_comp` states the consequence used:
  the images of the `R(B)` lie in a subspace of dimension at most `6`;
* `ncrkBound_eight` — **Proposition 3.5, case `r = 8`**: every matrix space with `crk = 8` has `ncrk ≤ 13`.
  Applied to the transpose, `top8_comp` makes `Q(L)` vanish on a subspace of codimension at most `6`; the
  restriction `Q₀` of `Q(L)` to a complement has `6` columns, `crk = 4`, `ncrk = 6` and images spanning `8`
  dimensions, which `lemma34_lin` (Lemma 3.4) excludes;
* `ncrk_le_H12_cls`, `ncrk_le_two_mul_sub_three_cls`, `ncrk_log_bound_cls` — Theorem 1.2 (1)–(2) for matrix
  spaces from the classification and `M(4) ≤ 6` only.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

variable {K : Type*} [Field K]

section Gen

/-- Two spaces with the same images member by member have the same commutative rank. -/
theorem lcrk_map_eq_of_range {E V V' W : Type*} [AddCommGroup E] [Module K E] [AddCommGroup V]
    [Module K V] [AddCommGroup V'] [Module K V'] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (L : Submodule K E) (φ : E →ₗ[K] (V →ₗ[K] W)) (ψ : E →ₗ[K] (V' →ₗ[K] W))
    (h : ∀ B ∈ L, LinearMap.range (φ B) = LinearMap.range (ψ B)) : lcrk (L.map φ) = lcrk (L.map ψ) := by
  obtain ⟨B₁, hB₁, e₁⟩ := exists_rank_eq_lcrk_map L φ
  obtain ⟨B₂, hB₂, e₂⟩ := exists_rank_eq_lcrk_map L ψ
  have a := rank_le_lcrk_map φ hB₂
  have b := rank_le_lcrk_map ψ hB₁
  rw [h B₂ hB₂] at a
  rw [← h B₁ hB₁] at b
  omega

end Gen

section Top8

variable [Infinite K] {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **First level, `d_R = 8`:** for `L ∋ diag(I₈, 0)` with `crk L = 8`, `crk Q = crk R = 4` and
`ncrk Q = ncrk R = 6`, the common kernel of the `R(B)` is `0`. -/
theorem top8_kerR (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hr : r = 8)
    (hQ : crk (L.map blkQ) = 4) (hR : crk (L.map blkR) = 4)
    (hnQ : ncrk (L.map blkQ) = 6) (hnR : ncrk (L.map blkR) = 6) (sb : SpaceBound K 2 3) :
    kerR L = ⊥ := by
  set e := finrank K (kerR L) with he
  -- `R(L)` has the compression `(E, 0)`: `6 ≤ r − e`
  have heD : e ≤ 2 := by
    have hcomp : ncrk (L.map blkR) ≤ 0 + (Fintype.card (Fin r) - finrank K (kerR L)) := by
      refine Nat.sInf_le ⟨kerR L, ⊥, fun A hA u hu => ?_, by simp⟩
      obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hA
      have : u ∈ LinearMap.ker B.toBlocks₂₁.mulVecLin :=
        (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hu B) hB
      simpa [blkR] using this
    have hEle : e ≤ r := by
      have := Submodule.finrank_le (kerR L); simpa using this
    simp only [Fintype.card_fin] at hcomp
    omega
  obtain ⟨P, φ, -, -, hcrkφ, hlift⟩ := proj_kerR L hA hcrk (by omega)
  rcases Nat.lt_or_ge e 1 with h0 | h1
  · exact Submodule.finrank_eq_zero.mp (by omega)
  exfalso
  -- `crk (P Q(L)) = 4 − e ∈ {2, 3}`, and `6 ≤ e + ncrk (P Q(L)) ≤ 5`
  have hb := spaceBound_one (K := K) _ _ (L.map φ) (by omega)
  rcases Nat.lt_or_ge (crk (L.map φ)) 3 with h | h
  · omega
  · have := sb _ _ (L.map φ) h
    omega

/-- **First level, `d_Q = 8`** (by transposition from `top8_kerR`). -/
theorem top8_colSpanQ (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hr : r = 8)
    (hQ : crk (L.map blkQ) = 4) (hR : crk (L.map blkR) = 4)
    (hnQ : ncrk (L.map blkQ) = 6) (hnR : ncrk (L.map blkR) = 6) (sb : SpaceBound K 2 3) :
    colSpanQ L = ⊤ := by
  have hAt : Matrix.fromBlocks 1 0 0 0 ∈ L.map (tr (Fin r ⊕ m) (Fin r ⊕ n)) :=
    ⟨_, hA, fromBlocks_one_tr⟩
  have hcrkt : crk (L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))) = r := by rw [crk_map_tr, hcrk]
  have hker := top8_kerR (L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))) hAt hcrkt hr
    (by rw [map_blkQ_transpose, crk_map_tr, hR]) (by rw [map_blkR_transpose, crk_map_tr, hQ])
    (by rw [map_blkQ_transpose, ncrk_map_tr, hnR]) (by rw [map_blkR_transpose, ncrk_map_tr, hnQ]) sb
  have htr := finrank_kerR_tr L
  rw [hker, finrank_bot, zero_add] at htr
  exact Submodule.eq_top_of_finrank_eq (by rw [htr, Module.finrank_fin_fun])

omit [DecidableEq m] in
/-- **First level, the minimal compressions of `R`:** a minimal compression `(U, Y)` of `R(L)` with `U` not
everything and `Y ≠ 0` cannot exist. The proof is that of `lemma41_part3_core` (with its notation), with
the final count replaced: `crk Q̄ + crk R̄ ≤ codim U`, `ncrk R̄ = codim U ≤ 5` and `Δ(t) ≥ 2` for `t ≥ 3` give
`crk Q̄ ≤ 1`, so `6 = ncrk Q ≤ ncrk Q̄ + ncrk Q₃₂ ≤ 1 + 4`. -/
theorem top8_core (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hr : r = 8)
    (hQ : crk (L.map blkQ) = 4) (hnQ : ncrk (L.map blkQ) = 6) (hnR : ncrk (L.map blkR) = 6)
    (hcol : colSpanQ L = ⊤) (sb : SpaceBound K 2 3)
    (U : Submodule K (Fin r → K)) (Y : Submodule K (m → K)) (hc : LIsComp (L.map Rlin) U Y)
    (hsize : finrank K Y + (r - finrank K U) = 6) (hU : finrank K U < r) (hY : 1 ≤ finrank K Y) :
    False := by
  classical
  have hone : SpaceBound K 1 1 := spaceBound_one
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
    have hlR : lncrk (L.map Rlin) = 6 := by rw [lncrk_Rlin]; exact hnR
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
  have hlQ : lncrk (L.map Qlin) = 6 := by rw [lncrk_Qlin]; exact hnQ
  have hcQ : lcrk (L.map Qlin) = 4 := by rw [lcrk_Qlin]; exact hQ
  have hq₁ : lncrk (L.map Qbar) + finrank K U₁ = finrank K (n → K) := by
    rw [hp₁] at hs₁; have := Submodule.finrank_le U₁; omega
  have hdimN : finrank K U₁ ≤ finrank K (n → K) := Submodule.finrank_le U₁
  -- `crk Q̄ + crk R̄ ≤ codim U` and `ncrk R̄ = codim U ≤ 5`, so `crk Q̄ ≤ 1`
  have hsumR : lcrk (L.map Qbar) + lcrk (L.map Rbar) ≤ finrank K C := by
    obtain ⟨B, hB, e1, e2⟩ := exists_generic_lin2 L Qbar Rbar
    have := rank_add_rank_le_of_comp_eq_zero (Qbar B) (Rbar B) (hRQbar B hB)
    omega
  have hRbar_le : lncrk (L.map Rbar) ≤ finrank K C := lncrk_le_finrank_dom _
  have hRb1 : 1 ≤ lcrk (L.map Rbar) := one_le_lcrk_of_lncrk (by omega)
  have hbR := hone.lin (L.map Rbar) hRb1
  have hk1 : lcrk (L.map Qbar) ≤ 1 := by
    rcases Nat.lt_or_ge (lcrk (L.map Rbar)) 3 with h | h
    · omega
    · have := sb.lin (L.map Rbar) h
      omega
  -- `6 = ncrk Q ≤ ncrk Q̄ + ncrk Q₃₂ ≤ 1 + 4`
  have hb1 := hone.lin (L.map Qbar) hk₁
  rcases Nat.lt_or_ge (lcrk (L.map Q32)) 3 with h2 | h2
  · rcases Nat.eq_zero_or_pos (lcrk (L.map Q32)) with h0 | h0
    · have := lncrk_eq_zero_of_lcrk_eq_zero h0
      omega
    · have := hone.lin (L.map Q32) h0
      omega
  · have := sb.lin (L.map Q32) h2
    omega

omit [DecidableEq m] in
/-- **First level:** the images of the `R(B)`, `B ∈ L`, lie in a subspace of dimension at most `6`. (A minimal
compression of `R(L)` is `(6, 0)`, by `top8_core` and `d_R = 8`.) -/
theorem top8_comp (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hr : r = 8)
    (hQ : crk (L.map blkQ) = 4) (hnQ : ncrk (L.map blkQ) = 6) (hnR : ncrk (L.map blkR) = 6)
    (hker : kerR L = ⊥) (hcol : colSpanQ L = ⊤) (sb : SpaceBound K 2 3) :
    ∃ Y : Submodule K (m → K), finrank K Y ≤ 6 ∧ ∀ B ∈ L, ∀ v, B.toBlocks₂₁ *ᵥ v ∈ Y := by
  obtain ⟨U, Y, hc, hsize⟩ := exists_min_comp (L.map Rlin)
  rw [lncrk_Rlin, Module.finrank_fin_fun, hnR] at hsize
  have hUr : finrank K U ≤ r := by
    have := Submodule.finrank_le U; rwa [Module.finrank_fin_fun] at this
  have hRU : ∀ B ∈ L, ∀ u ∈ U, Rlin B u ∈ Y := fun B hB u hu =>
    hc _ (Submodule.mem_map_of_mem hB) u hu
  rcases Nat.lt_or_ge (finrank K U) r with hU | hU
  swap
  · -- `U` is everything
    have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    refine ⟨Y, by omega, fun B hB v => ?_⟩
    have := hRU B hB v (by rw [hUtop]; trivial)
    rwa [Rlin_apply] at this
  exfalso
  rcases Nat.eq_zero_or_pos (finrank K Y) with hY | hY
  · -- `Y = 0`: `U` lies in the common kernel of the `R(B)`, which is `0`
    have hY0 : Y = ⊥ := Submodule.finrank_eq_zero.mp hY
    have hUle : U ≤ kerR L := by
      intro u hu
      simp only [kerR, Submodule.mem_iInf, LinearMap.mem_ker]
      intro B hB
      have := hRU B hB u hu
      rw [hY0, Submodule.mem_bot, Rlin_apply] at this
      exact this
    rw [hker, le_bot_iff] at hUle
    rw [hUle, finrank_bot] at hsize
    omega
  · exact top8_core L hA hcrk hr hQ hnQ hnR hcol sb U Y hc hsize hU hY

end Top8

section Main

variable [Infinite K]

/-- **Proposition 3.5, case `r = 8`**, over an infinite field, from the classification of matrix spaces of
commutative rank at most 2 (`Alt3Classification K`) and `M(4) ≤ 6`: every matrix space with `crk = 8` has
`ncrk ≤ 13`. -/
theorem ncrkBound_eight (hcl : Alt3Classification K) (h4 : NcrkBound K 4 6) : NcrkBound K 8 13 := by
  intro p q _ _ _ _ X hX
  have sb := spaceBound_two_three h4
  have h14 := sb p q X (by omega)
  by_contra hcon
  obtain ⟨a, b, L, hA, hcrk, hncrk, -⟩ := exists_normal_form X
  -- Lemma 4.1 (1) with `D = 2`, `r₀ = 3`: `crk Q = crk R = 4`, `ncrk Q = ncrk R = 6`
  obtain ⟨-, hQ, hR, hnQ, hnR⟩ := lemma41_part1_normal L hA hcrk (D := 2) (r₀ := 3)
    (by omega) (by omega) (by omega) (ncrk_le_add_ncrk_blkQ L hA hcrk)
    (ncrk_le_add_ncrk_blkR L hA hcrk) (spaceBound_one _ _ _) (spaceBound_one _ _ _) (sb _ _ _)
    (sb _ _ _)
  have hcol := top8_colSpanQ L hA hcrk hX (by omega) (by omega) (by omega) (by omega) sb
  -- the transpose: the images of the `Q(B)ᵀ` lie in a subspace `Y'` of dimension at most `6`
  have hAt : Matrix.fromBlocks 1 0 0 0 ∈ L.map (tr _ _) := ⟨_, hA, fromBlocks_one_tr⟩
  have hcrkt : crk (L.map (tr (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a))) = crk X := by
    rw [crk_map_tr, hcrk]
  have hQt : crk ((L.map (tr (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a))).map blkQ) = 4 := by
    rw [map_blkQ_transpose, crk_map_tr]; omega
  have hRt : crk ((L.map (tr (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a))).map blkR) = 4 := by
    rw [map_blkR_transpose, crk_map_tr]; omega
  have hnQt : ncrk ((L.map (tr (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a))).map blkQ) = 6 := by
    rw [map_blkQ_transpose, ncrk_map_tr]; omega
  have hnRt : ncrk ((L.map (tr (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a))).map blkR) = 6 := by
    rw [map_blkR_transpose, ncrk_map_tr]; omega
  have hkert := top8_kerR _ hAt hcrkt hX hQt hRt hnQt hnRt sb
  have hcolt := top8_colSpanQ _ hAt hcrkt hX hQt hRt hnQt hnRt sb
  obtain ⟨Y', hY', hmem⟩ := top8_comp _ hAt hcrkt hX hQt hnQt hnRt hkert hcolt sb
  -- so `Q(B)` vanishes on `N = Y'^⊥`
  have hQN : ∀ B ∈ L, ∀ x ∈ perp Y', B.toBlocks₁₂ *ᵥ x = 0 := by
    intro B hB x hx
    funext j
    have h1 := hmem _ ⟨B, hB, rfl⟩ (Pi.single j 1)
    rw [show (tr (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a) B).toBlocks₂₁ = (B.toBlocks₁₂)ᵀ from
      Matrix.ext fun _ _ => rfl] at h1
    have := (mem_perp.mp hx) _ h1
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, single_dotProduct,
      one_mul] at this
    exact this
  -- a complement `T` of `N`, and the restriction `Q₀(B) = Q(B)|_T`
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (perp Y')
  have hT' : IsCompl T (perp Y') := hT.symm
  have hdimT : finrank K T = finrank K Y' := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hT
    have h2 := finrank_perp Y'
    simp only [Module.finrank_fin_fun, Fintype.card_fin] at h1 h2
    omega
  obtain ⟨πT, hπT⟩ : ∃ f : (Fin a → K) →ₗ[K] T, f = Submodule.projectionOnto T (perp Y') hT' :=
    ⟨_, rfl⟩
  obtain ⟨πN, hπN⟩ : ∃ f : (Fin a → K) →ₗ[K] perp Y', f = Submodule.projectionOnto (perp Y') T hT'.symm :=
    ⟨_, rfl⟩
  have hdec : ∀ v, ((πT v : T) : Fin a → K) + ((πN v : perp Y') : Fin a → K) = v := fun v => by
    have := Submodule.projection_add_projection_eq_self hT' v
    rwa [Submodule.projection_apply, Submodule.projection_apply, ← hπT, ← hπN] at this
  obtain ⟨Q0, hQ0⟩ : ∃ φ : Matrix (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a) K →ₗ[K]
      (T →ₗ[K] (Fin (crk X) → K)), ∀ B t, φ B t = Qlin B t :=
    ⟨sandw LinearMap.id T.subtype Qlin, fun B t => rfl⟩
  have hQT : ∀ B ∈ L, ∀ x, Qlin B x = Q0 B (πT x) := fun B hB x => by
    rw [hQ0]
    conv_lhs => rw [← hdec x]
    rw [map_add, Qlin_apply B (πN x : Fin a → K), hQN B hB _ (πN x).2, add_zero]
  -- `crk Q₀ = crk Q = 4`
  have hc0 : lcrk (L.map Q0) = 4 := by
    rw [lcrk_map_eq_of_range L Q0 Qlin (fun B hB => ?_), lcrk_Qlin]
    · omega
    · ext y
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t, (hQ0 B t).symm⟩
      · rintro ⟨x, rfl⟩
        exact ⟨πT x, (hQT B hB x).symm⟩
  -- `ncrk Q ≤ ncrk Q₀ ≤ dim T ≤ 6`
  have hn0 : lncrk (L.map Qlin) ≤ lncrk (L.map Q0) := by
    obtain ⟨U₀, Y₀, hc₀, hs₀⟩ := exists_min_comp (L.map Q0)
    have hcomp : LIsComp (L.map Qlin) (U₀.map T.subtype ⊔ perp Y') Y₀ := by
      rintro _ ⟨B, hB, rfl⟩ w hw
      obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨t, ht, rfl⟩ := hu
      rw [map_add, Qlin_apply B z, hQN B hB z hz, add_zero, Submodule.subtype_apply, ← hQ0]
      exact hc₀ _ (Submodule.mem_map_of_mem hB) t ht
    have hle := lncrk_le hcomp
    have hsup : finrank K ↥(U₀.map T.subtype ⊔ perp Y') = finrank K U₀ + finrank K (perp Y') := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (U₀.map T.subtype) (perp Y')
      have hinf : U₀.map T.subtype ⊓ perp Y' = ⊥ := by
        refine eq_bot_iff.mpr fun x hx => ?_
        obtain ⟨⟨t, -, rfl⟩, hxN⟩ := Submodule.mem_inf.mp hx
        have : (t : Fin a → K) ∈ T ⊓ perp Y' := Submodule.mem_inf.mpr ⟨t.2, hxN⟩
        rw [hT'.inf_eq_bot, Submodule.mem_bot] at this
        rw [Submodule.mem_bot]; exact this
      rw [hinf, finrank_bot, Submodule.finrank_map_subtype_eq] at h
      omega
    have h1 := Submodule.finrank_add_eq_of_isCompl hT
    have hU₀ : finrank K U₀ ≤ finrank K T := Submodule.finrank_le U₀
    rw [hsup] at hle
    simp only [Module.finrank_fin_fun] at h1 hle
    omega
  have hn0' : lncrk (L.map Q0) ≤ finrank K T := lncrk_le_finrank_dom _
  rw [lncrk_Qlin] at hn0
  -- the images of `Q₀` span `V_Q`, of dimension `8`
  have hspan : colSpanQ L ≤ lcol (L.map Q0) := by
    refine iSup₂_le fun B hB => ?_
    rintro _ ⟨x, rfl⟩
    have hmem0 : Q0 B ∈ L.map Q0 := Submodule.mem_map_of_mem hB
    refine (le_iSup₂ (f := fun f (_ : f ∈ L.map Q0) => LinearMap.range f) _ hmem0) ⟨πT x, ?_⟩
    rw [← hQT B hB x, Qlin_apply]; rfl
  rw [hcol] at hspan
  have h8 := Submodule.finrank_mono hspan
  rw [finrank_top, Module.finrank_fin_fun] at h8
  -- Lemma 3.4
  have h7 := lemma34_lin hcl (L.map Q0) (by omega) hc0 (by omega)
  omega

/-- **Theorem 1.2 (1) for matrix spaces over an infinite field**, with the base cases `r = 5, 8, 12` derived
from the classification of spaces of commutative rank at most 2: the only other input is `M(4) ≤ 6`. -/
theorem ncrk_le_H12_cls (hcl : Alt3Classification K) (h4 : NcrkBound K 4 6) :
    ∀ r, NcrkBound K r (H12 r) :=
  ncrk_le_H12_of blockStep h4 (ncrkBound_five hcl) (ncrkBound_eight hcl h4) (ncrkBound_twelve hcl h4)

/-- **Theorem 1.2 (1), `Δ(r) ≥ 3` for `r ≥ 7`**, for matrix spaces over an infinite field, from the
classification and `M(4) ≤ 6` only. -/
theorem ncrk_le_two_mul_sub_three_cls (hcl : Alt3Classification K) (h4 : NcrkBound K 4 6) {m n : Type}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (L : Submodule K (Matrix m n K))
    (hL : 7 ≤ crk L) : ncrk L + 3 ≤ 2 * crk L :=
  ncrk_le_two_mul_sub_three_of blockStep h4 (ncrkBound_five hcl) (ncrkBound_eight hcl h4)
    (ncrkBound_twelve hcl h4) L hL

/-- **Theorem 1.2 (2) for matrix spaces over an infinite field**, from the classification and `M(4) ≤ 6`
only. -/
theorem ncrk_log_bound_cls (hcl : Alt3Classification K) (h4 : NcrkBound K 4 6) {p q : Type} [Fintype p]
    [Fintype q] [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K)) (hX : 1 ≤ crk X) :
    ncrk X + (Nat.log 2 (crk X) / 3 + 1 + if 7 ≤ crk X then 1 else 0) ≤ 2 * crk X :=
  ncrk_log_bound_all h4 (ncrkBound_five hcl) (ncrkBound_eight hcl h4) (ncrkBound_twelve hcl h4) X hX

end Main

end PaperIII

end
