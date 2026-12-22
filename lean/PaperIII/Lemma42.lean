module

public import PaperIII.CompBlocks
public import PaperIII.LogGap

/-!
# Lemma 4.2 (the bootstrap) for matrix spaces

Over an infinite field `K`, for all matrix spaces over `K`: if `D ≥ 1`, `r₀ ≥ 1`, every space with
`crk ≥ r₀` has `ncrk ≤ 2 crk − D`, `3η < D`, and every space with `crk ≥ ⌈(D − 3η + 1)/2⌉` has
`ncrk ≤ 2 crk − 4η − 1`, then every space with `crk ≥ 8 r₀ + 4D + 9η` has `ncrk ≤ 2 crk − D − η − 1`
(`spaceBound_bootstrap`).

The proof is the paper's (`lemma42_core`), written with subspaces:
* **Step 1.** In a normal form `L` of a space with `ncrk = 2r − D − η`, the numbers of the blocks `Q(L)`,
  `R(L)` (`step1_numbers`).
* **Step 2.** A normal form `L₂` of `Q(L)`, obtained by changes of basis `eV`, `eW`; `R(B)` is carried along
  as `R̃(B) = R(B) ∘ eW⁻¹`, so that `R̃(B) ∘ Q(B)` is still `0`. Step 1 applies to `L₂`.
* **Step 3.** For a minimal compression `(U', Y')` of `R'(L₂)`, the block `R_top` (`R̃` on the preimage of
  `Y'`) gives `q' ≥ D − η − η'`.
* **Step 4.** The blocks of `(U', Y')` (`compBlocks`) give `q' ≤ 2r₀ + D + η' − 1`; then `R'₁₂` and `R'₂₁`
  contradict `δ_{R'} ≤ D + 2η'`.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

section Gen

variable {K : Type*} [Field K]

theorem SpaceBound.mono {D r₀ D' r₀' : ℕ} (h : SpaceBound K D r₀) (hD : D' ≤ D) (hr : r₀ ≤ r₀') :
    SpaceBound K D' r₀' := fun p q _ _ _ _ X hX => by
  have := h p q X (le_trans hr hX); omega

theorem lncrk_le_two_mul_lcrk (hone : SpaceBound K 1 1) {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (X : Submodule K (V →ₗ[K] W)) : lncrk X ≤ 2 * lcrk X := by
  rcases Nat.eq_zero_or_pos (lcrk X) with h | h
  · rw [lncrk_eq_zero_of_lcrk_eq_zero h]; exact Nat.zero_le _
  · have := hone.lin X h; omega

/-- If `T` maps into `S` and `g ∘ T = 0` on `S`, then `rank T + rank g ≤ dim S`. -/
theorem rank_add_rank_le_of_range_le {A W C : Type*} [AddCommGroup A] [Module K A] [AddCommGroup W]
    [Module K W] [AddCommGroup C] [Module K C] (T : A →ₗ[K] W) (S : Submodule K W)
    [FiniteDimensional K S] (hT : ∀ a, T a ∈ S) (g : S →ₗ[K] C) (hg : ∀ a, g ⟨T a, hT a⟩ = 0) :
    finrank K (LinearMap.range T) + finrank K (LinearMap.range g) ≤ finrank K S := by
  have e : LinearMap.range T = (LinearMap.range (LinearMap.codRestrict S T hT)).map S.subtype := by
    rw [← LinearMap.range_comp]; rfl
  rw [e, Submodule.finrank_map_subtype_eq]
  exact rank_add_rank_le_of_comp_eq_zero _ g hg

/-- **Step 1 of Lemma 4.2**: the numbers of the blocks of a space with `ncrk = 2r − D − η`. -/
theorem step1_numbers {r D η r₀ n rQ rR nQ nR : ℕ} (hn : n + D + η = 2 * r)
    (hr : 2 * r₀ + D + η + 1 ≤ r) (hsum : rQ + rR ≤ r) (hnQ : n ≤ r + nQ) (hnR : n ≤ r + nR)
    (hoQ : 1 ≤ rQ → nQ + 1 ≤ 2 * rQ) (hzQ : rQ = 0 → nQ = 0)
    (hoR : 1 ≤ rR → nR + 1 ≤ 2 * rR) (hzR : rR = 0 → nR = 0)
    (hgQ : r₀ ≤ rQ → nQ + D ≤ 2 * rQ) (hgR : r₀ ≤ rR → nR + D ≤ 2 * rR) :
    nQ + D ≤ 2 * rQ ∧ nR + D ≤ 2 * rR ∧ r ≤ nQ + D + η ∧ r ≤ nR + D + η ∧
      r ≤ 2 * rQ + η ∧ 2 * rQ ≤ r + η ∧ r ≤ 2 * rR + η ∧ 2 * rR ≤ r + η ∧
      2 * rQ ≤ nQ + D + 2 * η ∧ 2 * rR ≤ nR + D + 2 * η := by
  have hQ1 : 1 ≤ rQ := by
    by_contra h; have := hzQ (by omega); omega
  have hR1 : 1 ≤ rR := by
    by_contra h; have := hzR (by omega); omega
  have h1 := hoQ hQ1
  have h2 := hoR hR1
  have h3 := hgQ (by omega)
  have h4 := hgR (by omega)
  refine ⟨h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The arithmetic of Step 4 of Lemma 4.2. -/
theorem step4_arith {rQ U C Yd a₂ U1 nQ' q₁ nR' lR' lRb nRb k₁ l12 n12 D r₀ η η' : ℕ}
    (hC : U + C = rQ) (hs : Yd + (rQ - U) = nR') (hU : U ≤ rQ)
    (hRbge : C ≤ nRb) (hq₁ : q₁ + U1 = a₂) (_hU1 : U1 ≤ a₂) (hsum : lRb + k₁ ≤ C)
    (hQcov : nQ' ≤ U + (a₂ - U1)) (hQ' : rQ ≤ nQ' + D + η') (hR' : rQ ≤ nR' + D + η')
    (hRR' : 2 * lR' ≤ nR' + D + 2 * η') (hbig : 4 * r₀ + 2 * D + 2 * η' ≤ rQ)
    (hη'2 : η' ≤ 2 * η) (h3 : 3 * η < D) (hr₀ : 1 ≤ r₀) (hq' : D ≤ (rQ - U) + η + η')
    (hle2Rb : nRb ≤ 2 * lRb) (hoRb : 1 ≤ lRb → nRb + 1 ≤ 2 * lRb)
    (hgRb : r₀ ≤ lRb → nRb + D ≤ 2 * lRb)
    (hηRb : (D - 3 * η + 2) / 2 ≤ lRb → nRb + (4 * η + 1) ≤ 2 * lRb)
    (hzQ : k₁ = 0 → q₁ = 0) (hoQ : 1 ≤ k₁ → q₁ + 1 ≤ 2 * k₁) (hgQ : r₀ ≤ k₁ → q₁ + D ≤ 2 * k₁)
    (e1 : nR' + U ≤ rQ + n12) (hle12 : n12 ≤ 2 * l12) (ho12 : 1 ≤ l12 → n12 + 1 ≤ 2 * l12)
    (hg12 : r₀ ≤ l12 → n12 + D ≤ 2 * l12) (htri : l12 + lRb ≤ lR') : False := by
  -- `q' ≤ 2 r₀ + D + η' − 1`
  have hupper : C + 1 ≤ 2 * r₀ + D + η' := by
    rcases Nat.lt_or_ge C (2 * r₀) with hq | hq
    · omega
    have h1 : r₀ ≤ lRb := by omega
    have h2 := hgRb h1
    rcases Nat.eq_zero_or_pos k₁ with h0 | h0
    · have := hzQ h0; omega
    have h4 := hoQ h0
    rcases Nat.lt_or_ge k₁ r₀ with h5 | h5
    · omega
    · have := hgQ h5; omega
  have hp : 2 * r₀ + 1 ≤ Yd := by omega
  have hn12 : Yd ≤ n12 := by omega
  have hl12 : 1 ≤ l12 := by omega
  have h6 := ho12 hl12
  have h7 := hg12 (by omega)
  have hlRb : 1 ≤ lRb := by omega
  have h8 := hoRb hlRb
  have h9 := hηRb (by omega)
  omega

end Gen

variable {K : Type*} [Field K] {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem lcrk_Rlin [Fintype n] [DecidableEq n] (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) :
    lcrk (L.map Rlin) = crk (L.map blkR) := by rw [crk_eq_lcrk, toLinSp_map_blkR]

/-- `B ↦ eW ∘ Q(B) ∘ eV` as a matrix. -/
noncomputable def psiOf {rQ a₂ b₂ : ℕ} (eV : (Fin rQ ⊕ Fin a₂ → K) ≃ₗ[K] (n → K))
    (eW : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b₂ → K)) :
    Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] Matrix (Fin rQ ⊕ Fin b₂) (Fin rQ ⊕ Fin a₂) K :=
  (Matrix.toLin' : Matrix (Fin rQ ⊕ Fin b₂) (Fin rQ ⊕ Fin a₂) K ≃ₗ[K] _).symm.toLinearMap ∘ₗ
    ((conj eV.symm eW).toLinearMap ∘ₗ Qlin)

omit [Fintype m] [DecidableEq m] in
theorem toLin'_psiOf {rQ a₂ b₂ : ℕ} (eV : (Fin rQ ⊕ Fin a₂ → K) ≃ₗ[K] (n → K))
    (eW : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b₂ → K)) (B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) :
    Matrix.toLin' (psiOf eV eW B) = conj eV.symm eW (Qlin B) := by
  simp only [psiOf, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

omit [Fintype m] [DecidableEq m] in
theorem toLinSp_map_psiOf {rQ a₂ b₂ : ℕ} (eV : (Fin rQ ⊕ Fin a₂ → K) ≃ₗ[K] (n → K))
    (eW : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b₂ → K)) (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) :
    toLinSp (L.map (psiOf eV eW)) = (L.map Qlin).map (conj eV.symm eW).toLinearMap := by
  rw [psiOf, Submodule.map_comp, Submodule.map_comp]
  exact toLinSp_map_toLin'_symm _

/-- `B ↦ R(B) ∘ eW⁻¹`. -/
noncomputable def RtOf {rQ b₂ : ℕ} (eW : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b₂ → K)) :
    Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] ((Fin rQ ⊕ Fin b₂ → K) →ₗ[K] (m → K)) :=
  (conj eW (LinearEquiv.refl K (m → K))).toLinearMap ∘ₗ Rlin

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem RtOf_apply {rQ b₂ : ℕ} (eW : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b₂ → K))
    (B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) (x : Fin rQ ⊕ Fin b₂ → K) :
    RtOf eW B x = Rlin B (eW.symm x) := rfl

theorem card_add_of_equiv {r rQ b₂ : ℕ} (eW : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b₂ → K)) :
    rQ + b₂ = r := by
  have := LinearEquiv.finrank_eq eW
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
  omega

variable [Infinite K]

/-- **Step 1 of Lemma 4.2** for a space in normal form, in terms of its blocks. -/
theorem block_numbers (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {D η r₀ : ℕ}
    (hn : ncrk L + D + η = 2 * r) (hr : 2 * r₀ + D + η + 1 ≤ r) (hgen : SpaceBound K D r₀) :
    ncrk (L.map blkQ) + D ≤ 2 * crk (L.map blkQ) ∧ ncrk (L.map blkR) + D ≤ 2 * crk (L.map blkR) ∧
      r ≤ ncrk (L.map blkQ) + D + η ∧ r ≤ ncrk (L.map blkR) + D + η ∧
      r ≤ 2 * crk (L.map blkQ) + η ∧ 2 * crk (L.map blkQ) ≤ r + η ∧
      r ≤ 2 * crk (L.map blkR) + η ∧ 2 * crk (L.map blkR) ≤ r + η ∧
      2 * crk (L.map blkQ) ≤ ncrk (L.map blkQ) + D + 2 * η ∧
      2 * crk (L.map blkR) ≤ ncrk (L.map blkR) + D + 2 * η :=
  step1_numbers hn hr (crk_blkQ_add_crk_blkR_le L hA hcrk) (ncrk_le_add_ncrk_blkQ L hA hcrk)
    (ncrk_le_add_ncrk_blkR L hA hcrk) (spaceBound_one _ _ _) (ncrk_eq_zero_of_crk_eq_zero _)
    (spaceBound_one _ _ _) (ncrk_eq_zero_of_crk_eq_zero _) (hgen _ _ _) (hgen _ _ _)

omit [Fintype m] [DecidableEq m] in
/-- **Step 2 of Lemma 4.2, the set-up:** a normal form `L₂ = ψ(L)` of `Q(L)`, with `R` carried along as
`R̃(B) = R(B) ∘ eW⁻¹`. -/
theorem level2_setup (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {rQ : ℕ} (hrQ : crk (L.map blkQ) = rQ) :
    ∃ (a₂ b₂ : ℕ) (ψ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K]
        Matrix (Fin rQ ⊕ Fin b₂) (Fin rQ ⊕ Fin a₂) K)
      (Rt : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] ((Fin rQ ⊕ Fin b₂ → K) →ₗ[K] (m → K))),
      Matrix.fromBlocks 1 0 0 0 ∈ L.map ψ ∧ crk (L.map ψ) = rQ ∧
      ncrk (L.map ψ) = ncrk (L.map blkQ) ∧ rQ + b₂ = r ∧ lncrk (L.map Rt) = ncrk (L.map blkR) ∧
      (∀ B ∈ L, ∀ x, Rt B (Matrix.toLin' (ψ B) x) = 0) := by
  obtain ⟨a₂, b₂, eV, eW, hmem⟩ :=
    exists_normal_form_lin (toLinSp (L.map blkQ)) rQ ((crk_eq_lcrk _).symm.trans hrQ)
  refine ⟨a₂, b₂, psiOf eV eW, RtOf eW, ?_, ?_, ?_, card_add_of_equiv eW, ?_, fun B hB x => ?_⟩
  · obtain ⟨X, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, hX⟩ := hmem
    refine ⟨B, hB, Matrix.toLin'.injective ?_⟩
    rw [toLin'_psiOf]; exact hX
  · rw [crk_eq_lcrk, toLinSp_map_psiOf, ← toLinSp_map_blkQ, lcrk_map_arrowCongr, ← crk_eq_lcrk, hrQ]
  · rw [ncrk_eq_lncrk, toLinSp_map_psiOf, ← toLinSp_map_blkQ, lncrk_map_arrowCongr, ← ncrk_eq_lncrk]
  · rw [RtOf, Submodule.map_comp, lncrk_map_arrowCongr, lncrk_Rlin]
  · have h := (higher_id L hA hcrk hB).2 0
    rw [pow_zero, Matrix.mul_one] at h
    rw [RtOf_apply, toLin'_psiOf, conj_apply, LinearEquiv.symm_apply_apply, Rlin_apply, Qlin_apply,
      Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]

/-- **Step 3 of Lemma 4.2:** `q' ≥ D − η − η'`. -/
theorem lemma42_step3 {a b : Type*} {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (L : Submodule K (Matrix a b K)) {rQ a₂ b₂ : ℕ}
    (ψ : Matrix a b K →ₗ[K] Matrix (Fin rQ ⊕ Fin b₂) (Fin rQ ⊕ Fin a₂) K)
    (hA₂ : Matrix.fromBlocks 1 0 0 0 ∈ L.map ψ) (hS : ∀ B ∈ L, (ψ B).toBlocks₂₂ = 0)
    (Rt : Matrix a b K →ₗ[K] ((Fin rQ ⊕ Fin b₂ → K) →ₗ[K] M))
    (hRtQ : ∀ B ∈ L, ∀ x, Rt B (Matrix.toLin' (ψ B) x) = 0)
    (U' : Submodule K (Fin rQ → K)) (Y' : Submodule K (Fin b₂ → K))
    (hc' : LIsComp (L.map (Rlin ∘ₗ ψ)) U' Y') {D r₀ η η' r : ℕ} (hone : SpaceBound K 1 1)
    (hgen : SpaceBound K D r₀) (hb₂ : rQ + b₂ = r) (hnRt : r ≤ lncrk (L.map Rt) + D + η)
    (hrQ : r ≤ 2 * rQ + η) (hnR' : finrank K Y' + (rQ - finrank K U') + D ≤ rQ + η')
    (hr : 8 * r₀ + 4 * D + 9 * η ≤ r) : D ≤ (rQ - finrank K U') + η + η' := by
  classical
  have hU'r : finrank K U' ≤ rQ := by
    have := Submodule.finrank_le U'; rwa [Module.finrank_fin_fun] at this
  have hRU' : ∀ B ∈ L, ∀ u ∈ U', Rlin (ψ B) u ∈ Y' := fun B hB u hu =>
    hc' _ (Submodule.mem_map_of_mem hB) u hu
  set Wtop : Submodule K (Fin rQ ⊕ Fin b₂ → K) :=
    Y'.comap (LinearMap.funLeft K K (Sum.inr : Fin b₂ → Fin rQ ⊕ Fin b₂)) with hWtop
  set Uext : Submodule K (Fin rQ ⊕ Fin a₂ → K) :=
    U'.comap (LinearMap.funLeft K K (Sum.inl : Fin rQ → Fin rQ ⊕ Fin a₂)) with hUext
  have hdimW : finrank K Wtop = finrank K Y' + rQ := finrank_comap_inr Y'
  have hF1 : ∀ B ∈ L, ∀ x ∈ Uext, Matrix.toLin' (ψ B) x ∈ Wtop := fun B hB x hx => by
    rw [hWtop, Submodule.mem_comap, Matrix.toLin'_apply, mulVec_blocks _ (hS B hB)]
    rw [hUext, Submodule.mem_comap] at hx
    have := hRU' B hB _ hx
    rw [Rlin_apply] at this
    exact this
  obtain ⟨Rtop, hRtop⟩ : ∃ φ : Matrix a b K →ₗ[K] (Wtop →ₗ[K] M), ∀ B w, φ B w = Rt B w :=
    ⟨sandw LinearMap.id Wtop.subtype Rt, fun B w => rfl⟩
  obtain ⟨Qrest, hQrest⟩ : ∃ φ : Matrix a b K →ₗ[K] (Uext →ₗ[K] (Fin rQ ⊕ Fin b₂ → K)),
      ∀ B x, φ B x = Matrix.toLin' (ψ B) x :=
    ⟨sandw LinearMap.id Uext.subtype
      ((Matrix.toLin' : Matrix (Fin rQ ⊕ Fin b₂) (Fin rQ ⊕ Fin a₂) K ≃ₗ[K] _).toLinearMap ∘ₗ ψ),
      fun B x => rfl⟩
  have hrk : ∀ B ∈ L, finrank K (LinearMap.range (Qrest B)) +
      finrank K (LinearMap.range (Rtop B)) ≤ finrank K Wtop := fun B hB =>
    rank_add_rank_le_of_range_le (Qrest B) Wtop (fun x => by rw [hQrest]; exact hF1 B hB x x.2)
      (Rtop B) (fun x => by rw [hRtop]; simp only [hQrest]; exact hRtQ B hB x)
  have hQrest_ge : finrank K U' ≤ lcrk (L.map Qrest) := by
    obtain ⟨B₀, hB₀, hB₀F⟩ := hA₂
    refine le_trans ?_ (rank_le_lcrk_map Qrest hB₀)
    rw [← finrank_map_of_injective (inlExt K rQ (Fin b₂)) inlExt_injective U']
    apply Submodule.finrank_mono
    rintro _ ⟨u, hu, rfl⟩
    have hx : inlExt K rQ (Fin a₂) u ∈ Uext := by
      rw [hUext, Submodule.mem_comap]
      exact hu
    refine ⟨⟨_, hx⟩, ?_⟩
    rw [hQrest, hB₀F, Matrix.toLin'_apply, Matrix.fromBlocks_mulVec]
    ext (i | i) <;> simp [inlExt]
  have hlift := lncrk_map_le_of_factor L Rt Rtop Wtop.subtype Wtop.injective_subtype LinearMap.id
    Function.injective_id (fun B _ w => (hRtop B w).symm)
  have hdimT : finrank K (Fin rQ ⊕ Fin b₂ → K) = r := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]; omega
  rw [hdimT] at hlift
  have htop : lcrk (L.map Qrest) + lcrk (L.map Rtop) ≤ finrank K Wtop := by
    obtain ⟨B, hB, e1, e2⟩ := exists_generic_lin2 L Qrest Rtop
    have := hrk B hB
    omega
  have hle2 := lncrk_le_two_mul_lcrk hone (L.map Rtop)
  rcases Nat.lt_or_ge (lcrk (L.map Rtop)) r₀ with h | h
  · omega
  · have := hgen.lin (L.map Rtop) h
    omega

/-- **Step 4 of Lemma 4.2, the block `R'₁₂`:** for a compression `(U', Y')` of `Rf(L)` and `R̄` induced on a
complement `C'`, the restriction `R'₁₂ : U' → Y'` lifts compressions and satisfies
`crk R'₁₂ + crk R̄ ≤ crk Rf`. -/
theorem step4_R12 {a b : Type*} {V M' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup M'] [Module K M'] [FiniteDimensional K M'] (L : Submodule K (Matrix a b K))
    (Rf : Matrix a b K →ₗ[K] (V →ₗ[K] M')) (U' : Submodule K V) (Y' : Submodule K M')
    (hc' : LIsComp (L.map Rf) U' Y') (C' : Submodule K V)
    (Rbar : Matrix a b K →ₗ[K] (C' →ₗ[K] (M' ⧸ Y')))
    (hRbar : ∀ B (c : C'), Rbar B c = Y'.mkQ (Rf B c)) {D r₀ : ℕ} (hone : SpaceBound K 1 1)
    (hgen : SpaceBound K D r₀) :
    ∃ l12 n12 : ℕ, lncrk (L.map Rf) + finrank K U' ≤ finrank K V + n12 ∧ n12 ≤ 2 * l12 ∧
      (1 ≤ l12 → n12 + 1 ≤ 2 * l12) ∧ (r₀ ≤ l12 → n12 + D ≤ 2 * l12) ∧
      l12 + lcrk (L.map Rbar) ≤ lcrk (L.map Rf) := by
  have hRU' : ∀ B ∈ L, ∀ u ∈ U', Rf B u ∈ Y' := fun B hB u hu =>
    hc' _ (Submodule.mem_map_of_mem hB) u hu
  obtain ⟨Z', hYZ⟩ := Submodule.exists_isCompl Y'
  obtain ⟨R12, hR12⟩ : ∃ φ : Matrix a b K →ₗ[K] (U' →ₗ[K] Y'),
      ∀ B u, φ B u = Submodule.projectionOnto Y' Z' hYZ (Rf B u) :=
    ⟨sandw (Submodule.projectionOnto Y' Z' hYZ) U'.subtype Rf, fun B u => rfl⟩
  have hfix12 : ∀ B ∈ L, ∀ u : U', (R12 B u : M') = Rf B u := fun B hB u => by
    rw [hR12, Submodule.projectionOnto_apply_of_mem_left hYZ (hRU' B hB u u.2)]
  have h12 := lncrk_map_le_of_factor L Rf R12 U'.subtype U'.injective_subtype Y'.subtype
    Y'.injective_subtype (fun B hB u => (hfix12 B hB u).symm)
  have htri : lcrk (L.map R12) + lcrk (L.map Rbar) ≤ lcrk (L.map Rf) := by
    obtain ⟨B, hB, e1, e2⟩ := exists_generic_lin2 L R12 Rbar
    have hRbarB : Rbar B = Y'.mkQ ∘ₗ Rf B ∘ₗ C'.subtype :=
      LinearMap.ext fun c => by rw [hRbar]; rfl
    have hR12B : R12 B = Submodule.projectionOnto Y' Z' hYZ ∘ₗ (Rf B ∘ₗ U'.subtype) :=
      LinearMap.ext fun u => by rw [hR12]; rfl
    have h1 := rank_quot_add_rank_le (Rf B) U' Y' C' (hRU' B hB)
    rw [← hRbarB] at h1
    have h2 : finrank K (LinearMap.range (R12 B)) ≤
        finrank K (LinearMap.range (Rf B ∘ₗ U'.subtype)) := by
      rw [hR12B, LinearMap.range_comp]; exact Submodule.finrank_map_le _ _
    have h3 : finrank K (LinearMap.range (Rf B)) ≤ lcrk (L.map Rf) := rank_le_lcrk_map Rf hB
    omega
  exact ⟨_, _, h12, lncrk_le_two_mul_lcrk hone _, fun h => hone.lin _ h, fun h => hgen.lin _ h, htri⟩

/-- **Step 4 of Lemma 4.2:** the bound `q' ≤ 2 r₀ + D + η' − 1` and the final contradiction. -/
theorem lemma42_step4 {a b : Type*} (L : Submodule K (Matrix a b K)) {rQ a₂ b₂ : ℕ}
    (ψ : Matrix a b K →ₗ[K] Matrix (Fin rQ ⊕ Fin b₂) (Fin rQ ⊕ Fin a₂) K)
    (hRQ₂ : ∀ B ∈ L, ∀ x, Rlin (ψ B) (Qlin (ψ B) x) = 0)
    (U' : Submodule K (Fin rQ → K)) (Y' : Submodule K (Fin b₂ → K))
    (hc' : LIsComp (L.map (Rlin ∘ₗ ψ)) U' Y')
    (hs' : finrank K Y' + (rQ - finrank K U') = lncrk (L.map (Rlin ∘ₗ ψ)))
    {D r₀ η η' : ℕ} (hone : SpaceBound K 1 1) (hgen : SpaceBound K D r₀)
    (hη : SpaceBound K (4 * η + 1) ((D - 3 * η + 2) / 2)) (hr₀ : 1 ≤ r₀) (h3 : 3 * η < D)
    (hη'2 : η' ≤ 2 * η) (hq' : D ≤ (rQ - finrank K U') + η + η')
    (hQ' : rQ ≤ lncrk (L.map (Qlin ∘ₗ ψ)) + D + η')
    (hR' : rQ ≤ lncrk (L.map (Rlin ∘ₗ ψ)) + D + η')
    (hRR' : 2 * lcrk (L.map (Rlin ∘ₗ ψ)) ≤ lncrk (L.map (Rlin ∘ₗ ψ)) + D + 2 * η')
    (hbig : 4 * r₀ + 2 * D + 2 * η' ≤ rQ) : False := by
  have hU'r : finrank K U' ≤ rQ := by
    have := Submodule.finrank_le U'; rwa [Module.finrank_fin_fun] at this
  obtain ⟨C', -, Rbar, Qbar, U₁, hC', hRbar_ge, hQU₁, hq₁, hsumRQ, hRbar, -⟩ :=
    compBlocks L (Rlin ∘ₗ ψ) (Qlin ∘ₗ ψ) hRQ₂ hone U' Y' hc'
      (by rw [Module.finrank_fin_fun]; exact hs')
  rw [Module.finrank_fin_fun] at hC'
  obtain ⟨l12, n12, e1, e2, e3, e4, e5⟩ :=
    step4_R12 L (Rlin ∘ₗ ψ) U' Y' hc' C' Rbar hRbar hone hgen
  rw [Module.finrank_fin_fun] at e1
  have hQcov : lncrk (L.map (Qlin ∘ₗ ψ)) ≤
      finrank K U' + (finrank K (Fin a₂ → K) - finrank K U₁) :=
    lncrk_le (fun _ ⟨B, hB, hf⟩ x hx => hf ▸ hQU₁ B hB x hx)
  exact step4_arith hC' hs' hU'r hRbar_ge hq₁ (Submodule.finrank_le U₁) hsumRQ hQcov hQ' hR' hRR'
    hbig hη'2 h3 hr₀ hq' (lncrk_le_two_mul_lcrk hone _) (fun h => hone.lin _ h)
    (fun h => hgen.lin _ h) (fun h => hη.lin _ h) (fun h => lncrk_eq_zero_of_lcrk_eq_zero h)
    (fun h => hone.lin _ h) (fun h => hgen.lin _ h) e1 e2 e3 e4 e5

/-- **Lemma 4.2, the core:** a space in normal form with `ncrk L = 2r − D − η` and
`r ≥ 8 r₀ + 4D + 9η` cannot exist under the hypotheses of Lemma 4.2. -/
theorem lemma42_core (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {D r₀ η : ℕ} (hD : 1 ≤ D)
    (hr₀ : 1 ≤ r₀) (h3 : 3 * η < D) (hn : ncrk L + D + η = 2 * r)
    (hr : 8 * r₀ + 4 * D + 9 * η ≤ r) (hgen : SpaceBound K D r₀)
    (hη : SpaceBound K (4 * η + 1) ((D - 3 * η + 2) / 2)) : False := by
  have hone : SpaceBound K 1 1 := spaceBound_one
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := block_numbers L hA hcrk hn (by omega) hgen
  obtain ⟨a₂, b₂, ψ, Rt, hA₂, hcrk₂, hncrk₂, hb₂, hnRt, hRtQ⟩ := level2_setup L hA hcrk rfl
  obtain ⟨η', hη'⟩ : ∃ k, ncrk (L.map ψ) + D + k = 2 * crk (L.map blkQ) :=
    ⟨2 * crk (L.map blkQ) - ncrk (L.map blkQ) - D, by omega⟩
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ :=
    block_numbers (L.map ψ) hA₂ hcrk₂ hη' (by omega) hgen
  have hblk₂ : ∀ B ∈ L, (ψ B).toBlocks₂₂ = 0 ∧ ∀ x, Rlin (ψ B) (Qlin (ψ B) x) = 0 := fun B hB => by
    have h := higher_id (L.map ψ) hA₂ hcrk₂ (Submodule.mem_map_of_mem hB)
    refine ⟨h.1, fun x => ?_⟩
    have h0 := h.2 0
    rw [pow_zero, Matrix.mul_one] at h0
    rw [Rlin_apply, Qlin_apply, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
  have hR2 : lncrk (L.map (Rlin ∘ₗ ψ)) = ncrk ((L.map ψ).map blkR) := by
    rw [Submodule.map_comp, lncrk_Rlin]
  have hR2c : lcrk (L.map (Rlin ∘ₗ ψ)) = crk ((L.map ψ).map blkR) := by
    rw [Submodule.map_comp, lcrk_Rlin]
  have hQ2 : lncrk (L.map (Qlin ∘ₗ ψ)) = ncrk ((L.map ψ).map blkQ) := by
    rw [Submodule.map_comp, lncrk_Qlin]
  obtain ⟨U', Y', hc', hs'⟩ := exists_min_comp (L.map (Rlin ∘ₗ ψ))
  rw [Module.finrank_fin_fun] at hs'
  have hq' := lemma42_step3 (η := η) (η' := η') L ψ hA₂ (fun B hB => (hblk₂ B hB).1) Rt hRtQ U' Y' hc'
    hone hgen hb₂
    (by omega) (by omega) (by omega) hr
  exact lemma42_step4 L ψ (fun B hB => (hblk₂ B hB).2) U' Y' hc' hs' hone hgen hη hr₀ h3
    (by omega) hq' (by rw [hQ2]; omega) (by rw [hR2]; omega) (by rw [hR2c, hR2]; omega) (by omega)

/-- **Lemma 4.2 for matrix spaces over an infinite field.** -/
theorem spaceBound_bootstrap {D r₀ η : ℕ} (hD : 1 ≤ D) (hr₀ : 1 ≤ r₀) (h3 : 3 * η < D)
    (hgen : SpaceBound K D r₀) (hη : SpaceBound K (4 * η + 1) ((D - 3 * η + 2) / 2)) :
    SpaceBound K (D + η + 1) (8 * r₀ + 4 * D + 9 * η) := by
  intro p q _ _ _ _ X hX
  have h1 := hgen p q X (by omega)
  by_contra hcon
  obtain ⟨η₀, hη₀⟩ : ∃ k, ncrk X + D + k = 2 * crk X := ⟨2 * crk X - ncrk X - D, by omega⟩
  obtain ⟨a, b, L, hA, hcrk, hncrk, -⟩ := exists_normal_form X
  exact lemma42_core L hA hcrk (η := η₀) hD hr₀ (by omega) (by rw [hncrk]; exact hη₀) (by omega) hgen
    (hη.mono (by omega) (by omega))

end PaperIII

end
