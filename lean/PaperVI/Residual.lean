/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.Span

/-!
# The residual compression inequality and lifting tools (for Theorem 1.1(2))

* `residual` (Paper IV Lemma 2.1, Paper V Lemma 2.1, in the sharp pointwise form of their proofs). In a
  normalised space `X = [[P, Q], [R, 0]]` (identity block of size `r`, `R Q = 0`, `R P Q = 0`), let `(U, Y)` be
  a compression of `Q`. The residual family `𝓜(X) = [[P₂₁, Q₂₁], [R₁, 0]]` (`P₂₁ = P|_Y mod Y`,
  `Q₂₁ = Q` on a complement of `U`, mod `Y`, `R₁ = R|_Y`) satisfies
  - every compression of `𝓜` of size `s` lifts to a compression of the whole space of size `≤ r + s`;
  - for every `X`: `rank 𝓜(X) + rank R(X) + dim Q(X)U ≤ r + dim R(X)Y`.
  (This gives `crk 𝓜 ≤ r − r_R + rank R₁ − rank Q₁₂ ≤ r − r_R − 2 r_Q + p_Q + 2 q_Q` at a generic point.)
* Lifting lemmas: column restriction (`ncrk_le_colRestrict`), row quotient (`rowQuot_comp`, `rowQuot_dQ`),
  row multiplication (`ncrk_mulLeft_le`), and the common kernel of dimension `n − d^row`
  (`exists_common_kernel`).
* `M(4) = 6` read as `ncrk ≥ 7 ⇒ crk ≥ 5` (`five_le_crk_of_ncrk`).
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

variable {K : Type*} [Field K]

/-- Four linear families as the blocks `[[f₁₁, f₁₂], [f₂₁, 0]]`. -/
def fromBlocksLin {P : Type*} [AddCommGroup P] [Module K P] {r₁ r₂ c₁ c₂ : Type*}
    (f₁₁ : P →ₗ[K] Matrix r₁ c₁ K) (f₁₂ : P →ₗ[K] Matrix r₁ c₂ K) (f₂₁ : P →ₗ[K] Matrix r₂ c₁ K) :
    P →ₗ[K] Matrix (r₁ ⊕ r₂) (c₁ ⊕ c₂) K where
  toFun X := Matrix.fromBlocks (f₁₁ X) (f₁₂ X) (f₂₁ X) 0
  map_add' X Y := by ext (i | i) (j | j) <;> simp
  map_smul' a X := by ext (i | i) (j | j) <;> simp

/-- `rank f ≤ dim f(W) + codim W`. -/
lemma finrank_range_le_map_add {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] (f : V →ₗ[K] V') (W : Submodule K V) :
    finrank K (LinearMap.range f) ≤ finrank K (W.map f) + (finrank K V - finrank K W) := by
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  have h1 : LinearMap.range f = W.map f ⊔ W'.map f := by
    rw [← Submodule.map_sup, hW'.sup_eq_top, Submodule.map_top]
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (W.map f) (W'.map f)
  have h3 := Submodule.finrank_map_le f W'
  have h4 := Submodule.finrank_add_eq_of_isCompl hW'
  rw [h1]
  omega

/-- If `f` kills `W ⊆ Y`, then `dim f(Y) + dim W ≤ dim Y`. -/
lemma finrank_map_add_le_of_kill {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup V'] [Module K V'] (f : V →ₗ[K] V') {Y W : Submodule K V} (hWY : W ≤ Y)
    (hW : ∀ w ∈ W, f w = 0) : finrank K (Y.map f) + finrank K W ≤ finrank K Y := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict Y)
  rw [LinearMap.range_domRestrict] at h1
  have h2 : finrank K W ≤ finrank K (LinearMap.ker (f.domRestrict Y)) := by
    rw [← (Submodule.comapSubtypeEquivOfLe hWY).finrank_eq]
    apply Submodule.finrank_mono
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
    exact hW _ hx
  omega

/-- `dim g⁻¹(T) + dim (im g + T) ≤ dim V + dim T`. -/
lemma finrank_comap_add_le {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] (g : V →ₗ[K] V') (T : Submodule K V') :
    finrank K (T.comap g) + finrank K ↥(LinearMap.range g ⊔ T) ≤ finrank K V + finrank K T := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (g.domRestrict (T.comap g))
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq] at h1
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range g) T
  have h4 := LinearMap.finrank_range_add_finrank_ker g
  have h5 : finrank K (LinearMap.ker (g.domRestrict (T.comap g))) ≤ finrank K (LinearMap.ker g) := by
    rw [(Submodule.equivMapOfInjective (T.comap g).subtype (fun a b h => Subtype.ext h)
      (LinearMap.ker (g.domRestrict (T.comap g)))).finrank_eq]
    apply Submodule.finrank_mono
    rintro _ ⟨x, hx, rfl⟩
    have hx' : g.domRestrict (T.comap g) x = 0 := hx
    rw [LinearMap.domRestrict_apply] at hx'
    exact LinearMap.mem_ker.mpr hx'
  omega

/-- For a basis matrix `E` of `W`, `dim A(W) = rank (A E)`. -/
lemma finrank_map_eq_rank {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n K) (E : Matrix n k K) {W : Submodule K (n → K)}
    (hE : LinearMap.range E.mulVecLin = W) : finrank K (W.map A.mulVecLin) = (A * E).rank := by
  rw [← hE, ← LinearMap.range_comp, ← Matrix.mulVecLin_mul]
  rfl

/-- `M(4) ≤ 6` for `crk ≤ 4`. -/
lemma ncrk_le_six_of_crk_le_four [Infinite K] {p q : Type*} [Fintype p] [Fintype q]
    (M : Submodule K (Matrix p q K)) (h : crk M ≤ 4) : ncrk M ≤ 6 := by
  rcases Nat.lt_or_ge (crk M) 4 with h3 | h4
  · have h1 := ncrk_le_fpc M
    have h2 : fpc (crk M) ≤ fpc 3 := fpc_mono (by omega)
    rw [fpc_three] at h2
    omega
  · exact ncrk_le_six_of_crk_eq_four M (by omega)

/-- `ncrk ≥ 7 ⇒ crk ≥ 5` (as `M(4) = 6`). -/
lemma five_le_crk_of_ncrk [Infinite K] {p q : Type*} [Fintype p] [Fintype q]
    (M : Submodule K (Matrix p q K)) (h : 7 ≤ ncrk M) : 5 ≤ crk M := by
  by_contra hc
  have := ncrk_le_six_of_crk_le_four M (by omega)
  omega

section Lift

variable {P : Type*} [AddCommGroup P] [Module K P]

/-- **Column restriction.** For an injective `E` with `u` columns, `ncrk f ≤ (n − u) + ncrk (f E)`. -/
lemma ncrk_le_colRestrict {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {u : ℕ}
    (f : P →ₗ[K] Matrix m n K) (E : Matrix n (Fin u) K) (hE : LinearMap.ker E.mulVecLin = ⊥) :
    ncrk (LinearMap.range f) ≤ (Fintype.card n - u) + ncrk (LinearMap.range (mulRightLin E ∘ₗ f)) := by
  obtain ⟨U', Y', hc', hs'⟩ := exists_compression_eq_ncrk (LinearMap.range (mulRightLin E ∘ₗ f))
  have hcQ : IsCompression (LinearMap.range f) (U'.map E.mulVecLin) Y' := by
    rintro _ ⟨X, rfl⟩ u hu
    obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hu
    have := hc' _ ⟨X, rfl⟩ u' hu'
    rw [LinearMap.comp_apply, mulRightLin_apply, ← Matrix.mulVec_mulVec] at this
    rw [Matrix.mulVecLin_apply]
    exact this
  have h1 := ncrk_le_of_compression hcQ
  rw [← (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hE) U').finrank_eq] at h1
  have h4 : finrank K U' ≤ u := (Submodule.finrank_le U').trans_eq
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  rw [Fintype.card_fin] at hs'
  omega

/-- **Row multiplication.** `ncrk (E f) ≤ ncrk f`. -/
lemma ncrk_mulLeft_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (g : P →ₗ[K] Matrix m n K) (E : Matrix k m K) :
    ncrk (LinearMap.range (mulLeftLin E ∘ₗ g)) ≤ ncrk (LinearMap.range g) := by
  obtain ⟨U', Y', hc', hs'⟩ := exists_compression_eq_ncrk (LinearMap.range g)
  have hcQ : IsCompression (LinearMap.range (mulLeftLin E ∘ₗ g)) U' (Y'.map E.mulVecLin) := by
    rintro _ ⟨X, rfl⟩ u hu
    rw [LinearMap.comp_apply, mulLeftLin_apply, ← Matrix.mulVec_mulVec]
    exact Submodule.mem_map_of_mem (hc' _ ⟨X, rfl⟩ u hu)
  have h1 := ncrk_le_of_compression hcQ
  have h2 := Submodule.finrank_map_le E.mulVecLin Y'
  omega

/-- **Row quotient.** With `Pm` killing `Z` (`v − G Pm v ∈ Z`), a compression `(U', Y')` of `Pm f` gives the
compression `(U', G Y' + Z)` of `f`, with `dim Z ≤ dim (G Y' + Z) ≤ dim Y' + dim Z`. -/
lemma rowQuot_comp {m n : Type*} [Fintype m] [Fintype n] {c : ℕ} (f : P →ₗ[K] Matrix m n K)
    (Z : Submodule K (m → K)) (G : Matrix m (Fin c) K) (Pm : Matrix (Fin c) m K)
    (hPm : ∀ v, v - G *ᵥ (Pm *ᵥ v) ∈ Z) (U' : Submodule K (n → K)) (Y' : Submodule K (Fin c → K))
    (hc' : IsCompression (LinearMap.range (mulLeftLin Pm ∘ₗ f)) U' Y') :
    IsCompression (LinearMap.range f) U' (Y'.map G.mulVecLin ⊔ Z) ∧
      finrank K ↥(Y'.map G.mulVecLin ⊔ Z) ≤ finrank K Y' + finrank K Z ∧
      finrank K Z ≤ finrank K ↥(Y'.map G.mulVecLin ⊔ Z) := by
  refine ⟨?_, ?_, Submodule.finrank_mono le_sup_right⟩
  · rintro _ ⟨X, rfl⟩ u hu
    set w := f X *ᵥ u with hw
    have hPw : Pm *ᵥ w ∈ Y' := by
      have := hc' _ ⟨X, rfl⟩ u hu
      rwa [LinearMap.comp_apply, mulLeftLin_apply, ← Matrix.mulVec_mulVec] at this
    exact Submodule.mem_sup.mpr ⟨G *ᵥ (Pm *ᵥ w), Submodule.mem_map_of_mem hPw, _, hPm w, by abel⟩
  · have h3 := Submodule.finrank_add_le_finrank_add_finrank (Y'.map G.mulVecLin) Z
    have h4 := Submodule.finrank_map_le G.mulVecLin Y'
    omega

/-- **Row quotient, `ncrk`.** `ncrk f ≤ dim Z + ncrk (Pm f)`. -/
lemma rowQuot_ncrk {m n : Type*} [Fintype m] [Fintype n] {c : ℕ} (f : P →ₗ[K] Matrix m n K)
    (Z : Submodule K (m → K)) (G : Matrix m (Fin c) K) (Pm : Matrix (Fin c) m K)
    (hPm : ∀ v, v - G *ᵥ (Pm *ᵥ v) ∈ Z) :
    ncrk (LinearMap.range f) ≤ finrank K Z + ncrk (LinearMap.range (mulLeftLin Pm ∘ₗ f)) := by
  obtain ⟨U', Y', hc', hs'⟩ := exists_compression_eq_ncrk (LinearMap.range (mulLeftLin Pm ∘ₗ f))
  obtain ⟨h1, h2, -⟩ := rowQuot_comp f Z G Pm hPm U' Y' hc'
  have := ncrk_le_of_compression h1
  omega

/-- **Row quotient, `d`.** `d_f ≤ dim Z + d_{Pm f}`. -/
lemma rowQuot_dQ {m n : Type*} [Fintype m] [Fintype n] {c : ℕ} (f : P →ₗ[K] Matrix m n K)
    (Z : Submodule K (m → K)) (G : Matrix m (Fin c) K) (Pm : Matrix (Fin c) m K)
    (hPm : ∀ v, v - G *ᵥ (Pm *ᵥ v) ∈ Z) :
    dQ (LinearMap.range f) ≤ finrank K Z + dQ (LinearMap.range (mulLeftLin Pm ∘ₗ f)) := by
  have hle : imgSpan (LinearMap.range f) ≤
      Z ⊔ (imgSpan (LinearMap.range (mulLeftLin Pm ∘ₗ f))).map G.mulVecLin := by
    show (⨆ A ∈ LinearMap.range f, LinearMap.range A.mulVecLin) ≤ _
    refine iSup₂_le fun A hA => ?_
    obtain ⟨X, rfl⟩ := hA
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply]
    set w := f X *ᵥ x with hw
    have hPw : Pm *ᵥ w ∈ imgSpan (LinearMap.range (mulLeftLin Pm ∘ₗ f)) := by
      have := mulVec_mem_imgSpan (L := LinearMap.range (mulLeftLin Pm ∘ₗ f))
        (A := (mulLeftLin Pm ∘ₗ f) X) ⟨X, rfl⟩ x
      rwa [LinearMap.comp_apply, mulLeftLin_apply, ← Matrix.mulVec_mulVec] at this
    exact Submodule.mem_sup.mpr ⟨_, hPm w, G *ᵥ (Pm *ᵥ w), Submodule.mem_map_of_mem hPw, by abel⟩
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank Z
    ((imgSpan (LinearMap.range (mulLeftLin Pm ∘ₗ f))).map G.mulVecLin)
  have h3 := Submodule.finrank_map_le G.mulVecLin (imgSpan (LinearMap.range (mulLeftLin Pm ∘ₗ f)))
  unfold dQ
  omega

/-- **Common kernel.** A family `f` kills a subspace of dimension `n − d^row(f)`. -/
lemma exists_common_kernel {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (f : P →ₗ[K] Matrix m n K) :
    ∃ K0 : Submodule K (n → K), finrank K K0 + dQrow (LinearMap.range f) = Fintype.card n ∧
      ∀ X, ∀ v ∈ K0, f X *ᵥ v = 0 := by
  refine ⟨perp (imgSpan (trSp (LinearMap.range f))), finrank_perp _, ?_⟩
  intro X v hv
  rw [mem_perp] at hv
  funext i
  have hmem : (f X)ᵀ ∈ trSp (LinearMap.range f) :=
    mem_trSp.mpr (by rw [Matrix.transpose_transpose]; exact ⟨X, rfl⟩)
  have h := hv _ (mulVec_mem_imgSpan hmem (Pi.single i 1))
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_single, mul_one] at h
  simpa using h

end Lift

section Res

variable {P : Type*} [AddCommGroup P] [Module K P] {ι m' n' : Type} [Fintype ι]
  [Fintype m'] [Fintype n'] [DecidableEq ι] [DecidableEq m'] [DecidableEq n']

/-- **The residual compression inequality** (Paper IV Lemma 2.1; Paper V Lemma 2.1, any dimension), in
the pointwise form of its proof. For a compression `(U, Y)` of `Q`, the residual family
`𝓜 = [[P₂₁, Q₂₁], [R₁, 0]]` has: every compression of `𝓜` of size `s` lifts to a compression of the whole
space of size `≤ r + s`; and `rank 𝓜(X) + rank R(X) + dim Q(X)U ≤ r + dim R(X)Y` for every `X`. -/
theorem residual (pf : P →ₗ[K] Matrix ι ι K) (qf : P →ₗ[K] Matrix ι n' K)
    (rf : P →ₗ[K] Matrix m' ι K) {r : ℕ} (hι : Fintype.card ι = r)
    (hRQ : ∀ X, rf X * qf X = 0) (hRPQ : ∀ X, rf X * pf X * qf X = 0)
    (U : Submodule K (n' → K)) (Y : Submodule K (ι → K)) (hUY : ∀ X, ∀ u ∈ U, qf X *ᵥ u ∈ Y) :
    ∃ (a b : ℕ) (Mf : P →ₗ[K] Matrix (Fin a ⊕ m') (Fin (finrank K Y) ⊕ Fin b) K),
      (∀ (U' : Submodule K (Fin (finrank K Y) ⊕ Fin b → K)) (Y' : Submodule K (Fin a ⊕ m' → K)),
        IsCompression (LinearMap.range Mf) U' Y' →
        ∃ (U'' : Submodule K (ι ⊕ n' → K)) (Y'' : Submodule K (ι ⊕ m' → K)),
          (∀ X, ∀ u ∈ U'', Matrix.fromBlocks (pf X) (qf X) (rf X) 0 *ᵥ u ∈ Y'') ∧
          finrank K Y'' + (Fintype.card (ι ⊕ n') - finrank K U'') ≤
            r + (finrank K Y' + (Fintype.card (Fin (finrank K Y) ⊕ Fin b) - finrank K U'))) ∧
      (∀ X, (Mf X).rank + (rf X).rank + finrank K (U.map (qf X).mulVecLin) ≤
        r + finrank K (Y.map (rf X).mulVecLin)) := by
  classical
  obtain ⟨EY, hEYr, hEYk⟩ := exists_basisMat Y
  obtain ⟨c, GY, PmY, hcY, hGYk, -, hGYN, hPmY⟩ := exists_compl_mat (le_top : Y ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, hι] at hcY
  have hPmY' : ∀ v, v - GY *ᵥ (PmY *ᵥ v) ∈ Y := fun v => hPmY v Submodule.mem_top
  obtain ⟨b, GD, PmD, hbD, hGDk, -, hGDN, hPmD⟩ := exists_compl_mat (le_top : U ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hbD
  set Mf : P →ₗ[K] Matrix (Fin c ⊕ m') (Fin (finrank K Y) ⊕ Fin b) K :=
    fromBlocksLin (mulLeftLin PmY ∘ₗ mulRightLin EY ∘ₗ pf) (mulLeftLin PmY ∘ₗ mulRightLin GD ∘ₗ qf)
      (mulRightLin EY ∘ₗ rf) with hMfdef
  have hMf : ∀ X, Mf X =
      Matrix.fromBlocks (PmY * (pf X * EY)) (PmY * (qf X * GD)) (rf X * EY) 0 := fun X => rfl
  refine ⟨c, b, Mf, ?_, ?_⟩
  · -- lifting compressions of `𝓜`
    intro U' Y' hc'
    set Φ : Matrix (ι ⊕ n') (Fin (finrank K Y) ⊕ Fin b) K := Matrix.fromBlocks EY 0 0 GD with hΦ
    set W : Matrix (ι ⊕ m') (Fin c ⊕ m') K := Matrix.fromBlocks GY 0 0 1 with hW
    refine ⟨U'.map Φ.mulVecLin ⊔ sumSub ⊥ U, sumSub Y ⊥ ⊔ Y'.map W.mulVecLin, ?_, ?_⟩
    · intro X v hv
      obtain ⟨v1, hv1, v0, hv0, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv1
      rw [mem_sumSub] at hv0
      have h0 : v0 ∘ Sum.inl = 0 := (Submodule.mem_bot K).mp hv0.1
      rw [Matrix.mulVec_add]
      refine Submodule.add_mem _ ?_ (Submodule.mem_sup_left ?_)
      · -- the `Φ w` part
        set t := pf X *ᵥ (EY *ᵥ (w ∘ Sum.inl)) + qf X *ᵥ (GD *ᵥ (w ∘ Sum.inr)) with ht
        have hΦw : Φ *ᵥ w = Sum.elim (EY *ᵥ (w ∘ Sum.inl)) (GD *ᵥ (w ∘ Sum.inr)) := by
          rw [hΦ, Matrix.fromBlocks_mulVec]
          simp
        have hXΦ : Matrix.fromBlocks (pf X) (qf X) (rf X) 0 *ᵥ (Φ *ᵥ w) =
            Sum.elim t (rf X *ᵥ (EY *ᵥ (w ∘ Sum.inl))) := by
          rw [hΦw, Matrix.fromBlocks_mulVec]
          simp [ht]
        have hWM : W *ᵥ (Mf X *ᵥ w) =
            Sum.elim (GY *ᵥ (PmY *ᵥ t)) (rf X *ᵥ (EY *ᵥ (w ∘ Sum.inl))) := by
          rw [hMf, hW, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
          ext (i | i)
          · simp [ht, Matrix.mulVec_add, Matrix.mulVec_mulVec]
          · simp [Matrix.mulVec_mulVec]
        refine Submodule.mem_sup.mpr ⟨Sum.elim (t - GY *ᵥ (PmY *ᵥ t)) 0, ?_, W *ᵥ (Mf X *ᵥ w),
          Submodule.mem_map_of_mem (hc' _ ⟨X, rfl⟩ w hw), ?_⟩
        · rw [mem_sumSub, Sum.elim_comp_inl, Sum.elim_comp_inr]
          exact ⟨hPmY' t, Submodule.zero_mem _⟩
        · rw [hWM, Matrix.mulVecLin_apply, hXΦ]
          ext (i | i)
          · simp
          · simp
      · -- the `0 × U` part
        rw [mem_sumSub, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, h0,
          Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add, Matrix.zero_mulVec, add_zero]
        exact ⟨hUY X _ hv0.2, Submodule.zero_mem _⟩
    · -- size
      have hΦinj : LinearMap.ker Φ.mulVecLin = ⊥ := by
        rw [eq_bot_iff]
        intro w hw
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hΦ, Matrix.fromBlocks_mulVec] at hw
        have h1 : EY *ᵥ (w ∘ Sum.inl) = 0 := by
          have := congrArg (fun v => v ∘ Sum.inl) hw
          simpa using this
        have h2 : GD *ᵥ (w ∘ Sum.inr) = 0 := by
          have := congrArg (fun v => v ∘ Sum.inr) hw
          simpa using this
        have h1' : w ∘ Sum.inl ∈ LinearMap.ker EY.mulVecLin := h1
        have h2' : w ∘ Sum.inr ∈ LinearMap.ker GD.mulVecLin := h2
        rw [hEYk, Submodule.mem_bot] at h1'
        rw [hGDk, Submodule.mem_bot] at h2'
        rw [Submodule.mem_bot]
        funext j
        rcases j with j | j
        · exact congrFun h1' j
        · exact congrFun h2' j
      have hinf : U'.map Φ.mulVecLin ⊓ sumSub ⊥ U = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
        obtain ⟨w, -, rfl⟩ := Submodule.mem_map.mp hx1
        rw [mem_sumSub] at hx2
        rw [Matrix.mulVecLin_apply, hΦ, Matrix.fromBlocks_mulVec] at hx2 ⊢
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
          zero_add] at hx2 ⊢
        have hD : GD *ᵥ (w ∘ Sum.inr) ∈ LinearMap.range GD.mulVecLin ⊓ U := ⟨⟨_, rfl⟩, hx2.2⟩
        rw [hGDN, Submodule.mem_bot] at hD
        rw [(Submodule.mem_bot K).mp hx2.1, hD, Submodule.mem_bot]
        funext j
        rcases j with j | j <;> rfl
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq (U'.map Φ.mulVecLin) (sumSub ⊥ U)
      rw [hinf, finrank_bot, add_zero, finrank_sumSub, finrank_bot, zero_add,
        ← (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hΦinj) U').finrank_eq] at h2
      have h1 : finrank K ↥(sumSub Y ⊥ ⊔ Y'.map W.mulVecLin) ≤ finrank K Y + finrank K Y' := by
        refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
        rw [finrank_sumSub, finrank_bot, add_zero]
        exact Nat.add_le_add_left (Submodule.finrank_map_le _ _) _
      have h3 : finrank K U' ≤ finrank K Y + b := (Submodule.finrank_le U').trans_eq
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_fin])
      simp only [Fintype.card_sum, Fintype.card_fin, hι]
      omega
  · -- the pointwise rank inequality
    intro X
    set A := U.map (qf X).mulVecLin with hA
    set T := Y.map (rf X).mulVecLin with hT
    have hAY : A ≤ Y := by
      rintro _ ⟨u, hu, rfl⟩
      exact hUY X u hu
    set S := T.comap (rf X * GY).mulVecLin with hS
    set Wd : Submodule K (Fin (finrank K Y) ⊕ Fin b → K) := sumSub (A.comap EY.mulVecLin) ⊤ with hWd
    -- (1) `𝓜(X)` maps `Wd` into `S × 0`
    have h1 : Wd.map (Mf X).mulVecLin ≤ sumSub S ⊥ := by
      rintro _ ⟨w, hw0, rfl⟩
      have hw : w ∈ sumSub (A.comap EY.mulVecLin) ⊤ := hw0
      rw [mem_sumSub] at hw
      obtain ⟨u, hu, hue⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hw.1)
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hue
      have e1 : rf X *ᵥ (pf X *ᵥ (EY *ᵥ (w ∘ Sum.inl))) = 0 := by
        rw [← hue, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hRPQ X, Matrix.zero_mulVec]
      have e2 : rf X *ᵥ (qf X *ᵥ (GD *ᵥ (w ∘ Sum.inr))) = 0 := by
        rw [Matrix.mulVec_mulVec, hRQ X, Matrix.zero_mulVec]
      have e3 : rf X *ᵥ (EY *ᵥ (w ∘ Sum.inl)) = 0 := by
        rw [← hue, Matrix.mulVec_mulVec, hRQ X, Matrix.zero_mulVec]
      set t := pf X *ᵥ (EY *ᵥ (w ∘ Sum.inl)) + qf X *ᵥ (GD *ᵥ (w ∘ Sum.inr)) with ht
      have hRt : rf X *ᵥ t = 0 := by rw [ht, Matrix.mulVec_add, e1, e2, add_zero]
      rw [mem_sumSub, Matrix.mulVecLin_apply, hMf, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
        Sum.elim_comp_inr]
      refine ⟨?_, ?_⟩
      · have heq : (PmY * (pf X * EY)) *ᵥ (w ∘ Sum.inl) + (PmY * (qf X * GD)) *ᵥ (w ∘ Sum.inr) =
            PmY *ᵥ t := by
          simp only [ht, Matrix.mulVec_add, Matrix.mulVec_mulVec]
        rw [heq]
        show (rf X * GY).mulVecLin (PmY *ᵥ t) ∈ T
        refine ⟨-(t - GY *ᵥ (PmY *ᵥ t)), Y.neg_mem (hPmY' t), ?_⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_neg, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, hRt, zero_sub, neg_neg]
      · rw [Matrix.zero_mulVec, add_zero, ← Matrix.mulVec_mulVec, e3]
        exact Submodule.zero_mem _
    -- (2) `rank 𝓜(X) ≤ dim 𝓜(X)(Wd) + codim Wd`
    have h2 : (Mf X).rank ≤ finrank K (Wd.map (Mf X).mulVecLin) +
        (finrank K (Fin (finrank K Y) ⊕ Fin b → K) - finrank K Wd) :=
      finrank_range_le_map_add (Mf X).mulVecLin Wd
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h2
    have h1' : finrank K (Wd.map (Mf X).mulVecLin) ≤ finrank K S := by
      have := Submodule.finrank_mono h1
      rwa [finrank_sumSub, finrank_bot, add_zero] at this
    -- (3) `dim Wd = dim Q(X)U + b`
    have h3 : finrank K Wd = finrank K A + b := by
      have hmc : (A.comap EY.mulVecLin).map EY.mulVecLin = A := by
        rw [Submodule.map_comap_eq, hEYr]
        exact inf_eq_right.mpr hAY
      have hfc : finrank K (A.comap EY.mulVecLin) = finrank K A := by
        rw [(Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hEYk) _).finrank_eq, hmc]
      rw [hWd, finrank_sumSub, hfc, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    -- (4) `dim S + rank R(X) ≤ c + dim R(X)Y`
    have h4 : finrank K S + finrank K ↥(LinearMap.range (rf X * GY).mulVecLin ⊔ T) ≤
        c + finrank K T := by
      have := finrank_comap_add_le (rf X * GY).mulVecLin T
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    have h5 : (rf X).rank ≤ finrank K ↥(LinearMap.range (rf X * GY).mulVecLin ⊔ T) := by
      apply Submodule.finrank_mono
      rintro _ ⟨v, rfl⟩
      refine Submodule.mem_sup.mpr ⟨(rf X * GY) *ᵥ (PmY *ᵥ v), ⟨PmY *ᵥ v, rfl⟩,
        rf X *ᵥ (v - GY *ᵥ (PmY *ᵥ v)), ⟨_, hPmY' v, rfl⟩, ?_⟩
      rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
      congr 1
      abel
    have h6 : finrank K A ≤ finrank K Y := Submodule.finrank_mono hAY
    omega

end Res

end PaperVI
