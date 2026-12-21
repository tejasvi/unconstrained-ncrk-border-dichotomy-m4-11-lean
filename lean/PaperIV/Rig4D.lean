/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4C

/-!
# Rank-4 rigidity, part 4: the six-column case when `ncrk R = 3` (Type 4, full `Alt₃`)

`six_caseA` (`main.tex` line 418). Here `rank2_structure` gives a common kernel vector `z` of `R`.
* Modulo `z`, `Q(X)` has rank `≤ 1` generically, hence always. This gives a compression of
  `{Pm Q(X)}` of size `≤ 1`.
  - Either all `im Q(X)` lie in a plane, and `plane_contra` shows `ncrk R ≤ 2`;
  - or there is `w ≠ 0` with `Q(X) w ∈ K z` for all `X`.
* With `v` completing `w` and `zcol`, `vcol` the corresponding columns, `R P Q = 0` gives
  `R(X) P(X) z = 0` generically. So `N(X) = Pm [P(X) z | Q(X) v]` has rank `≤ 1` generically.
* A compression `(U'', Y'')` of `{N(X)}` of size `≤ 1` lifts to the compression
  `(Φ U'' + 0 × K w, (G Y'' + K z) × 0)` of the whole space, of size `≤ 5`.

This replaces the paper's appeal to the `Alt₃` normal form and [Tom26c, Lemma 3.2].
-/

open scoped BigOperators Matrix
open Module TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K]

/-- Juxtaposing two linear families of matrices. -/
def fromColsLin {P : Type*} [AddCommGroup P] [Module K P] {r c₁ c₂ : Type*}
    (f : P →ₗ[K] Matrix r c₁ K) (g : P →ₗ[K] Matrix r c₂ K) : P →ₗ[K] Matrix r (c₁ ⊕ c₂) K where
  toFun X := Matrix.fromCols (f X) (g X)
  map_add' X Y := by ext i (j | j) <;> simp [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]
  map_smul' a X := by ext i (j | j) <;> simp [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

lemma fromColsLin_apply {P : Type*} [AddCommGroup P] [Module K P] {r c₁ c₂ : Type*}
    (f : P →ₗ[K] Matrix r c₁ K) (g : P →ₗ[K] Matrix r c₂ K) (X : P) :
    fromColsLin f g X = Matrix.fromCols (f X) (g X) := rfl

/-- The column matrix of a vector. -/
def colMat {ι : Type*} (z : ι → K) : Matrix ι (Fin 1) K := Matrix.of fun i _ => z i

lemma colMat_mulVec {ι : Type*} (z : ι → K) (c : Fin 1 → K) : colMat z *ᵥ c = c 0 • z := by
  funext i
  simp [colMat, Matrix.mulVec, dotProduct, mul_comm]

section Six

variable [Infinite K] {P : Type*} [AddCommGroup P] [Module K P] {ι m' n' : Type} [Fintype ι]
  [Fintype m'] [Fintype n'] [DecidableEq ι] [DecidableEq m'] [DecidableEq n']

omit [DecidableEq ι] [DecidableEq m'] [DecidableEq n'] in
/-- If every `im Q(X)` lies in a fixed subspace of dimension `≤ 2` and `crk Q ≥ 2`, then `R` kills that
subspace, so `ncrk R ≤ 2`. -/
theorem plane_contra (qf : P →ₗ[K] Matrix ι n' K) (rf : P →ₗ[K] Matrix m' ι K)
    (hι : Fintype.card ι = 4) (hRQ : ∀ X, rf X * qf X = 0) (X₂ : P) (hX₂ : 2 ≤ (qf X₂).rank)
    (hRn : 3 ≤ ncrk (LinearMap.range rf)) (Z₂ : Submodule K (ι → K)) (hZ₂ : finrank K Z₂ ≤ 2)
    (hQZ : ∀ X y, qf X *ᵥ y ∈ Z₂) : False := by
  classical
  obtain ⟨E, hEr, hEk⟩ := exists_basisMat Z₂
  have hrange : ∀ X, LinearMap.range (qf X).mulVecLin ≤ Z₂ := by
    rintro X _ ⟨y, rfl⟩; exact hQZ X y
  have hZ₂ge : 2 ≤ finrank K Z₂ := hX₂.trans (Submodule.finrank_mono (hrange X₂))
  have hRE : ∀ X, rf X * E = 0 := by
    intro X
    have hr : ((mulRightLin E ∘ₗ rf) X).rank ≤ 0 := by
      refine rank_le_of_generic (mulRightLin E ∘ₗ rf) qf X₂ hX₂ (fun X hX => ?_) X
      have heq : LinearMap.range (qf X).mulVecLin = Z₂ :=
        Submodule.eq_of_le_of_finrank_le (hrange X) (by
          show finrank K Z₂ ≤ (qf X).rank
          omega)
      obtain ⟨S, hS⟩ := exists_mul_eq_of_range_le (hEr.trans heq.symm).le
      show (rf X * E).rank ≤ 0
      rw [← hS, ← Matrix.mul_assoc, hRQ X, Matrix.zero_mul, Matrix.rank_zero]
    exact eq_zero_of_rank_eq_zero (Nat.le_zero.mp hr)
  have hc : IsCompression (LinearMap.range rf) Z₂ ⊥ := by
    rintro A ⟨X, rfl⟩ u hu
    obtain ⟨c, rfl⟩ := hEr.ge hu
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hRE X, Matrix.zero_mulVec]
    exact Submodule.zero_mem _
  have := ncrk_le_of_compression hc
  rw [finrank_bot, zero_add, hι] at this
  omega

/-- **Type 4** (`main.tex` line 418): `ncrk R ≥ 3` yields a compression of the whole space of size
`≤ 5`. -/
theorem six_caseA (pf : P →ₗ[K] Matrix ι ι K) (qf : P →ₗ[K] Matrix ι n' K)
    (rf : P →ₗ[K] Matrix m' ι K) (hι : Fintype.card ι = 4) (hn' : Fintype.card n' = 2)
    (hRQ : ∀ X, rf X * qf X = 0) (hRPQ : ∀ X, rf X * pf X * qf X = 0)
    (hQc : crk (LinearMap.range qf) = 2) (hRc : crk (LinearMap.range rf) = 2)
    (hRn : 3 ≤ ncrk (LinearMap.range rf))
    (hN : ∀ (U : Submodule K (ι ⊕ n' → K)) (Y : Submodule K (ι ⊕ m' → K)),
      (∀ X, ∀ u ∈ U, Matrix.fromBlocks (pf X) (qf X) (rf X) 0 *ᵥ u ∈ Y) →
        6 ≤ finrank K Y + (Fintype.card (ι ⊕ n') - finrank K U)) : False := by
  classical
  -- a common kernel vector `z` of `R`
  obtain ⟨-, hz, -⟩ := rank2_structure (LinearMap.range rf) hRc.le (by omega)
  obtain ⟨z, hz0, hzk'⟩ := hz (by rw [hι])
  have hzk : ∀ X, rf X *ᵥ z = 0 := fun X => hzk' _ ⟨X, rfl⟩
  set Z : Submodule K (ι → K) := K ∙ z with hZdef
  have hZ1 : finrank K Z = 1 := finrank_span_singleton hz0
  have hZk : ∀ X, ∀ y ∈ Z, rf X *ᵥ y = 0 := by
    intro X y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [Matrix.mulVec_smul, hzk X, smul_zero]
  obtain ⟨c, G, Pm, hcN, hGk, -, hGN, hPm⟩ := exists_compl_mat (le_top : Z ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, hι, hZ1] at hcN
  have hPm' : ∀ v, v - G *ᵥ (Pm *ᵥ v) ∈ Z := fun v => hPm v Submodule.mem_top
  have hker : ∀ v, Pm *ᵥ v = 0 → v ∈ Z := fun v h => by simpa [h] using hPm' v
  have hRfac : ∀ X, rf X = rf X * G * Pm := fun X => eq_mul_mul_of_ker hPm' (hZk X)
  have hrG : ∀ X, (rf X).rank ≤ (rf X * G).rank := fun X => by
    conv_lhs => rw [hRfac X]
    exact Matrix.rank_mul_le_left _ _
  obtain ⟨R0, ⟨X₁, rfl⟩, hX₁⟩ := exists_rank_eq_crk (LinearMap.range rf)
  obtain ⟨Q0, ⟨X₂, rfl⟩, hX₂⟩ := exists_rank_eq_crk (LinearMap.range qf)
  have hX₁' : 2 ≤ (rf X₁).rank := le_of_eq (by rw [hX₁, hRc])
  have hX₂' : 2 ≤ (qf X₂).rank := le_of_eq (by rw [hX₂, hQc])
  -- generically, a matrix killed by `R(X) G` has rank `≤ 1`
  have hgen : ∀ X {s : Type} [Fintype s] (M : Matrix (Fin c) s K), 2 ≤ (rf X).rank →
      (rf X * G) * M = 0 → M.rank ≤ 1 := by
    intro X s _ M hX hM
    have h1 := rank_add_rank_le_of_mul_eq_zero hM
    rw [Fintype.card_fin] at h1
    have h2 := hrG X
    omega
  -- `Pm Q(X)` has rank `≤ 1`
  set qp : P →ₗ[K] Matrix (Fin c) n' K := mulLeftLin Pm ∘ₗ qf with hqp
  have hqp : ∀ X, (qp X).rank ≤ 1 := by
    intro X
    refine rank_le_of_generic qp rf X₁ hX₁' (fun X hX => ?_) X
    exact hgen X (Pm * qf X) hX (by rw [← Matrix.mul_assoc, ← hRfac X, hRQ X])
  have hqpn : ncrk (LinearMap.range qp) ≤ 1 :=
    ncrk_le_one_of_crk_le_one _ (crk_le_of_forall (by rintro _ ⟨X, rfl⟩; exact hqp X))
  obtain ⟨U₂, Y₃, hc₂, hsize₂⟩ := exists_compression_eq_ncrk (LinearMap.range qp)
  rw [hn'] at hsize₂
  -- either a plane contains every `im Q(X)` …
  by_cases hY₃ : 1 ≤ finrank K Y₃
  · have hU₂ : U₂ = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fintype_fun_eq_card, hn']
      have := Submodule.finrank_le U₂
      rw [Module.finrank_fintype_fun_eq_card, hn'] at this
      omega)
    refine plane_contra qf rf hι hRQ X₂ hX₂' hRn (Y₃.map G.mulVecLin ⊔ Z) ?_ ?_
    · have := Submodule.finrank_add_le_finrank_add_finrank (Y₃.map G.mulVecLin) Z
      have := Submodule.finrank_map_le G.mulVecLin Y₃
      omega
    · intro X y
      have hy : Pm *ᵥ (qf X *ᵥ y) ∈ Y₃ := by
        have := hc₂ _ ⟨X, rfl⟩ y (by rw [hU₂]; exact Submodule.mem_top)
        rwa [show qp X = Pm * qf X from rfl, ← Matrix.mulVec_mulVec] at this
      exact Submodule.mem_sup.mpr ⟨G *ᵥ (Pm *ᵥ (qf X *ᵥ y)), Submodule.mem_map_of_mem hy, _,
        hPm' (qf X *ᵥ y), by abel⟩
  -- … or some `w ≠ 0` has `Q(X) w ∈ K z` for all `X`
  have hY₃0 : finrank K Y₃ = 0 := by omega
  have hU₂1 : 1 ≤ finrank K U₂ := by omega
  obtain ⟨w, hwU, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U₂) (by
    intro h; rw [h, finrank_bot] at hU₂1; omega)
  have hY₃b : Y₃ = ⊥ := Submodule.finrank_eq_zero.mp hY₃0
  have hQw : ∀ X, qf X *ᵥ w ∈ Z := by
    intro X
    apply hker
    have := hc₂ _ ⟨X, rfl⟩ w hwU
    rw [hY₃b, Submodule.mem_bot] at this
    rwa [Matrix.mulVec_mulVec]
  -- `Q(X) w ≢ 0`
  have hX₄ : ∃ X₄, 1 ≤ ((mulRightLin (colMat w) ∘ₗ qf) X₄).rank := by
    by_contra hall
    have h0 : ∀ X, qf X *ᵥ w = 0 := by
      intro X
      have h1 : (qf X * colMat w).rank = 0 := by
        by_contra h; exact hall ⟨X, by show 1 ≤ (qf X * colMat w).rank; omega⟩
      have h2 := congrArg (fun M => M *ᵥ (fun _ => (1 : K))) (eq_zero_of_rank_eq_zero h1)
      simpa [← Matrix.mulVec_mulVec, colMat_mulVec] using h2
    have hcomp := hN (sumSub ⊥ (K ∙ w)) ⊥ (by
      intro X u hu
      rw [mem_sumSub] at hu
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu.2
      rw [Submodule.mem_bot] at hu ⊢
      rw [Matrix.fromBlocks_mulVec, hu.1, ← ha]
      ext (i | i) <;> simp [Matrix.mulVec_smul, h0 X])
    rw [finrank_bot, finrank_sumSub, finrank_bot, finrank_span_singleton hw0, Fintype.card_sum, hι,
      hn'] at hcomp
    omega
  obtain ⟨X₄, hX₄⟩ := hX₄
  -- `v` completing `w`
  obtain ⟨c', G', -, hc', hG'k, -, hG'N, -⟩ := exists_compl_mat (le_top : (K ∙ w) ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, hn', finrank_span_singleton hw0] at hc'
  have hc'1 : c' = 1 := by omega
  subst hc'1
  set v : n' → K := G' *ᵥ (fun _ => 1) with hv
  have hv0 : ∀ a : K, a • v ∈ K ∙ w → a = 0 := by
    intro a ha
    have h1 : a • v ∈ LinearMap.range G'.mulVecLin ⊓ (K ∙ w) :=
      ⟨⟨a • fun _ => (1 : K), by rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul]⟩, ha⟩
    rw [hG'N, Submodule.mem_bot, hv, ← Matrix.mulVec_smul] at h1
    have h2 : a • (fun _ : Fin 1 => (1 : K)) ∈ LinearMap.ker G'.mulVecLin := h1
    rw [hG'k, Submodule.mem_bot] at h2
    simpa using congrFun h2 0
  -- `N(X) = Pm [P(X) z | Q(X) v]` has rank `≤ 1`
  set Nf : P →ₗ[K] Matrix (Fin c) (Fin 1 ⊕ Fin 1) K :=
    mulLeftLin Pm ∘ₗ fromColsLin (mulRightLin (colMat z) ∘ₗ pf) (mulRightLin (colMat v) ∘ₗ qf)
    with hNf
  have hNf_apply : ∀ X, Nf X = Pm * Matrix.fromCols (pf X * colMat z) (qf X * colMat v) :=
    fun X => rfl
  obtain ⟨X₀, hX₀1, hX₀2⟩ := exists_common_generic rf (mulRightLin (colMat w) ∘ₗ qf) X₁ X₄ hX₁' hX₄
  have hNr : ∀ X, (Nf X).rank ≤ 1 := by
    intro X
    refine rank_le_of_generic₂ Nf rf (mulRightLin (colMat w) ∘ₗ qf) X₀ hX₀1 hX₀2
      (fun X h1 h2 => ?_) X
    -- `R(X) P(X) z = 0`
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hQw X)
    have hs0 : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_smul] at hs
      have : qf X * colMat w = 0 := by
        refine eq_zero_of_mulVec_eq_zero fun c => ?_
        rw [← Matrix.mulVec_mulVec, colMat_mulVec, Matrix.mulVec_smul, ← hs, smul_zero]
      have h2' : 1 ≤ (qf X * colMat w).rank := h2
      rw [this, Matrix.rank_zero] at h2'
      omega
    have hRPz : rf X *ᵥ (pf X *ᵥ z) = 0 := by
      have h0 := congrArg (fun M => M *ᵥ w) (hRPQ X)
      simp only [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec] at h0
      rw [← hs, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_eq_zero] at h0
      exact h0.resolve_left hs0
    refine hgen X (Nf X) h1 ?_
    rw [hNf_apply, ← Matrix.mul_assoc, ← hRfac X, Matrix.mul_fromCols]
    ext i (j | j)
    · simp only [Matrix.fromCols_apply_inl, Matrix.zero_apply]
      have : rf X * (pf X * colMat z) = 0 := eq_zero_of_mulVec_eq_zero fun c => by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, colMat_mulVec, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hRPz, smul_zero]
      rw [this, Matrix.zero_apply]
    · simp only [Matrix.fromCols_apply_inr, Matrix.zero_apply]
      rw [← Matrix.mul_assoc, hRQ X, Matrix.zero_mul, Matrix.zero_apply]
  have hNn : ncrk (LinearMap.range Nf) ≤ 1 :=
    ncrk_le_one_of_crk_le_one _ (crk_le_of_forall (by rintro _ ⟨X, rfl⟩; exact hNr X))
  obtain ⟨U'', Y'', hcN, hsizeN⟩ := exists_compression_eq_ncrk (LinearMap.range Nf)
  -- the lifted compression
  set Φ : Matrix (ι ⊕ n') (Fin 1 ⊕ Fin 1) K := Matrix.fromBlocks (colMat z) 0 0 (colMat v) with hΦ
  have hΦmem : ∀ c, Φ *ᵥ c ∈ sumSub (⊥ : Submodule K (ι → K)) (K ∙ w) → c = 0 := by
    intro c hc
    rw [mem_sumSub, hΦ, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add, colMat_mulVec, colMat_mulVec,
      Submodule.mem_bot, smul_eq_zero] at hc
    have h1 : c (Sum.inl 0) = 0 := hc.1.resolve_right hz0
    have h2 : c (Sum.inr 0) = 0 := hv0 _ hc.2
    funext j
    rcases j with j | j
    · rw [Subsingleton.elim j 0]; exact h1
    · rw [Subsingleton.elim j 0]; exact h2
  have hΦinj : LinearMap.ker Φ.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    rw [Submodule.mem_bot]
    exact hΦmem c (by rw [hc]; exact Submodule.zero_mem _)
  have hcomp := hN (U''.map Φ.mulVecLin ⊔ sumSub ⊥ (K ∙ w)) (sumSub (Y''.map G.mulVecLin ⊔ Z) ⊥) (by
    intro X u hu
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨c₀, hc₀, rfl⟩ := Submodule.mem_map.mp hy₁
    rw [Matrix.mulVec_add]
    refine Submodule.add_mem _ ?_ ?_
    · -- `y₁ = Φ c₀`
      have hinl : (Φ *ᵥ c₀) ∘ Sum.inl = colMat z *ᵥ (c₀ ∘ Sum.inl) := by
        rw [hΦ, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Matrix.zero_mulVec, add_zero]
      have hinr : (Φ *ᵥ c₀) ∘ Sum.inr = colMat v *ᵥ (c₀ ∘ Sum.inr) := by
        rw [hΦ, Matrix.fromBlocks_mulVec, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add]
      rw [mem_sumSub, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
        Sum.elim_comp_inr, hinl, hinr]
      constructor
      · set t := pf X *ᵥ (colMat z *ᵥ (c₀ ∘ Sum.inl)) + qf X *ᵥ (colMat v *ᵥ (c₀ ∘ Sum.inr))
          with ht
        have htc : t = Matrix.fromCols (pf X * colMat z) (qf X * colMat v) *ᵥ c₀ := by
          rw [Matrix.fromCols_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hPt : Pm *ᵥ t ∈ Y'' := by
          rw [htc, Matrix.mulVec_mulVec, ← hNf_apply]
          exact hcN _ ⟨X, rfl⟩ c₀ hc₀
        exact Submodule.mem_sup.mpr ⟨G *ᵥ (Pm *ᵥ t), Submodule.mem_map_of_mem hPt, _, hPm' t,
          by abel⟩
      · rw [colMat_mulVec, hZk X _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)),
          Matrix.zero_mulVec, add_zero]
        exact Submodule.zero_mem _
    · -- `y₂ ∈ 0 × K w`
      rw [mem_sumSub] at hy₂
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy₂.2
      have h0 : y₂ ∘ Sum.inl = 0 := (Submodule.mem_bot K).mp hy₂.1
      rw [mem_sumSub, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, h0, ← ha,
        Matrix.mulVec_zero, zero_add, Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero,
        Matrix.mulVec_smul]
      exact ⟨Submodule.mem_sup_right (Z.smul_mem a (hQw X)), Submodule.zero_mem _⟩)
  have hdY : finrank K ↥(sumSub (Y''.map G.mulVecLin ⊔ Z) (⊥ : Submodule K (m' → K))) ≤
      finrank K Y'' + 1 := by
    rw [finrank_sumSub, finrank_bot, add_zero]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    rw [hZ1]
    exact Nat.add_le_add_right (Submodule.finrank_map_le _ _) _
  have hdU : finrank K U'' + 1 ≤
      finrank K ↥(U''.map Φ.mulVecLin ⊔ sumSub (⊥ : Submodule K (ι → K)) (K ∙ w)) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U''.map Φ.mulVecLin) (sumSub ⊥ (K ∙ w))
    have hinf : U''.map Φ.mulVecLin ⊓ sumSub ⊥ (K ∙ w) = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hx1, hx2⟩
      obtain ⟨c, -, rfl⟩ := Submodule.mem_map.mp hx1
      rw [Submodule.mem_bot, Matrix.mulVecLin_apply, hΦmem c hx2, Matrix.mulVec_zero]
    rw [hinf, finrank_bot, add_zero, finrank_sumSub, finrank_bot, zero_add,
      finrank_span_singleton hw0,
      ← (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hΦinj) U'').finrank_eq] at h1
    omega
  have h3 : finrank K U'' ≤ 2 := (Submodule.finrank_le U'').trans_eq (by
    rw [Module.finrank_fintype_fun_eq_card]; simp)
  simp only [Fintype.card_sum, Fintype.card_fin] at hsizeN
  rw [Fintype.card_sum, hι, hn'] at hcomp
  omega

end Six

end PaperIV
