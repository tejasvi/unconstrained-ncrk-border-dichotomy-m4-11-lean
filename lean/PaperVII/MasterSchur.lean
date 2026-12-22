/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.MasterPencil

/-!
# Proposition 2.2 (master Schur-complement bound)

`master_schur : MasterSchur K` over every infinite field `K`. The conclusions are proved in this order:
* `r₀ > q₀`: from uniqueness, applied to the compression `(⊤, ⊤)`.
* `ncrk Q_Q = n_QQ`: by lifting a compression of `Q_Q` (`ncrk_le_card_add_ncrk_tr`).
* `r_QQ ≥ 1`.
* `r_{R_Q} + r_QQ ≤ k`: at a common generic point, using `R_Q Q_Q = 0` (`block_core_gen`).
* (1):
  - `a + b > n_QQ`: from the induced `(k + a, b)`-compression.
  - `|C_unc| ≤ crk Q₀,₁₂`: from `diag(I, 0)`.
  - `σ ≤ r_QQ`: by the column split.
  - `c₁₂' + c₂₁' ≤ c₀ ≤ σ` and `c₀ ≤ b`: at a generic point, and from `master_pt`.
  - `ncrk Q_c,₁₂ = p_c` and `ncrk Q_c,₂₁ = q_c`: by lifting compressions.
* (2):
  - `crk B̂' ≤ arg`: from `master_pt` at a point generic for `Q_Q` (`rank_le_of_generic`).
  - `arg ≤ k`.
  - The compression: rows `C_unc ⊔ C₁`, columns `C_cov`, and a minimal compression of `B̂'`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVII

variable {K : Type*} [Field K]

/-- `rank M ≤ |α| + rank(M restricted to the columns β)`. -/
lemma rank_le_card_add_rank_inr {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (M : Matrix ι (α ⊕ β) K) : M.rank ≤ Fintype.card α + (M.submatrix id Sum.inr).rank := by
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.range (M.submatrix id Sum.inl).mulVecLin ⊔
      LinearMap.range (M.submatrix id Sum.inr).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine Submodule.mem_sup.mpr ⟨_, ⟨v ∘ Sum.inl, rfl⟩, _, ⟨v ∘ Sum.inr, rfl⟩, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range (M.submatrix id Sum.inl).mulVecLin) (LinearMap.range (M.submatrix id Sum.inr).mulVecLin)
  have h3 := Matrix.rank_le_card_width (M.submatrix id Sum.inl)
  unfold Matrix.rank at h3 ⊢
  omega

section Emb

variable {Cu C1 C2 Rc Ru J1 J2 : Type}

/-- The columns of the final compression: `C_unc ⊕ J₁'` (inside `U''`) and `J₂'`; `C_cov` is zero. -/
def iotaU : ((Cu ⊕ J1) ⊕ J2 → K) →ₗ[K] ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2) → K) where
  toFun v := fun col => match col with
    | Sum.inl (Sum.inl a) => v (Sum.inl (Sum.inl a))
    | Sum.inl (Sum.inr _) => 0
    | Sum.inr (Sum.inl j) => v (Sum.inl (Sum.inr j))
    | Sum.inr (Sum.inr j) => v (Sum.inr j)
  map_add' v w := by funext col; rcases col with (a | c) | (j | j) <;> simp
  map_smul' c v := by funext col; rcases col with (a | c) | (j | j) <;> simp

/-- The rows of the final compression: `C_unc ⊕ C₁` (free) and `C₂ ⊕ R_cov` (inside `Y''`); `R_unc` is zero. -/
def iotaY : ((Cu ⊕ C1) ⊕ (C2 ⊕ Rc) → K) →ₗ[K] ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru) → K) where
  toFun w := fun row => match row with
    | Sum.inl (Sum.inl a) => w (Sum.inl (Sum.inl a))
    | Sum.inl (Sum.inr (Sum.inl c)) => w (Sum.inl (Sum.inr c))
    | Sum.inl (Sum.inr (Sum.inr c)) => w (Sum.inr (Sum.inl c))
    | Sum.inr (Sum.inl r) => w (Sum.inr (Sum.inr r))
    | Sum.inr (Sum.inr _) => 0
  map_add' v w := by funext row; rcases row with (a | (c | c)) | (r | r) <;> simp
  map_smul' c v := by funext row; rcases row with (a | (c | c)) | (r | r) <;> simp

lemma iotaU_injective : Function.Injective (iotaU (K := K) (Cu := Cu) (C1 := C1) (C2 := C2) (J1 := J1)
    (J2 := J2)) := by
  intro v w h
  funext p
  rcases p with (a | j) | j
  · exact congrFun h (Sum.inl (Sum.inl a))
  · exact congrFun h (Sum.inr (Sum.inl j))
  · exact congrFun h (Sum.inr (Sum.inr j))

lemma iotaY_injective : Function.Injective (iotaY (K := K) (Cu := Cu) (C1 := C1) (C2 := C2) (Rc := Rc)
    (Ru := Ru)) := by
  intro v w h
  funext p
  rcases p with (a | c) | (c | r)
  · exact congrFun h (Sum.inl (Sum.inl a))
  · exact congrFun h (Sum.inl (Sum.inr (Sum.inl c)))
  · exact congrFun h (Sum.inl (Sum.inr (Sum.inr c)))
  · exact congrFun h (Sum.inr (Sum.inl r))

end Emb

/-- **Proposition 2.2** (master Schur-complement bound), over every infinite field. -/
theorem master_schur [Infinite K] : MasterSchur K := by
  intro Cu C1 C2 Rc Ru J1 J2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q₀ k nQQ hk1 hcrk hB0 hncrk hnQQ huniq hRz hab
    hQcz hpq rQQ σ c21
  have hk : k = Fintype.card Cu + (Fintype.card C1 + Fintype.card C2) := rfl
  have hn : nQQ = Fintype.card J1 + Fintype.card J2 := rfl
  have hr : rQQ = crk (Q₀.map blkQQ) := rfl
  have hs : σ = crk (Q₀.map blkQ012) - Fintype.card Cu := rfl
  have hc : c21 = crk (Q₀.map blkQc21) := rfl
  clear_value k nQQ rQQ σ c21
  classical
  have hcardC : Fintype.card (Cu ⊕ (C1 ⊕ C2)) = Fintype.card Cu + (Fintype.card C1 + Fintype.card C2) := by
    simp [Fintype.card_sum]
  have hcardJ : Fintype.card (J1 ⊕ J2) = Fintype.card J1 + Fintype.card J2 := Fintype.card_sum
  have hcrk' : crk Q₀ ≤ Fintype.card (Cu ⊕ (C1 ⊕ C2)) := by omega
  -- the block lemma
  have hS : ∀ X ∈ Q₀, ∀ (i : Rc ⊕ Ru) (j : J1 ⊕ J2), X (Sum.inr i) (Sum.inr j) = 0 := fun X hX i j => by
    have := congrFun (congrFun (block_core_gen hB0 hcrk' hX).1 i) j
    simpa [Matrix.toBlocks₂₂] using this
  have hRQ : ∀ X ∈ Q₀, blkRQ X * blkQQ X = 0 := fun X hX => by
    have := (block_core_gen hB0 hcrk' hX).2
    have e1 : blkRQ X = X.toBlocks₂₁ := by ext; rfl
    have e2 : blkQQ X = X.toBlocks₁₂ := by ext; rfl
    rw [e1, e2]
    exact this
  have hpt := fun X (hX : X ∈ Q₀) => master_pt hB0 hcrk' hQcz hX
  -- the space of `Q_c` and its zero block
  have hQcz' : ∀ A ∈ Q₀.map blkQc, ∀ (i : C2) (j : J2), A (Sum.inr i) (Sum.inr j) = 0 := by
    rintro _ ⟨X, hX, rfl⟩ i j
    exact hQcz X hX i j
  have eQc12 : (Q₀.map blkQc).map (subLin Sum.inl Sum.inr) = Q₀.map blkQc12 := map_subLin_map _ _ _ _ _
  have eQc21 : (Q₀.map blkQc).map (subLin Sum.inr Sum.inl) = Q₀.map blkQc21 := map_subLin_map _ _ _ _ _
  -- step 2: `ncrk Q_Q = n_QQ`
  have hQQn : ncrk (Q₀.map blkQQ) = Fintype.card J1 + Fintype.card J2 := by
    have h1 : ncrk Q₀ ≤ Fintype.card (Cu ⊕ (C1 ⊕ C2)) + ncrk (Q₀.map blkQQ) :=
      ncrk_le_card_add_ncrk_tr Q₀ hS
    have h2 := ncrk_le_card_width (Q₀.map (blkQQ (K := K) (Cu := Cu) (C1 := C1) (C2 := C2) (Rc := Rc)
      (Ru := Ru) (J1 := J1) (J2 := J2)))
    omega
  -- step 3
  have hrQQ1 : 1 ≤ crk (Q₀.map blkQQ) := by
    by_contra h
    have h0 : crk (Q₀.map (blkQQ (K := K) (Cu := Cu) (C1 := C1) (C2 := C2) (Rc := Rc) (Ru := Ru)
      (J1 := J1) (J2 := J2))) = 0 := by omega
    have := ncrk_eq_zero_of_crk_eq_zero h0
    omega
  -- step 4: `r_{R_Q} + r_QQ ≤ k`
  have hRQQ : crk (Q₀.map blkRQ) + crk (Q₀.map blkQQ) ≤
      Fintype.card Cu + (Fintype.card C1 + Fintype.card C2) := by
    obtain ⟨A₁, hA₁, hA₁r⟩ := exists_rank_eq_crk (Q₀.map (blkRQ (K := K) (Cu := Cu) (C1 := C1) (C2 := C2)
      (Rc := Rc) (Ru := Ru) (J1 := J1) (J2 := J2)))
    obtain ⟨X₁, hX₁, rfl⟩ := Submodule.mem_map.mp hA₁
    obtain ⟨A₂, hA₂, hA₂r⟩ := exists_rank_eq_crk (Q₀.map (blkQQ (K := K) (Cu := Cu) (C1 := C1) (C2 := C2)
      (Rc := Rc) (Ru := Ru) (J1 := J1) (J2 := J2)))
    obtain ⟨X₂, hX₂, rfl⟩ := Submodule.mem_map.mp hA₂
    obtain ⟨X, h1, h2⟩ := exists_common_generic (blkRQ ∘ₗ Q₀.subtype) (blkQQ ∘ₗ Q₀.subtype)
      ⟨X₁, hX₁⟩ ⟨X₂, hX₂⟩ hA₁r.ge hA₂r.ge
    have h3 := Matrix.rank_add_rank_le_card_of_mul_eq_zero (hRQ X.1 X.2)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1 h2
    omega
  -- step 5: `a + b > n_QQ`
  have hab' : Fintype.card J1 + Fintype.card J2 < Fintype.card Rc + (Fintype.card C1 + Fintype.card C2) := by
    have hc : IsCompression Q₀ (sumSub (sumSub ⊤ ⊥) ⊤) (sumSub ⊤ (sumSub ⊤ ⊥)) := by
      intro X hX u hu
      rw [mem_sumSub] at hu ⊢
      rw [mem_sumSub] at hu
      obtain ⟨⟨-, hu0⟩, -⟩ := hu
      have hu0' : ∀ c, u (Sum.inl (Sum.inr c)) = 0 := fun c => congrFun ((Submodule.mem_bot K).mp hu0) c
      refine ⟨Submodule.mem_top, ?_⟩
      rw [mem_sumSub]
      refine ⟨Submodule.mem_top, ?_⟩
      rw [Submodule.mem_bot]
      funext r
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hu0', hRz X hX, hS X hX]
    have h := huniq _ _ hc (by
      rw [finrank_sumSub, finrank_top, Module.finrank_fintype_fun_eq_card]
      rw [hcardC]; omega)
    rw [finrank_sumSub, finrank_sumSub, finrank_sumSub, finrank_sumSub, finrank_top, finrank_top,
      finrank_top, finrank_top, finrank_bot, finrank_bot] at h
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h
    omega
  -- step 6: `|C_unc| ≤ crk Q₀,₁₂`
  have hCu : Fintype.card Cu ≤ crk (Q₀.map blkQ012) := by
    have hmem : Emat ∈ Q₀.map (blkQ012 (K := K) (Cu := Cu) (C1 := C1) (C2 := C2) (Rc := Rc) (Ru := Ru)
        (J1 := J1) (J2 := J2)) := by
      rw [← blkQ012_B0 (K := K) (Cu := Cu) (C1 := C1) (C2 := C2) (Rc := Rc) (Ru := Ru) (J1 := J1)
        (J2 := J2)]
      exact Submodule.mem_map_of_mem hB0
    refine le_trans ?_ (rank_le_crk hmem)
    refine card_le_rank_of_submatrix_det_ne_zero _ (fun a : Cu => Sum.inl (Sum.inl a))
      (Sum.inl : Cu → Cu ⊕ (J1 ⊕ J2)) ?_
    have : (Emat (K := K) (C1 := C1) (C2 := C2) (Rc := Rc) (J1 := J1) (J2 := J2)).submatrix
        (fun a : Cu => Sum.inl (Sum.inl a)) (Sum.inl : Cu → Cu ⊕ (J1 ⊕ J2)) = (1 : Matrix Cu Cu K) := by
      ext a b; simp [Emat, Matrix.one_apply]
    rw [this, Matrix.det_one]
    exact one_ne_zero
  -- step 7: `crk Q₀,₁₂ ≤ |C_unc| + r_QQ`
  have hσ : crk (Q₀.map blkQ012) ≤ Fintype.card Cu + crk (Q₀.map blkQQ) := by
    refine crk_le_of_forall ?_
    rintro _ ⟨X, hX, rfl⟩
    refine (rank_le_card_add_rank_inr _).trans ?_
    set P : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (C1 ⊕ C2)) K :=
      Matrix.of fun i c => if i = Sum.inl c then (1 : K) else 0 with hP
    have hfac : (blkQ012 X).submatrix id Sum.inr = P * blkQQ X := by
      ext i j
      rcases i with c | r
      · simp [hP, Matrix.mul_apply]
      · simp [hP, Matrix.mul_apply, hS X hX]
    rw [hfac]
    have := (Matrix.rank_mul_le_right P (blkQQ X)).trans
      (rank_le_crk (Submodule.mem_map_of_mem (f := blkQQ) hX))
    omega
  -- step 8
  have hQc_le : crk (Q₀.map blkQc) ≤ Fintype.card C1 + Fintype.card C2 := by
    refine crk_le_of_forall fun A _ => (Matrix.rank_le_card_height A).trans (by simp [Fintype.card_sum])
  have hQc_σ : crk (Q₀.map blkQc) + Fintype.card Cu ≤ crk (Q₀.map blkQ012) := by
    obtain ⟨A, hA, hAr⟩ := exists_rank_eq_crk (Q₀.map (blkQc (K := K) (Cu := Cu) (C1 := C1) (C2 := C2)
      (Rc := Rc) (Ru := Ru) (J1 := J1) (J2 := J2)))
    obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.mp hA
    have := (hpt X hX).1
    omega
  have hQc12_21 : crk (Q₀.map blkQc12) + crk (Q₀.map blkQc21) ≤ crk (Q₀.map blkQc) := by
    obtain ⟨A₁, hA₁, hA₁r⟩ := exists_rank_eq_crk (Q₀.map (blkQc12 (K := K) (Cu := Cu) (C1 := C1)
      (C2 := C2) (Rc := Rc) (Ru := Ru) (J1 := J1) (J2 := J2)))
    obtain ⟨X₁, hX₁, rfl⟩ := Submodule.mem_map.mp hA₁
    obtain ⟨A₂, hA₂, hA₂r⟩ := exists_rank_eq_crk (Q₀.map (blkQc21 (K := K) (Cu := Cu) (C1 := C1)
      (C2 := C2) (Rc := Rc) (Ru := Ru) (J1 := J1) (J2 := J2)))
    obtain ⟨X₂, hX₂, rfl⟩ := Submodule.mem_map.mp hA₂
    obtain ⟨X, h1, h2⟩ := exists_common_generic (blkQc12 ∘ₗ Q₀.subtype) (blkQc21 ∘ₗ Q₀.subtype)
      ⟨X₁, hX₁⟩ ⟨X₂, hX₂⟩ hA₁r.ge hA₂r.ge
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1 h2
    have hblk : (blkQc X.1).submatrix (Equiv.refl _) (Equiv.sumComm J2 J1) =
        Matrix.fromBlocks (blkQc12 X.1) ((blkQc X.1).submatrix Sum.inl Sum.inl) 0 (blkQc21 X.1) := by
      ext i j
      rcases i with c | c <;> rcases j with j | j
      · rfl
      · rfl
      · simp [hQcz X.1 X.2]
      · rfl
    have h3 := rank_add_rank_le_block (blkQc12 X.1) ((blkQc X.1).submatrix Sum.inl Sum.inl) (blkQc21 X.1)
    rw [← hblk, Matrix.rank_submatrix] at h3
    have h4 := rank_le_crk (Submodule.mem_map_of_mem (f := blkQc (K := K) (Cu := Cu) (C1 := C1)
      (C2 := C2) (Rc := Rc) (Ru := Ru) (J1 := J1) (J2 := J2)) X.2)
    omega
  -- step 9
  have hn12 : ncrk (Q₀.map blkQc12) = Fintype.card C1 := by
    have h1 := ncrk_le_card_add_ncrk_tr (Q₀.map blkQc) hQcz'
    rw [eQc12] at h1
    have h2 := ncrk_le_card_height (Q₀.map (blkQc12 (K := K) (Cu := Cu) (C1 := C1) (C2 := C2) (Rc := Rc)
      (Ru := Ru) (J1 := J1) (J2 := J2)))
    omega
  have hn21 : ncrk (Q₀.map blkQc21) = Fintype.card J1 := by
    have h1 := ncrk_le_card_add_ncrk_bl (Q₀.map blkQc) hQcz'
    rw [eQc21] at h1
    have h2 := ncrk_le_card_width (Q₀.map (blkQc21 (K := K) (Cu := Cu) (C1 := C1) (C2 := C2) (Rc := Rc)
      (Ru := Ru) (J1 := J1) (J2 := J2)))
    omega
  -- step 13: `crk B̂' + r_QQ ≤ crk Q₀,₁₂ + c₂₁'`
  have hBh : crk (Q₀.map blkBhat) + crk (Q₀.map blkQQ) ≤ crk (Q₀.map blkQ012) + crk (Q₀.map blkQc21) := by
    obtain ⟨A₀, hA₀, hA₀r⟩ := exists_rank_eq_crk (Q₀.map (blkQQ (K := K) (Cu := Cu) (C1 := C1) (C2 := C2)
      (Rc := Rc) (Ru := Ru) (J1 := J1) (J2 := J2)))
    obtain ⟨X₀, hX₀, rfl⟩ := Submodule.mem_map.mp hA₀
    have hpt0 := (hpt X₀ hX₀).2
    have hc21 : ∀ X ∈ Q₀, (blkQc21 X).rank ≤ crk (Q₀.map blkQc21) := fun X hX =>
      rank_le_crk (Submodule.mem_map_of_mem hX)
    have hgen := rank_le_of_generic (blkBhat ∘ₗ Q₀.subtype) (blkQQ ∘ₗ Q₀.subtype)
      (j := crk (Q₀.map blkQ012) + crk (Q₀.map blkQc21) - crk (Q₀.map blkQQ)) ⟨X₀, hX₀⟩ hA₀r.ge
      (by
        intro X hX
        simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hX ⊢
        have := (hpt X.1 X.2).2
        have := hc21 X.1 X.2
        omega)
    have hcrkB : crk (Q₀.map blkBhat) ≤
        crk (Q₀.map blkQ012) + crk (Q₀.map blkQc21) - crk (Q₀.map blkQQ) := by
      refine crk_le_of_forall ?_
      rintro _ ⟨X, hX, rfl⟩
      exact hgen ⟨X, hX⟩
    have := hc21 X₀ hX₀
    omega
  refine ⟨⟨?_, by omega, by omega, by omega⟩, ⟨by omega, hCu, by omega, by omega, by omega, hQc_le, hn12,
    hn21⟩, ⟨by omega, by omega, ?_⟩⟩
  · -- `r₀ > q₀`
    have h := huniq ⊤ ⊤ (fun _ _ _ _ => Submodule.mem_top) (by
      rw [finrank_top, Module.finrank_fintype_fun_eq_card]
      simp only [Fintype.card_sum]
      omega)
    rw [finrank_top, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Nat.sub_self, add_zero] at h
    exact h
  · -- (2): the compression
    intro hpos
    obtain ⟨U'', Y'', hc'', hs''⟩ := exists_compression_eq_ncrk (Q₀.map (blkBhat (K := K) (Cu := Cu)
      (C1 := C1) (C2 := C2) (Rc := Rc) (Ru := Ru) (J1 := J1) (J2 := J2)))
    set U := (sumSub U'' ⊤).map (iotaU (K := K) (Cu := Cu) (C1 := C1) (C2 := C2) (J1 := J1) (J2 := J2))
      with hU
    set Y := (sumSub (⊤ : Submodule K (Cu ⊕ C1 → K)) Y'').map (iotaY (K := K) (Cu := Cu) (C1 := C1)
      (C2 := C2) (Rc := Rc) (Ru := Ru)) with hY
    have hcomp : IsCompression Q₀ U Y := by
      rintro X hX _ ⟨v, hv, rfl⟩
      have hv' : v ∈ sumSub U'' ⊤ := hv
      rw [mem_sumSub] at hv'
      obtain ⟨hv1, -⟩ := hv'
      have hB : blkBhat X *ᵥ (v ∘ Sum.inl) ∈ Y'' := hc'' _ (Submodule.mem_map_of_mem hX) _ hv1
      refine ⟨Sum.elim (fun p => (X *ᵥ iotaU v) (Sum.elim (fun a => Sum.inl (Sum.inl a))
        (fun c => Sum.inl (Sum.inr (Sum.inl c))) p)) (blkBhat X *ᵥ (v ∘ Sum.inl)), ?_, ?_⟩
      · exact (mem_sumSub).mpr ⟨Submodule.mem_top, hB⟩
      · funext row
        rcases row with (a | (c | c)) | (r | r)
        · rfl
        · rfl
        · simp [iotaY, iotaU, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hQcz X hX]
        · simp [iotaY, iotaU, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hS X hX]
        · simp [iotaY, iotaU, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hS X hX, hRz X hX]
    have hfY : finrank K Y = (Fintype.card Cu + Fintype.card C1) + finrank K Y'' := by
      rw [hY, ← (Submodule.equivMapOfInjective _ iotaY_injective _).finrank_eq, finrank_sumSub,
        finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
    have hfU : finrank K U = finrank K U'' + Fintype.card J2 := by
      rw [hU, ← (Submodule.equivMapOfInjective _ iotaU_injective _).finrank_eq, finrank_sumSub,
        finrank_top, Module.finrank_fintype_fun_eq_card]
    have hU'' : finrank K U'' ≤ Fintype.card Cu + Fintype.card J1 := by
      have := Submodule.finrank_le U''
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at this
    simp only [Fintype.card_sum] at hs''
    have hcardMC : Fintype.card ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) =
        Fintype.card Cu + (Fintype.card C1 + Fintype.card C2) + (Fintype.card J1 + Fintype.card J2) := by
      simp [Fintype.card_sum]
    have hsize : finrank K Y + (Fintype.card ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) - finrank K U) ≤
        Fintype.card Cu + (Fintype.card C1 + Fintype.card C2) + Fintype.card C1 +
          ncrk (Q₀.map blkBhat) := by
      rw [hfY, hfU, hcardMC]
      omega
    have hY1 : Fintype.card Cu + Fintype.card C1 ≤ finrank K Y := by omega
    have := huniq U Y hcomp (by omega)
    exact ⟨⟨U, Y, hcomp, hY1, by omega⟩, by omega⟩

end PaperVII
