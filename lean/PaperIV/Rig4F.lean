/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4E

/-!
# Rank-4 rigidity, part 6: the general case (`main.tex` lines 422–430)

`rig_col`: **every `Q` with `crk Q = 4` and `ncrk Q = 6` has `d_Q ≤ 6`.** Take a minimal compression
`(U, Y)` of `Q`, with `p = dim Y` and `q = codim U`, `p + q = 6`.
* `Q₁₂(X) = X|_U : U → Y` satisfies `ncrk Q₁₂ ≥ p`.
* `Q₂₁(X) = X|_C mod Y` (`C` a complement of `U`) satisfies `ncrk Q₂₁ ≥ q`.
* `crk Q₁₂ + crk Q₂₁ ≤ 4` (the block-triangular rank inequality at a common generic point).
* `d_Q ≤ p + d_{Q₂₁}`.
With `M(1) = 1`, `M(2) = 3`, `M(3) = 4` (from `ncrk ≤ f(crk)`), only these cases survive:
* `(6, 0)`: then `d_Q ≤ 6`;
* `(3, 3)`: `Q₂₁` has `crk 2` and `ncrk 3`, so `d_{Q₂₁} ≤ 3` (`dQ_le_three`);
* `(0, 6)`: `Q₂₁` is a six-column space with `crk 4` and `ncrk 6`, so `rig_six` applies.
-/

open scoped BigOperators Matrix
open Module TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K]

lemma card_le_rank_of_submatrix_det_ne_zero {m n ι : Type*} [Fintype n] [Fintype ι]
    [DecidableEq ι] (A : Matrix m n K) (f : ι → m) (g : ι → n) (h : (A.submatrix f g).det ≠ 0) :
    Fintype.card ι ≤ A.rank := by
  have h1 := Matrix.rank_of_det_ne_zero h
  rw [← h1]
  exact Matrix.rank_submatrix_le _ _ _

/-- `rank [[A, B], [0, D]] ≥ rank A + rank D`. -/
lemma rank_add_rank_le_block {p₁ p₂ c₁ c₂ : Type*} [Fintype p₁] [Fintype p₂] [Fintype c₁]
    [Fintype c₂] [DecidableEq p₁] [DecidableEq p₂] [DecidableEq c₁] [DecidableEq c₂]
    (A : Matrix p₁ c₁ K) (B : Matrix p₁ c₂ K) (D : Matrix p₂ c₂ K) :
    A.rank + D.rank ≤ (Matrix.fromBlocks A B 0 D).rank := by
  classical
  obtain ⟨I, J, hIJ⟩ := exists_submatrix_det_ne_zero A
  obtain ⟨I', J', hIJ'⟩ := exists_submatrix_det_ne_zero D
  have hsub : (Matrix.fromBlocks A B 0 D).submatrix (Sum.map I I') (Sum.map J J') =
      Matrix.fromBlocks (A.submatrix I J) (B.submatrix I J') 0 (D.submatrix I' J') := by
    ext (i | i) (j | j) <;> rfl
  have hdet : ((Matrix.fromBlocks A B 0 D).submatrix (Sum.map I I') (Sum.map J J')).det ≠ 0 := by
    rw [hsub, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hIJ hIJ'
  have := card_le_rank_of_submatrix_det_ne_zero _ _ _ hdet
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
  exact this

lemma fpc_two : fpc 2 = 3 := by
  rw [fpc_of_pos (by norm_num)]
  norm_num [fpc_one]

/-- `M(0) = 0`, `M(1) = 1`, `M(2) = 3`, `M(3) = 4`, read as lower bounds for `crk` in terms of `ncrk`. -/
lemma crk_ge_of_ncrk [Infinite K] {p q : Type*} [Fintype p] [Fintype q]
    (M : Submodule K (Matrix p q K)) :
    (1 ≤ ncrk M → 1 ≤ crk M) ∧ (2 ≤ ncrk M → 2 ≤ crk M) ∧ (4 ≤ ncrk M → 3 ≤ crk M) ∧
      (5 ≤ ncrk M → 4 ≤ crk M) := by
  have h := ncrk_le_fpc M
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h4 => ?_, fun h5 => ?_⟩
  · by_contra hc
    rw [ncrk_eq_zero_of_crk_eq_zero (by omega)] at h1
    omega
  · by_contra hc
    have := ncrk_le_one_of_crk_le_one M (by omega)
    omega
  · by_contra hc
    have := fpc_mono (show crk M ≤ 2 by omega)
    rw [fpc_two] at this
    omega
  · by_contra hc
    have := fpc_mono (show crk M ≤ 3 by omega)
    rw [fpc_three] at this
    omega

/-- **Rank-4 rigidity, column half** (`main.tex` lines 413–430): over an infinite field, every matrix
space with `crk Q = 4` and `ncrk Q = 6` has `d_Q ≤ 6`. -/
theorem rig_col [Infinite K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Q : Submodule K (Matrix m n K)) (hc : crk Q = 4) (hnc : ncrk Q = 6) : dQ Q ≤ 6 := by
  classical
  obtain ⟨U, Y, hcomp, hsize⟩ := exists_compression_eq_ncrk Q
  rw [hnc] at hsize
  -- a complement `C = range GC` of `U`
  obtain ⟨c, GC, PmC, hcN, hGCk, -, hGCN, hPmC⟩ := exists_compl_mat (le_top : U ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hcN
  have hPmC' : ∀ v, v - GC *ᵥ (PmC *ᵥ v) ∈ U := fun v => hPmC v Submodule.mem_top
  -- `PmY` killing `Y`
  obtain ⟨cY, GY, PmY, -, hGYk, -, hGYN, hPmY⟩ := exists_compl_mat (le_top : Y ≤ ⊤)
  have hPmY' : ∀ w, w - GY *ᵥ (PmY *ᵥ w) ∈ Y := fun w => hPmY w Submodule.mem_top
  have hYkill := pm_kill hGYk hGYN hPmY'
  obtain ⟨EU, hEUr, hEUk⟩ := exists_basisMat U
  obtain ⟨EY, hEYr, hEYk⟩ := exists_basisMat Y
  obtain ⟨LY, hLY⟩ := exists_leftInv_mat hEYk
  have hXU : ∀ X ∈ Q, ∀ c', (X * EU) *ᵥ c' ∈ Y := fun X hX c' => by
    rw [← Matrix.mulVec_mulVec]; exact hcomp X hX _ (hEUr.le ⟨c', rfl⟩)
  have hfacY : ∀ X ∈ Q, EY * (LY * (X * EU)) = X * EU := by
    intro X hX
    have hr : LinearMap.range (X * EU).mulVecLin ≤ LinearMap.range EY.mulVecLin := by
      rw [hEYr]; rintro _ ⟨y, rfl⟩; exact hXU X hX y
    obtain ⟨M', hM'⟩ := exists_mul_eq_of_range_le hr
    rw [← hM', ← Matrix.mul_assoc LY EY M', hLY, Matrix.one_mul]
  set q12 : Q →ₗ[K] Matrix (Fin (finrank K Y)) (Fin (finrank K U)) K :=
    mulLeftLin LY ∘ₗ mulRightLin EU ∘ₗ Q.subtype with hq12
  set q21 : Q →ₗ[K] Matrix (Fin cY) (Fin c) K := mulLeftLin PmY ∘ₗ mulRightLin GC ∘ₗ Q.subtype
    with hq21
  have hq12_apply : ∀ X : Q, q12 X = LY * ((X : Matrix m n K) * EU) := fun X => rfl
  have hq21_apply : ∀ X : Q, q21 X = PmY * ((X : Matrix m n K) * GC) := fun X => rfl
  have hdU : finrank K U ≤ Fintype.card n := (Submodule.finrank_le U).trans_eq
    (Module.finrank_fintype_fun_eq_card K)
  -- (i) `ncrk Q ≤ ncrk Q₁₂ + q`
  have h12 : ncrk Q ≤ ncrk (LinearMap.range q12) + c := by
    obtain ⟨U', Y', hc', hs'⟩ := exists_compression_eq_ncrk (LinearMap.range q12)
    have hcQ : IsCompression Q (U'.map EU.mulVecLin) (Y'.map EY.mulVecLin) := by
      intro X hX u hu
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hu
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hfacY X hX, ← Matrix.mulVec_mulVec]
      exact Submodule.mem_map_of_mem (hc' _ ⟨⟨X, hX⟩, rfl⟩ u' hu')
    have h1 := ncrk_le_of_compression hcQ
    have h2 := Submodule.finrank_map_le EY.mulVecLin Y'
    have h3 : finrank K ↥(U'.map EU.mulVecLin) = finrank K U' :=
      (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hEUk) U').finrank_eq.symm
    have h4 : finrank K U' ≤ finrank K U := (Submodule.finrank_le U').trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    rw [Fintype.card_fin] at hs'
    omega
  -- (ii) `ncrk Q ≤ p + ncrk Q₂₁`
  have h21 : ncrk Q ≤ finrank K Y + ncrk (LinearMap.range q21) := by
    obtain ⟨U'', Y'', hc'', hs''⟩ := exists_compression_eq_ncrk (LinearMap.range q21)
    have hcQ : IsCompression Q (U ⊔ U''.map GC.mulVecLin) (Y''.map GY.mulVecLin ⊔ Y) := by
      intro X hX v hv
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨u'', hu'', rfl⟩ := Submodule.mem_map.mp hy
      rw [Matrix.mulVecLin_apply]
      set w := X *ᵥ (GC *ᵥ u'') with hw
      have hPw : PmY *ᵥ w ∈ Y'' := by
        have := hc'' _ ⟨⟨X, hX⟩, rfl⟩ u'' hu''
        rwa [hq21_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
      rw [Matrix.mulVec_add]
      refine Submodule.mem_sup.mpr ⟨GY *ᵥ (PmY *ᵥ w), Submodule.mem_map_of_mem hPw,
        X *ᵥ u + (w - GY *ᵥ (PmY *ᵥ w)), Y.add_mem (hcomp X hX u hu) (hPmY' w), by abel⟩
    have h1 := ncrk_le_of_compression hcQ
    have hinf : U ⊓ U''.map GC.mulVecLin = ⊥ := by
      rw [inf_comm]
      exact eq_bot_iff.mpr (le_trans (inf_le_inf_right U LinearMap.map_le_range) hGCN.le)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq U (U''.map GC.mulVecLin)
    rw [hinf, finrank_bot, add_zero,
      ← (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hGCk) U'').finrank_eq] at h2
    have h3 := Submodule.finrank_add_le_finrank_add_finrank (Y''.map GY.mulVecLin) Y
    have h4 := Submodule.finrank_map_le GY.mulVecLin Y''
    have h5 : finrank K U'' ≤ c := (Submodule.finrank_le U'').trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    rw [Fintype.card_fin] at hs''
    omega
  -- (iii) `crk Q₁₂ + crk Q₂₁ ≤ 4`
  have hcsum : crk (LinearMap.range q12) + crk (LinearMap.range q21) ≤ 4 := by
    obtain ⟨A1, ⟨X1, rfl⟩, hX1⟩ := exists_rank_eq_crk (LinearMap.range q12)
    obtain ⟨A2, ⟨X2, rfl⟩, hX2⟩ := exists_rank_eq_crk (LinearMap.range q21)
    obtain ⟨X0, h01, h02⟩ := exists_common_generic q12 q21 X1 X2 le_rfl le_rfl
    have hblock : (q12 X0).rank + (q21 X0).rank ≤ (X0 : Matrix m n K).rank := by
      have hzero : PmY * ((X0 : Matrix m n K) * EU) = 0 := eq_zero_of_mulVec_eq_zero fun c' => by
        rw [← Matrix.mulVec_mulVec]; exact hYkill _ (hXU _ X0.2 c')
      have hM : Matrix.fromRows LY PmY * (X0 : Matrix m n K) * Matrix.fromCols EU GC =
          Matrix.fromBlocks (q12 X0) (LY * ((X0 : Matrix m n K) * GC)) 0 (q21 X0) := by
        rw [Matrix.mul_assoc, Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols, hq12_apply,
          hq21_apply, hzero]
      have h1 := rank_add_rank_le_block (q12 X0) (LY * ((X0 : Matrix m n K) * GC)) (q21 X0)
      rw [← hM] at h1
      exact h1.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
    have h3 := rank_le_crk X0.2
    omega
  -- `d_Q ≤ p + d_{Q₂₁}`
  have hdQ : dQ Q ≤ finrank K Y + dQ (LinearMap.range q21) := by
    have hle : imgSpan Q ≤ Y ⊔ (imgSpan (LinearMap.range q21)).map GY.mulVecLin := by
      show (⨆ A ∈ Q, LinearMap.range A.mulVecLin) ≤ _
      refine iSup₂_le fun X hX => ?_
      rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply]
      set w := X *ᵥ (GC *ᵥ (PmC *ᵥ x)) with hw
      have hPw : PmY *ᵥ w ∈ imgSpan (LinearMap.range q21) := by
        have := mulVec_mem_imgSpan (L := LinearMap.range q21) (A := q21 ⟨X, hX⟩) ⟨⟨X, hX⟩, rfl⟩
          (PmC *ᵥ x)
        rwa [hq21_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
      have hx : X *ᵥ x = (X *ᵥ (x - GC *ᵥ (PmC *ᵥ x)) + (w - GY *ᵥ (PmY *ᵥ w))) +
          GY *ᵥ (PmY *ᵥ w) := by
        rw [hw, Matrix.mulVec_sub]; abel
      rw [hx]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Y.add_mem (hcomp X hX _ (hPmC' x))
        (hPmY' w))) (Submodule.mem_sup_right (Submodule.mem_map_of_mem hPw))
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_le_finrank_add_finrank Y
      ((imgSpan (LinearMap.range q21)).map GY.mulVecLin)
    have h3 := Submodule.finrank_map_le GY.mulVecLin (imgSpan (LinearMap.range q21))
    unfold dQ
    omega
  -- the case analysis on `p = dim Y`
  obtain ⟨a1, a2, a4, a5⟩ := crk_ge_of_ncrk (LinearMap.range q12)
  obtain ⟨b1, b2, b4, b5⟩ := crk_ge_of_ncrk (LinearMap.range q21)
  have hp6 : finrank K Y + c = 6 := by omega
  have hYle : finrank K Y ≤ 6 := by omega
  rcases (by omega : finrank K Y = 6 ∨ finrank K Y = 3 ∨ finrank K Y = 0 ∨
      finrank K Y = 1 ∨ finrank K Y = 2 ∨ finrank K Y = 4 ∨ finrank K Y = 5)
    with h6 | h3 | h0 | h1 | h2 | h4 | h5
  · -- `(6, 0)`: `U` is everything, so all images lie in `Y`
    have hU : U = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fintype_fun_eq_card]; omega)
    have hle : imgSpan Q ≤ Y := by
      show (⨆ A ∈ Q, LinearMap.range A.mulVecLin) ≤ _
      refine iSup₂_le fun X hX => ?_
      rintro _ ⟨x, rfl⟩
      exact hcomp X hX x (by rw [hU]; exact Submodule.mem_top)
    have := Submodule.finrank_mono hle
    unfold dQ
    omega
  · -- `(3, 3)`
    have hd3 := dQ_le_three (LinearMap.range q21) (by omega) (by omega)
    omega
  · -- `(0, 6)`
    have hn6 : ncrk (LinearMap.range q21) = 6 := le_antisymm
      ((ncrk_le_card_width _).trans_eq (by rw [Fintype.card_fin]; omega)) (by omega)
    have hc4 : crk (LinearMap.range q21) = 4 := le_antisymm (by omega) (b5 (by omega))
    have hd6 := rig_six (by rw [Fintype.card_fin]; omega) (LinearMap.range q21) hc4 hn6
    omega
  all_goals omega

end PaperIV
