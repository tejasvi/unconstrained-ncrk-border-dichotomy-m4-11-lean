/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4D

/-!
# Rank-4 rigidity, part 5: the six-column case (`main.tex` line 414)

* `six_col_dQ`: in the abstract normalised setting, `d_R ≤ 2`. If `d_R ≥ 3`, either `ncrk R ≥ 3`
  (`six_caseA`), or a minimal compression of `R` of size 2 is of Type `(2, 0)` (impossible since
  `d_R ≥ 3`), Type `(1, 1)` (`six_caseB3`) or Type `(0, 2)` (`six_caseB2`).
* `six_normal_dQ`: a normalised space (`diag(I_4, 0) ∈ L`, `crk L ≤ 4`, two further columns,
  `ncrk L ≥ 6`) has `d_L ≤ 4 + d_R ≤ 6`.
* `rig_six`: **every `Q ⊆ Mat_{c × 6}` with `crk Q = 4` and `ncrk Q = 6` has `d_Q = 6`** (the first half of
  the proof of Theorem 1.2(1)).
-/

open scoped BigOperators Matrix
open Module TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K]

/-- `B ↦ P(B)`, the top-left `r × r` block. -/
def blkP {r : ℕ} {m' n' : Type*} : Matrix (Fin r ⊕ m') (Fin r ⊕ n') K →ₗ[K] Matrix (Fin r) (Fin r) K where
  toFun B := B.toBlocks₁₁
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

section Six

variable [Infinite K] {P : Type*} [AddCommGroup P] [Module K P] {ι m' n' : Type} [Fintype ι]
  [Fintype m'] [Fintype n'] [DecidableEq ι] [DecidableEq m'] [DecidableEq n']

/-- In the normalised six-column setting, `d_R ≤ 2`. -/
theorem six_col_dQ (pf : P →ₗ[K] Matrix ι ι K) (qf : P →ₗ[K] Matrix ι n' K)
    (rf : P →ₗ[K] Matrix m' ι K) (hι : Fintype.card ι = 4) (hn' : Fintype.card n' = 2)
    (hRQ : ∀ X, rf X * qf X = 0) (hRPQ : ∀ X, rf X * pf X * qf X = 0)
    (hQc : crk (LinearMap.range qf) = 2) (hRc : crk (LinearMap.range rf) = 2)
    (hRn2 : 2 ≤ ncrk (LinearMap.range rf))
    (hN : ∀ (U : Submodule K (ι ⊕ n' → K)) (Y : Submodule K (ι ⊕ m' → K)),
      (∀ X, ∀ u ∈ U, Matrix.fromBlocks (pf X) (qf X) (rf X) 0 *ᵥ u ∈ Y) →
        6 ≤ finrank K Y + (Fintype.card (ι ⊕ n') - finrank K U)) :
    dQ (LinearMap.range rf) ≤ 2 := by
  classical
  by_contra hd
  rw [not_le] at hd
  by_cases hn3 : 3 ≤ ncrk (LinearMap.range rf)
  · exact six_caseA pf qf rf hι hn' hRQ hRPQ hQc hRc hn3 hN
  obtain ⟨U₁, Y₁, hc, hsize⟩ := exists_compression_eq_ncrk (LinearMap.range rf)
  rw [hι] at hsize
  have hU₁le : finrank K U₁ ≤ 4 := (Submodule.finrank_le U₁).trans_eq
    (by rw [Module.finrank_fintype_fun_eq_card, hι])
  rcases (by omega : finrank K Y₁ = 2 ∨ finrank K Y₁ = 1 ∨ finrank K Y₁ = 0) with h2 | h1 | h0
  · -- Type `(2, 0)`: all images lie in `Y₁`
    have hU : U₁ = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fintype_fun_eq_card, hι]; omega)
    have hle : imgSpan (LinearMap.range rf) ≤ Y₁ := by
      show (⨆ A ∈ LinearMap.range rf, LinearMap.range A.mulVecLin) ≤ _
      refine iSup₂_le fun A hA => ?_
      rintro _ ⟨x, rfl⟩
      exact hc A hA x (by rw [hU]; exact Submodule.mem_top)
    have := Submodule.finrank_mono hle
    unfold dQ at hd
    omega
  · -- Type `(1, 1)`
    exact six_caseB3 pf qf rf hι hn' hRQ hRPQ hQc hN (by omega) U₁ Y₁ (by omega) h1
      (fun X u hu => hc _ ⟨X, rfl⟩ u hu)
  · -- Type `(0, 2)`
    have hY : Y₁ = ⊥ := Submodule.finrank_eq_zero.mp h0
    exact six_caseB2 pf qf rf hι hn' hRQ hRPQ hQc hRc hN U₁ (by omega)
      (fun X z hz => by have := hc _ ⟨X, rfl⟩ z hz; rwa [hY, Submodule.mem_bot] at this)

end Six

section Normal

variable [Infinite K] {r : ℕ} {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m']
  [DecidableEq n']

/-- A normalised space with `r = 4`, two further columns and `ncrk ≥ 6` has `d ≤ 6`. -/
theorem six_normal_dQ (hr : r = 4) (hn' : Fintype.card n' = 2)
    {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)} (hA : Matrix.fromBlocks 1 0 0 0 ∈ L)
    (hcrk : crk L ≤ r) (hn : 6 ≤ ncrk L) : dQ L ≤ 6 := by
  classical
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA hcrk hB).1
  have hQn := ncrk_le_add_ncrk_blkQ hS
  have hRn := ncrk_le_add_ncrk_blkR hS
  have hsum := crk_blkQ_add_crk_blkR hA hcrk
  have hQle : ncrk (L.map blkQ) ≤ 2 := (ncrk_le_card_width _).trans_eq hn'
  have hQc2 : crk (L.map blkQ) ≤ 2 := crk_le_of_forall fun A _ =>
    (Matrix.rank_le_card_width A).trans_eq hn'
  have hQc : crk (L.map blkQ) = 2 := by
    refine le_antisymm hQc2 ?_
    by_contra h
    have := ncrk_le_one_of_crk_le_one (L.map blkQ) (by omega)
    omega
  have hRc : crk (L.map blkR) = 2 := by
    refine le_antisymm (by omega) ?_
    by_contra h
    have := ncrk_le_one_of_crk_le_one (L.map blkR) (by omega)
    omega
  have hdR : dQ (L.map blkR) ≤ 2 := by
    have key := six_col_dQ (blkP ∘ₗ L.subtype) (blkQ ∘ₗ L.subtype) (blkR ∘ₗ L.subtype)
      (by rw [Fintype.card_fin, hr]) hn' (fun X => (block_core hA hcrk X.2).2)
      (fun X => block_core_RPQ hA hcrk X.2)
      (by rw [range_blk_comp]; exact hQc) (by rw [range_blk_comp]; exact hRc)
      (by rw [range_blk_comp]; omega) (by
        intro U Y hUY
        have hc : IsCompression L U Y := by
          intro B hB u hu
          have := hUY ⟨B, hB⟩ u hu
          have hB' : Matrix.fromBlocks (blkP B) (blkQ B) (blkR B) 0 = B := by
            rw [← hS B hB]; exact Matrix.fromBlocks_toBlocks B
          simpa [hB'] using this
        have := ncrk_le_of_compression hc
        omega)
    rwa [range_blk_comp] at key
  have := dQ_le_normal hS
  omega

end Normal

/-- **Rank-4 rigidity, six columns** (`main.tex` line 414): every matrix space `Q ⊆ Mat_{c × 6}` over an
infinite field with `crk Q = 4` and `ncrk Q = 6` has `d_Q = 6`. -/
theorem rig_six [Infinite K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (hn : Fintype.card n = 6) (Q : Submodule K (Matrix m n K)) (hc : crk Q = 4) (hnc : ncrk Q = 6) :
    dQ Q = 6 := by
  classical
  refine le_antisymm ?_ (hnc ▸ ncrk_le_dQ Q)
  obtain ⟨A, hAL, hAr⟩ := exists_rank_eq_crk Q
  obtain ⟨P, P', R, R', hP, hP2, hR, hR2, hPAR⟩ := exists_normal_form A
  have hcardn : Fintype.card (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) = Fintype.card n := by
    have := A.rank_le_card_width
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hr4 : A.rank = 4 := hAr.trans hc
  rw [← dQ_transport hP hR Q]
  refine six_normal_dQ hr4 (by rw [Fintype.card_fin, hn, hr4]) (mem_transport.mpr ⟨A, hAL, hPAR⟩)
    ((crk_transport hP hR Q).trans hAr.symm).le ?_
  rw [ncrk_transport hP hP2 hR hR2 hcardn Q, hnc]

end PaperIV
