/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.Reduction

/-!
# The `q = 9` core of the proof of Theorem 1.2(1), and `M(12) ≤ 20`, `M(13) ≤ 21` from `M(5) ≤ 7`

`core9_of_base5 : Base5 K → Core9 K` (so `Core9` is not an extra assumption), and the proof of Theorem 1.2(1) holds given
only `M(5) ≤ 7`.

The proof replaces the source's Schur-complement analysis (Lemma 3.1(2)) and its `Alt₃`/degree arguments (the
cases `r_{Q_Q} = 2, 3`) by one device (`restr_bound`): for a column subspace `W`, the family `L|_W` has `crk ≤ max_X dim X(W)`, its
compressions lift to `L` with an extra `codim W`, and `(W, span ⋃ X(W))` is a compression of `L`. Applied to a
compression `(W, Z)` of `L`, (H3) bounds `max_X dim X(W)` by `(dim Z + 1)/2`, and then `M(0..5)` or rank-4 rigidity
give a compression contradicting (H1) or (H2). In the normal form (identity block `6`, `Q'` of size `6 × 3`, `R'`):
* `crk Q' = 3` (the paper's case `r_{Q_Q} = 3`): `crk R' = 3`, `ncrk R' = 4`; for a minimal `(y₁, c₁)`-compression `(U₁, Y₁)` of `R'`, take
  `W = U₁ ⊕ K³`, `Z = K⁶ ⊕ Y₁`. The five shapes `(4, 0)`, `(3, 1)`, `(2, 2)`, `(1, 3)`, `(0, 4)` all contradict.
* `crk Q' = 2` (the paper's case `r_{Q_Q} = 2`): `V = span ⋃ im Q'(X)` is `3`-dimensional and `R'|_V` has `crk ≤ 1`. Either `R'(V)` lies in a
  line `ℓ` (take `W = V ⊕ K³`, `Z = K⁶ ⊕ ℓ`), or `R'` kills a plane of `V` (take `W` = plane `⊕ K³`, `Z = K⁶`).
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

variable {K : Type*} [Field K]

/-- **Restriction to a column subspace.** For `W ⊆ K^n`, the family `F = {X E_W : X ∈ L}` satisfies
`ncrk L ≤ codim W + ncrk F`, `crk F ≤ j` whenever every `dim X(W) ≤ j`, and `(W, span ⋃ X(W))` is a compression of
`L` with `dim = d_F`. -/
theorem restr_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (L : Submodule K (Matrix m n K)) (W : Submodule K (n → K)) :
    ∃ (w : ℕ) (F : Submodule K (Matrix m (Fin w) K)),
      ncrk L ≤ (Fintype.card n - finrank K W) + ncrk F ∧
      (∀ j, (∀ X ∈ L, finrank K (W.map X.mulVecLin) ≤ j) → crk F ≤ j) ∧
      ∃ Y : Submodule K (m → K), IsCompression L W Y ∧ finrank K Y = dQ F := by
  classical
  obtain ⟨EW, hEWr, hEWk⟩ := exists_basisMat W
  refine ⟨finrank K W, L.map (mulRightLin EW), ?_, ?_, imgSpan (L.map (mulRightLin EW)), ?_, rfl⟩
  · have h := ncrk_le_colRestrict L.subtype EW hEWk
    rwa [Submodule.range_subtype, LinearMap.range_comp, Submodule.range_subtype] at h
  · intro j hj
    refine crk_le_of_forall ?_
    rintro _ ⟨X, hX, rfl⟩
    rw [mulRightLin_apply, ← finrank_map_eq_rank X EW hEWr]
    exact hj X hX
  · intro X hX u hu
    obtain ⟨c, rfl⟩ := hEWr.ge hu
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    exact mulVec_mem_imgSpan (Submodule.mem_map_of_mem (f := mulRightLin EW) hX) c

/-- **`Core9` from `M(5) ≤ 7`.** -/
theorem core9_of_base5 [Infinite K] (h5 : Base5 K) : Core9 K := by
  intro r b m' _ _ L hr hb hA hcrk H1 H2 H3
  classical
  subst hr hb
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA hcrk hB).1
  have hcard : Fintype.card (Fin 6 ⊕ Fin 3) = 9 := by simp
  have hn : 9 ≤ ncrk L := by
    obtain ⟨U, Y, hc, hs⟩ := exists_compression_eq_ncrk L
    have := H1 U Y hc
    omega
  -- `rank A = 6`
  have hArank : 6 ≤ (Matrix.fromBlocks (1 : Matrix (Fin 6) (Fin 6) K) 0 0 (0 : Matrix m' (Fin 3) K)).rank := by
    have := rank_add_rank_le_block (1 : Matrix (Fin 6) (Fin 6) K) 0 (0 : Matrix m' (Fin 3) K)
    rw [Matrix.rank_one, Matrix.rank_zero, Fintype.card_fin] at this
    omega
  -- compressions `(W₁ ⊕ K³, K⁶ ⊕ Z₁)`
  have hlift : ∀ (W1 : Submodule K (Fin 6 → K)) (Z1 : Submodule K (m' → K)),
      (∀ B ∈ L, ∀ v ∈ W1, B.toBlocks₂₁ *ᵥ v ∈ Z1) → IsCompression L (sumSub W1 ⊤) (sumSub ⊤ Z1) := by
    intro W1 Z1 h B hB u hu
    rw [mem_sumSub] at hu ⊢
    have hB' : B = Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks B).symm
    rw [hB', Matrix.fromBlocks_mulVec, hS B hB, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, add_zero]
    exact ⟨Submodule.mem_top, h B hB _ hu.1⟩
  have hfW : ∀ W1 : Submodule K (Fin 6 → K), finrank K (sumSub W1 (⊤ : Submodule K (Fin 3 → K))) =
      finrank K W1 + 3 := fun W1 => by
    rw [finrank_sumSub, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hfZ : ∀ Z1 : Submodule K (m' → K), finrank K (sumSub (⊤ : Submodule K (Fin 6 → K)) Z1) =
      6 + finrank K Z1 := fun Z1 => by
    rw [finrank_sumSub, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hW1le : ∀ W1 : Submodule K (Fin 6 → K), finrank K W1 ≤ 6 := fun W1 =>
    (Submodule.finrank_le W1).trans_eq (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  -- the contradiction from a compression `(W₁ ⊕ K³, K⁶ ⊕ Z₁)`
  have hkey : ∀ (W1 : Submodule K (Fin 6 → K)) (Z1 : Submodule K (m' → K)),
      (∀ B ∈ L, ∀ v ∈ W1, B.toBlocks₂₁ *ᵥ v ∈ Z1) →
      (finrank K Z1 = 0 ∧ 2 ≤ finrank K W1) ∨ (finrank K Z1 = 1 ∧ 3 ≤ finrank K W1) ∨
        (finrank K Z1 = 2 ∧ 4 ≤ finrank K W1) ∨ (finrank K Z1 = 3 ∧ 5 ≤ finrank K W1) ∨
        (finrank K Z1 = 4 ∧ 6 ≤ finrank K W1) → False := by
    intro W1 Z1 h hcase
    have hc := hlift W1 Z1 h
    have h3 := H3 _ _ hc
    rw [hfZ] at h3
    obtain ⟨w, F, hFn, hFc, Y, hcY, hYd⟩ := restr_bound L (sumSub W1 ⊤)
    rw [hfW, hcard] at hFn
    obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := ncrk_bounds h5 F
    have hA1 := h3 _ hA
    have hF1 := finrank_range_le_map_add
      (Matrix.fromBlocks (1 : Matrix (Fin 6) (Fin 6) K) 0 0 (0 : Matrix m' (Fin 3) K)).mulVecLin
      (sumSub W1 ⊤)
    rw [Module.finrank_fintype_fun_eq_card, hcard, hfW] at hF1
    have hr6 : 6 ≤ finrank K (LinearMap.range
        (Matrix.fromBlocks (1 : Matrix (Fin 6) (Fin 6) K) 0 0 (0 : Matrix m' (Fin 3) K)).mulVecLin) :=
      hArank
    have hW1 := hW1le W1
    rcases hcase with ⟨hz, hw⟩ | ⟨hz, hw⟩ | ⟨hz, hw⟩ | ⟨hz, hw⟩ | ⟨hz, hw⟩
    · have := b3 (hFc 3 fun X hX => by have := h3 X hX; omega)
      omega
    · -- `crk F ≤ 4`: `ncrk F ≤ 6`, and `= 6` gives `d_F = 6` by rank-4 rigidity
      have hc4 := hFc 4 fun X hX => by have := h3 X hX; omega
      have hF6 := b4 hc4
      by_cases hF5 : ncrk F ≤ 5
      · omega
      · obtain ⟨-, -, -, a5⟩ := crk_ge_of_ncrk F
        have hd := (rank4_rigidity F (le_antisymm hc4 (a5 (by omega))) (by omega)).1
        have := H2 _ _ hcY (by omega)
        rw [hcard, hfW] at this
        omega
    · have := b4 (hFc 4 fun X hX => by have := h3 X hX; omega)
      omega
    · have := b5 (hFc 5 fun X hX => by have := h3 X hX; omega)
      omega
    · omega
  -- `Q'` has `ncrk 3` and `crk ∈ {2, 3}`
  have hQn := ncrk_le_add_ncrk_blkQ hS
  have hQw : ncrk (L.map blkQ) ≤ 3 := (ncrk_le_card_width _).trans_eq (Fintype.card_fin 3)
  have hQc3 : crk (L.map blkQ) ≤ 3 := crk_le_of_forall fun A _ =>
    (Matrix.rank_le_card_width A).trans_eq (Fintype.card_fin 3)
  obtain ⟨-, a2, -, -⟩ := crk_ge_of_ncrk (L.map blkQ)
  have hQc2 : 2 ≤ crk (L.map blkQ) := a2 (by omega)
  have hsum := crk_blkQ_add_crk_blkR hA hcrk
  have hRn : 4 ≤ ncrk (L.map blkR) := by
    obtain ⟨U1, Y1, hc1, hs1⟩ := exists_compression_eq_ncrk (L.map blkR)
    have := H2 _ _ (hlift U1 Y1 fun B hB v hv => hc1 _ (Submodule.mem_map_of_mem hB) v hv) (by
      rw [hfZ]; omega)
    rw [hfZ, hcard, hfW] at this
    rw [Fintype.card_fin] at hs1
    have := hW1le U1
    omega
  rcases (by omega : crk (L.map blkQ) = 3 ∨ crk (L.map blkQ) = 2) with hQ3 | hQ2
  · -- case `crk Q' = 3`: a minimal compression of `R'` has size `4`
    have hR4 : ncrk (L.map blkR) ≤ 4 := (ncrk_bounds h5 (L.map blkR)).2.2.2.1 (by omega)
    obtain ⟨U1, Y1, hc1, hs1⟩ := exists_compression_eq_ncrk (L.map blkR)
    rw [Fintype.card_fin] at hs1
    have := hW1le U1
    exact hkey U1 Y1 (fun B hB v hv => hc1 _ (Submodule.mem_map_of_mem hB) v hv) (by omega)
  · -- case `crk Q' = 2`: `V = span ⋃ im Q'(X)` is `3`-dimensional and `R'|_V` has `crk ≤ 1`
    set V := imgSpan (L.map blkQ) with hV
    have hV3 : finrank K V = 3 := by
      have h1 := dQ_le_three (L.map blkQ) hQ2.le (by omega)
      have h2 := ncrk_le_dQ (L.map blkQ)
      unfold dQ at h1 h2
      rw [← hV] at h1 h2
      omega
    obtain ⟨EV, hEVr, hEVk⟩ := exists_basisMat V
    have hQV : ∀ X : L, LinearMap.range ((blkQ ∘ₗ L.subtype) X).mulVecLin ≤ V := by
      rintro X _ ⟨y, rfl⟩
      exact mulVec_mem_imgSpan (Submodule.mem_map_of_mem X.2) y
    have hRQ : ∀ X : L, (blkR ∘ₗ L.subtype) X * (blkQ ∘ₗ L.subtype) X = 0 :=
      fun X => (block_core hA hcrk X.2).2
    obtain ⟨Q0, ⟨X₂, rfl⟩, hX₂⟩ := exists_rank_eq_crk (LinearMap.range (blkQ ∘ₗ L.subtype))
    rw [range_blk_comp, hQ2] at hX₂
    have hRV : crk (LinearMap.range (mulRightLin EV ∘ₗ blkR ∘ₗ L.subtype)) ≤ 1 := by
      refine crk_le_of_forall ?_
      rintro _ ⟨X, rfl⟩
      refine rank_le_of_generic (mulRightLin EV ∘ₗ blkR ∘ₗ L.subtype) (blkQ ∘ₗ L.subtype) X₂
        hX₂.ge (fun X hX => ?_) X
      have hk := finrank_map_add_le_of_kill ((blkR ∘ₗ L.subtype) X).mulVecLin (hQV X)
        (fun w hw => by
          obtain ⟨y, rfl⟩ := hw
          rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hRQ X,
            Matrix.zero_mulVec])
      have e1 : ((mulRightLin EV ∘ₗ blkR ∘ₗ L.subtype) X).rank =
          finrank K (V.map ((blkR ∘ₗ L.subtype) X).mulVecLin) :=
        (finrank_map_eq_rank _ EV hEVr).symm
      have e2 : finrank K (LinearMap.range ((blkQ ∘ₗ L.subtype) X).mulVecLin) =
          ((blkQ ∘ₗ L.subtype) X).rank := rfl
      omega
    have hRVn := ncrk_le_one_of_crk_le_one _ hRV
    obtain ⟨U2, Y2, hc2, hs2⟩ :=
      exists_compression_eq_ncrk (LinearMap.range (mulRightLin EV ∘ₗ blkR ∘ₗ L.subtype))
    rw [Fintype.card_fin] at hs2
    have hU2 : finrank K U2 ≤ 3 := (Submodule.finrank_le U2).trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hV3])
    have hmapV : finrank K (U2.map EV.mulVecLin) = finrank K U2 :=
      ((Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hEVk) U2).finrank_eq).symm
    have hRU : ∀ B ∈ L, ∀ v ∈ U2.map EV.mulVecLin, B.toBlocks₂₁ *ᵥ v ∈ Y2 := by
      intro B hB v hv
      obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hv
      have := hc2 ((blkR ∘ₗ L.subtype) ⟨B, hB⟩ * EV) ⟨⟨B, hB⟩, rfl⟩ c hc
      rw [← Matrix.mulVec_mulVec] at this
      exact this
    rcases Nat.eq_zero_or_pos (finrank K Y2) with hy0 | hy1
    · -- `R'` kills a plane of `V`
      exact hkey _ Y2 hRU (Or.inl ⟨hy0, by omega⟩)
    · -- `R'(V)` lies in a line
      exact hkey _ Y2 hRU (Or.inr (Or.inl ⟨by omega, by omega⟩))

/-- **`M(12) ≤ 20`** (Theorem 1.2(1)), over every infinite field `K`, given `M(5) ≤ 7`. -/
theorem ncrk_le_20_of_base5 [Infinite K] (h5 : Base5 K) {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) (h12 : crk L = 12) : ncrk L ≤ 20 :=
  ncrk_le_20 h5 (core9_of_base5 h5) L h12

/-- **`M(13) ≤ 21`** (Theorem 1.2(1)), over every infinite field `K`, given `M(5) ≤ 7`. -/
theorem ncrk_le_21_of_base5 [Infinite K] (h5 : Base5 K) {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) (h13 : crk L = 13) : ncrk L ≤ 21 :=
  ncrk_le_21 h5 (core9_of_base5 h5) L h13

end PaperVI
