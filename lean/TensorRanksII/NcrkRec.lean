/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.NcrkBlock

/-!
# The recursion `ncrk(L) ≤ r + min(ncrk Q(L), ncrk R(L))` and `r_Q + r_R ≤ r`

For a matrix space `L` of block matrices `B = [[P(B), Q(B)], [R(B), S(B)]]` (with an `r × r` top-left
block); the first two items assume `diag(I_r, 0) ∈ L`, `crk L ≤ r` and an infinite field, the last two
only `S ≡ 0` on `L` (any field):

* `block_core`: `S(B) = 0` and `R(B) Q(B) = 0` for every `B ∈ L` (`main.tex` line 467);
* `crk_blkQ_add_crk_blkR`: `crk Q(L) + crk R(L) ≤ r` (`main.tex` equation `eq:rq-rr`);
* `ncrk_le_add_ncrk_blkQ`, `ncrk_le_add_ncrk_blkR`: if `S ≡ 0` on `L` then
  `ncrk L ≤ r + ncrk Q(L)` and `ncrk L ≤ r + ncrk R(L)` (`main.tex` equation `eq:ncrk-rec`).
-/

open scoped BigOperators Matrix Polynomial
open Module Polynomial

namespace TensorRanksII

section Generic

variable {K : Type*} [Field K] {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
  [DecidableEq q]

/-- **Lower semicontinuity of rank along a line**: `rank (M₁ + t M₂) ≥ rank M₁` for all but finitely
many `t`. -/
lemma finite_rank_drop (M₁ M₂ : Matrix p q K) :
    {t : K | (M₁ + t • M₂).rank < M₁.rank}.Finite := by
  obtain ⟨P, -, Q, -, -, -, -, -, hPAQ⟩ := exists_normal_form M₁
  obtain ⟨Pt, hPt⟩ : ∃ Pt : Matrix (Fin M₁.rank) p K, Pt = P.submatrix Sum.inl id := ⟨_, rfl⟩
  obtain ⟨Ql, hQl⟩ : ∃ Ql : Matrix q (Fin M₁.rank) K, Ql = Q.submatrix id Sum.inl := ⟨_, rfl⟩
  have hI : Pt * M₁ * Ql = 1 := by
    ext i j
    have h := congrFun (congrFun hPAQ (Sum.inl i)) (Sum.inl j)
    rw [Matrix.fromBlocks_apply₁₁] at h
    rw [hPt, hQl]
    exact h
  have hχ0 : eval 0 (1 + (X : K[X]) • (Pt * M₂ * Ql).map C).det = 1 := by
    rw [eval_det_one_add_X_smul, zero_smul, add_zero, Matrix.det_one]
  have hχ : (1 + (X : K[X]) • (Pt * M₂ * Ql).map C).det ≠ 0 := fun h => by
    rw [h, eval_zero] at hχ0; exact zero_ne_one hχ0
  refine (finite_setOfPred_isRoot hχ).subset fun t ht => ?_
  by_contra hroot
  have hdet : (1 + t • (Pt * M₂ * Ql)).det ≠ 0 := by
    rw [← eval_det_one_add_X_smul]; exact hroot
  have e : Pt * (M₁ + t • M₂) * Ql = 1 + t • (Pt * M₂ * Ql) := by
    rw [Matrix.mul_add, Matrix.add_mul, hI, Matrix.mul_smul, Matrix.smul_mul]
  have h1 : (1 + t • (Pt * M₂ * Ql)).rank = M₁.rank := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have h2 : (Pt * (M₁ + t • M₂) * Ql).rank ≤ (M₁ + t • M₂).rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [e, h1] at h2
  exact absurd ht (not_lt.mpr h2)

end Generic

section Blocks

variable {K : Type*} [Field K] {r : ℕ} {m' n' : Type*}

/-- `B ↦ Q(B)`, the top-right `r × n'` block. -/
def blkQ : Matrix (Fin r ⊕ m') (Fin r ⊕ n') K →ₗ[K] Matrix (Fin r) n' K where
  toFun B := B.toBlocks₁₂
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- `B ↦ R(B)`, the bottom-left `m' × r` block. -/
def blkR : Matrix (Fin r ⊕ m') (Fin r ⊕ n') K →ₗ[K] Matrix m' (Fin r) K where
  toFun B := B.toBlocks₂₁
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

lemma blkQ_apply (B : Matrix (Fin r ⊕ m') (Fin r ⊕ n') K) :
    (blkQ B : Matrix (Fin r) n' K) = B.toBlocks₁₂ := rfl

lemma blkR_apply (B : Matrix (Fin r ⊕ m') (Fin r ⊕ n') K) :
    (blkR B : Matrix m' (Fin r) K) = B.toBlocks₂₁ := rfl

variable [Fintype m'] [Fintype n']

omit [Fintype m'] in
/-- **The block lemma for a matrix space** (`main.tex` line 467): if `diag(I_r, 0) ∈ L` and
`crk L ≤ r`, then `S(B) = 0` and `R(B) Q(B) = 0` for every `B ∈ L`. -/
theorem block_core [Infinite K] {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)}
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hr : crk L ≤ r) {B : Matrix (Fin r ⊕ m') (Fin r ⊕ n') K}
    (hB : B ∈ L) : B.toBlocks₂₂ = 0 ∧ B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := by
  apply block_S_RQ B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂
  intro u
  rw [Matrix.fromBlocks_toBlocks]
  exact (rank_le_crk (L.add_mem hA (L.smul_mem u hB))).trans hr

/-- **`r_Q + r_R ≤ r`** (`main.tex` equation `eq:rq-rr`). -/
theorem crk_blkQ_add_crk_blkR [Infinite K] {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)}
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hr : crk L ≤ r) :
    crk (L.map blkQ) + crk (L.map blkR) ≤ r := by
  classical
  obtain ⟨X₁, hX₁, hX₁r⟩ := exists_rank_eq_crk (L.map blkQ)
  obtain ⟨B₁, hB₁, rfl⟩ := Submodule.mem_map.mp hX₁
  obtain ⟨X₂, hX₂, hX₂r⟩ := exists_rank_eq_crk (L.map blkR)
  obtain ⟨B₂, hB₂, rfl⟩ := Submodule.mem_map.mp hX₂
  have hfin : ({0} ∪ {t : K | (blkQ B₁ + t • blkQ B₂).rank < (blkQ B₁).rank} ∪
      (fun t : K => t⁻¹) '' {t : K | (blkR B₂ + t • blkR B₁).rank < (blkR B₂).rank} :
        Set K).Finite :=
    ((Set.finite_singleton 0).union (finite_rank_drop _ _)).union
      ((finite_rank_drop _ _).image _)
  obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
  have ht0 : t ≠ 0 := fun h =>
    ht (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_singleton_iff.mpr h)))
  have htQ : (blkQ B₁).rank ≤ (blkQ B₁ + t • blkQ B₂).rank :=
    not_lt.mp fun h => ht (Set.mem_union_left _ (Set.mem_union_right _ h))
  have htR : (blkR B₂).rank ≤ (blkR B₂ + t⁻¹ • blkR B₁).rank :=
    not_lt.mp fun h => ht (Set.mem_union_right _ ⟨t⁻¹, h, inv_inv t⟩)
  have hB : B₁ + t • B₂ ∈ L := L.add_mem hB₁ (L.smul_mem t hB₂)
  obtain ⟨-, hRQ⟩ := block_core hA hr hB
  have hsum := Matrix.rank_add_rank_le_card_of_mul_eq_zero hRQ
  rw [Fintype.card_fin] at hsum
  have hQB : (B₁ + t • B₂).toBlocks₁₂ = blkQ B₁ + t • blkQ B₂ := by
    rw [← blkQ_apply, map_add, map_smul]
  have hRB : (B₁ + t • B₂).toBlocks₂₁ = t • (blkR B₂ + t⁻¹ • blkR B₁) := by
    rw [← blkR_apply, map_add, map_smul, smul_add, smul_smul, mul_inv_cancel₀ ht0, one_smul,
      add_comm]
  rw [hQB, hRB, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ht0)]
    at hsum
  omega

section SumSub

variable {α β : Type*}

/-- The subspace `{v : α ⊕ β → K | v ∘ inl ∈ P ∧ v ∘ inr ∈ Q}`. -/
def sumSub (P : Submodule K (α → K)) (Q : Submodule K (β → K)) : Submodule K (α ⊕ β → K) :=
  (P.prod Q).comap
    (LinearEquiv.sumArrowLequivProdArrow α β K K : (α ⊕ β → K) →ₗ[K] (α → K) × (β → K))

omit [Fintype m'] [Fintype n'] in
lemma mem_sumSub {P : Submodule K (α → K)} {Q : Submodule K (β → K)} {v : α ⊕ β → K} :
    v ∈ sumSub P Q ↔ v ∘ Sum.inl ∈ P ∧ v ∘ Sum.inr ∈ Q := Iff.rfl

omit [Fintype m'] [Fintype n'] in
lemma finrank_sumSub [Fintype α] [Fintype β] (P : Submodule K (α → K)) (Q : Submodule K (β → K)) :
    finrank K (sumSub P Q) = finrank K P + finrank K Q := by
  rw [sumSub, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    (Submodule.prodEquiv P Q).finrank_eq, Module.finrank_prod]

end SumSub

/-- **`ncrk L ≤ r + ncrk Q(L)`** when `S ≡ 0` on `L` (`main.tex` equation `eq:ncrk-rec`): a compression
`(U', Y')` of `Q(L)` gives the compression `(0 × U', Y' × 0)` of `L`. -/
theorem ncrk_le_add_ncrk_blkQ {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)}
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) : ncrk L ≤ r + ncrk (L.map blkQ) := by
  obtain ⟨U', Y', hc, hsize⟩ := exists_compression_eq_ncrk (L.map blkQ)
  have hc' : IsCompression L (sumSub ⊥ U') (sumSub Y' (⊥ : Submodule K (m' → K))) := by
    intro B hB v hv
    rw [mem_sumSub] at hv ⊢
    obtain ⟨hv1, hv2⟩ := hv
    rw [Submodule.mem_bot] at hv1
    rw [← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_mulVec, hv1, hS B hB]
    simp only [Matrix.mulVec_zero, Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
    refine ⟨?_, Submodule.zero_mem _⟩
    exact hc _ (Submodule.mem_map_of_mem hB) _ hv2
  have h := ncrk_le_of_compression hc'
  have hU' := Submodule.finrank_le U'
  rw [finrank_sumSub, finrank_sumSub, finrank_bot, finrank_bot, Fintype.card_sum,
    Fintype.card_fin] at h
  rw [Module.finrank_fintype_fun_eq_card] at hU'
  omega

/-- **`ncrk L ≤ r + ncrk R(L)`** when `S ≡ 0` on `L` (`main.tex` equation `eq:ncrk-rec`): a compression
`(U', Y')` of `R(L)` gives the compression `(U' × K^{n'}, K^r × Y')` of `L`. -/
theorem ncrk_le_add_ncrk_blkR {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)}
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) : ncrk L ≤ r + ncrk (L.map blkR) := by
  obtain ⟨U', Y', hc, hsize⟩ := exists_compression_eq_ncrk (L.map blkR)
  have hc' : IsCompression L (sumSub U' (⊤ : Submodule K (n' → K)))
      (sumSub (⊤ : Submodule K (Fin r → K)) Y') := by
    intro B hB v hv
    rw [mem_sumSub] at hv ⊢
    rw [← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_mulVec, hS B hB]
    simp only [Matrix.zero_mulVec, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact ⟨Submodule.mem_top, hc _ (Submodule.mem_map_of_mem hB) _ hv.1⟩
  have h := ncrk_le_of_compression hc'
  have hU' := Submodule.finrank_le U'
  rw [finrank_sumSub, finrank_sumSub, finrank_top, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hU'
  rw [Fintype.card_fin] at hsize
  omega

end Blocks

end TensorRanksII
