/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4M9

/-!
# `M(9) ≤ 14` from rank-4 rigidity (Paper IV Theorem 1.2(2), `main.tex` line 436)

* `Rigidity4 K`: Paper IV Theorem 1.2(1) over `K`: every `Q` with `crk Q = 4` and `ncrk Q = 6` has
  `d_Q = d_Q^row = 6`.
* `m9_normal`: in a normalised space (`diag(I_9, 0) ∈ L`, `crk L ≤ 9`), it is impossible that
  `crk Q(L) = 4` while `ncrk Q(L), ncrk R(L) ≥ 6`.
* `ncrk_le_14_of_crk_eq_nine`: over an infinite field `K`, assuming `Rigidity4 K`, every matrix space with
  `crk L = 9` has `ncrk L ≤ 14`. As in the paper: `ncrk L ≤ 9 + min(ncrk Q, ncrk R)`;
  `crk Q + crk R ≤ 9`; `M(3) = 4 < 6` forces `crk Q, crk R ≥ 4`; up to transposing, `crk Q = 4`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K]

/-- **Rank-4 rigidity**, Paper IV Theorem 1.2(1) over `K` (`main.tex` line 116): every matrix space `Q`
with `crk Q = 4` and `ncrk Q = 6` has `d_Q = d_Q^row = 6`. -/
def Rigidity4 (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Q : Submodule K (Matrix m n K)), crk Q = 4 → ncrk Q = 6 → dQ Q = 6 ∧ dQrow Q = 6

lemma range_blk_comp {r : ℕ} {m' n' : Type*} {M : Type*} [AddCommGroup M] [Module K M]
    (L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K))
    (f : Matrix (Fin r ⊕ m') (Fin r ⊕ n') K →ₗ[K] M) :
    LinearMap.range (f ∘ₗ L.subtype) = L.map f := by
  rw [LinearMap.range_comp, Submodule.range_subtype]

lemma fpc_three : fpc 3 = 4 := by
  rw [fpc_of_pos (by norm_num)]
  norm_num [fpc_one]

/-- In a normalised space with `crk L ≤ 9`, `crk Q(L) = 4` and `ncrk Q(L), ncrk R(L) ≥ 6` is impossible
(given rank-4 rigidity). -/
theorem m9_normal [Infinite K] (hRig : Rigidity4 K) {r : ℕ} (hr : r = 9) {m' n' : Type} [Fintype m']
    [Fintype n'] [DecidableEq m'] [DecidableEq n'] {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)}
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L ≤ r) (hQc : crk (L.map blkQ) = 4)
    (hQn : 6 ≤ ncrk (L.map blkQ)) (hRn : 6 ≤ ncrk (L.map blkR)) : False := by
  have hQ6 : ncrk (L.map blkQ) = 6 :=
    le_antisymm (ncrk_le_six_of_crk_eq_four _ hQc) hQn
  obtain ⟨hdQ, -⟩ := hRig (Fin r) n' (L.map blkQ) hQc hQ6
  have hRQ : ∀ X : L, (blkR ∘ₗ L.subtype) X * (blkQ ∘ₗ L.subtype) X = 0 :=
    fun X => (block_core hA hcrk X.2).2
  refine m9_core (by rw [Fintype.card_fin, hr]) (blkQ ∘ₗ L.subtype) (blkR ∘ₗ L.subtype) hRQ ?_ ?_ ?_ ?_
  · rw [range_blk_comp]; exact hQc
  · rw [range_blk_comp]; omega
  · rw [range_blk_comp]; exact hRn
  · rw [range_blk_comp]; exact hdQ

/-- **`M(9) ≤ 14`** (`main.tex` line 117, proof at line 436), over an infinite field `K`, assuming
rank-4 rigidity over `K`: every matrix space with `crk L = 9` has `ncrk L ≤ 14`. -/
theorem ncrk_le_14_of_crk_eq_nine [Infinite K] (hRig : Rigidity4 K) {m n : Type*} [Fintype m]
    [Fintype n] (L : Submodule K (Matrix m n K)) (h9 : crk L = 9) : ncrk L ≤ 14 := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨A, hAL, hAr⟩ := exists_rank_eq_crk L
  obtain ⟨P, P', Q, Q', hP, hP2, hQ, hQ2, hPAQ⟩ := exists_normal_form A
  have hcardn : Fintype.card (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) = Fintype.card n := by
    have := A.rank_le_card_width
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  set T := transport P Q L with hT
  have hncrk : ncrk T = ncrk L := ncrk_transport hP hP2 hQ hQ2 hcardn L
  have hcrkT : crk T ≤ A.rank := ((crk_transport hP hQ L).trans hAr.symm).le
  have hA0 : Matrix.fromBlocks 1 0 0 0 ∈ T := mem_transport.mpr ⟨A, hAL, hPAQ⟩
  have hS : ∀ B ∈ T, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA0 hcrkT hB).1
  have hsum := crk_blkQ_add_crk_blkR hA0 hcrkT
  have hr9 : A.rank = 9 := hAr.trans h9
  have hQn : 6 ≤ ncrk (T.map blkQ) := by
    have := ncrk_le_add_ncrk_blkQ hS
    omega
  have hRn : 6 ≤ ncrk (T.map blkR) := by
    have := ncrk_le_add_ncrk_blkR hS
    omega
  have hlow : ∀ {p q : Type} [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)),
      6 ≤ ncrk M → 4 ≤ crk M := by
    intro p q _ _ M hM
    by_contra hc
    have h1 := ncrk_le_fpc M
    have h2 : fpc (crk M) ≤ fpc 3 := fpc_mono (by omega)
    rw [fpc_three] at h2
    omega
  have hQ4 := hlow _ hQn
  have hR4 := hlow _ hRn
  rcases (by omega : crk (T.map blkQ) = 4 ∨ crk (T.map blkR) = 4) with hQc | hRc
  · exact m9_normal hRig hr9 hA0 hcrkT hQc hQn hRn
  · -- transpose
    have hA0' : Matrix.fromBlocks 1 0 0 0 ∈ trSp T := by
      rw [mem_trSp, fromBlocks_one_transpose]
      exact hA0
    have hcrk' : crk (trSp T) ≤ A.rank := by rw [crk_trSp]; exact hcrkT
    refine m9_normal hRig hr9 hA0' hcrk' ?_ ?_ ?_
    · rw [trSp_map_blkQ, crk_trSp]; exact hRc
    · rw [trSp_map_blkQ, ncrk_trSp]; exact hRn
    · rw [trSp_map_blkR, ncrk_trSp]; exact hQn

end PaperIV
