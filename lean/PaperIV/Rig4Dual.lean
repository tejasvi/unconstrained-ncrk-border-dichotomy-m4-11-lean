/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4Infra

/-!
# Transposed spaces and the dimensions `d_Q`, `d_Q^row` (Paper IV `main.tex` line 88)

* `trSp L = {Aᵀ : A ∈ L}`; `crk_trSp`, `ncrk_trSp`: `crk` and `ncrk` are invariant under transposition
  (a compression `(U, Y)` of `L` gives the compression `(Y^⊥, U^⊥)` of `Lᵀ`, of the same size).
* `trSp_map_blkQ`: transposing swaps the blocks `Q(L)` and `R(L)` of a normalised space.
* `dQ L = dim span{im X : X ∈ L}` (column-space dimension `d_Q`) and `dQrow L = dQ Lᵀ`
  (row-space dimension `d_Q^row`); `ncrk_le_dQ`: `ncrk L ≤ d_Q`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K]

/-- The dot-product orthogonal complement `S^⊥ ⊆ K^ι`. -/
def perp {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Submodule K (ι → K)) : Submodule K (ι → K) :=
  S.dualAnnihilator.comap ((dotProductEquiv K ι : (ι → K) ≃ₗ[K] Module.Dual K (ι → K)) :
    (ι → K) →ₗ[K] Module.Dual K (ι → K))

lemma mem_perp {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Submodule K (ι → K)} {w : ι → K} :
    w ∈ perp S ↔ ∀ s ∈ S, w ⬝ᵥ s = 0 := by
  simp [perp, Submodule.mem_comap, Submodule.mem_dualAnnihilator]

lemma finrank_perp {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Submodule K (ι → K)) :
    finrank K (perp S) + finrank K S = Fintype.card ι := by
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  have h2 : finrank K (perp S) = finrank K S.dualAnnihilator := by
    rw [perp, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  rw [Module.finrank_fintype_fun_eq_card] at h1
  omega

/-- `Lᵀ = {Aᵀ : A ∈ L}`. -/
def trSp {m n : Type*} (L : Submodule K (Matrix m n K)) : Submodule K (Matrix n m K) :=
  L.map (Matrix.transposeLinearEquiv m n K K).toLinearMap

lemma mem_trSp {m n : Type*} {L : Submodule K (Matrix m n K)} {B : Matrix n m K} :
    B ∈ trSp L ↔ Bᵀ ∈ L := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    simpa using hA
  · intro h
    exact ⟨Bᵀ, h, by simp⟩

lemma trSp_trSp {m n : Type*} (L : Submodule K (Matrix m n K)) : trSp (trSp L) = L := by
  ext A
  rw [mem_trSp, mem_trSp, Matrix.transpose_transpose]

lemma crk_trSp {m n : Type*} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) :
    crk (trSp L) = crk L := by
  unfold crk
  congr 1
  ext k
  simp only [Set.mem_image, SetLike.mem_coe, mem_trSp]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨Bᵀ, hB, Matrix.rank_transpose B⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨Aᵀ, by simpa using hA, Matrix.rank_transpose A⟩

lemma ncrk_trSp_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (L : Submodule K (Matrix m n K)) : ncrk (trSp L) ≤ ncrk L := by
  obtain ⟨U, Y, hc, hsize⟩ := exists_compression_eq_ncrk L
  have hc' : IsCompression (trSp L) (perp Y) (perp U) := by
    intro B hB w hw
    rw [mem_trSp] at hB
    rw [mem_perp] at hw ⊢
    intro u hu
    have := hw _ (hc _ hB u hu)
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    exact this
  have h := ncrk_le_of_compression hc'
  have h1 := finrank_perp U
  have h2 := finrank_perp Y
  omega

/-- `ncrk(Lᵀ) = ncrk(L)`. -/
theorem ncrk_trSp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (L : Submodule K (Matrix m n K)) : ncrk (trSp L) = ncrk L := by
  refine le_antisymm (ncrk_trSp_le L) ?_
  have := ncrk_trSp_le (trSp L)
  rwa [trSp_trSp] at this

lemma fromBlocks_one_transpose {r : ℕ} {m' n' : Type*} :
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 (0 : Matrix m' n' K))ᵀ =
      Matrix.fromBlocks 1 0 0 0 := by
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_zero,
    Matrix.transpose_zero]

/-- Transposition swaps `Q(L)` and `R(L)`. -/
lemma trSp_map_blkQ {r : ℕ} {m' n' : Type*} (L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)) :
    (trSp L).map blkQ = trSp (L.map blkR) := by
  ext X
  simp only [Submodule.mem_map, mem_trSp]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨Bᵀ, hB, by ext i j; rfl⟩
  · rintro ⟨A, hA, hAX⟩
    refine ⟨Aᵀ, by simpa using hA, ?_⟩
    ext i j
    have := congrFun (congrFun hAX j) i
    exact this

lemma trSp_map_blkR {r : ℕ} {m' n' : Type*} (L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)) :
    (trSp L).map blkR = trSp (L.map blkQ) := by
  ext X
  simp only [Submodule.mem_map, mem_trSp]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨Bᵀ, hB, by ext i j; rfl⟩
  · rintro ⟨A, hA, hAX⟩
    refine ⟨Aᵀ, by simpa using hA, ?_⟩
    ext i j
    have := congrFun (congrFun hAX j) i
    exact this

/-- `span{im X : X ∈ L} ⊆ K^m`. -/
noncomputable def imgSpan {m n : Type*} [Fintype n] (L : Submodule K (Matrix m n K)) :
    Submodule K (m → K) :=
  ⨆ A ∈ L, LinearMap.range (Matrix.mulVecLin A)

/-- `d_Q = dim span{im X : X ∈ L}` (`main.tex` line 88). -/
noncomputable def dQ {m n : Type*} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) : ℕ :=
  finrank K (imgSpan L)

/-- `d_Q^row = dim span{row(X) : X ∈ L}` (`main.tex` line 88), i.e. `d` of the transposed space. -/
noncomputable def dQrow {m n : Type*} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) : ℕ :=
  dQ (trSp L)

lemma mulVec_mem_imgSpan {m n : Type*} [Fintype m] [Fintype n] {L : Submodule K (Matrix m n K)}
    {A : Matrix m n K} (hA : A ∈ L) (x : n → K) : A *ᵥ x ∈ imgSpan L :=
  (le_iSup₂ (f := fun A (_ : A ∈ L) => LinearMap.range (Matrix.mulVecLin A)) A hA)
    (LinearMap.mem_range_self _ x)

/-- `ncrk L ≤ d_Q`. -/
lemma ncrk_le_dQ {m n : Type*} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) :
    ncrk L ≤ dQ L := by
  have hc : IsCompression L ⊤ (imgSpan L) := fun A hA u _ => mulVec_mem_imgSpan hA u
  have := ncrk_le_of_compression hc
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Nat.sub_self, add_zero] at this
  unfold dQ
  exact this

end PaperIV
