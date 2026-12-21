/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4Lin

/-!
# Restriction and lifting tools for `M(9) ≤ 14`

* `mulRightLin G : A ↦ A G` as a linear map; `crk_le_of_forall`.
* `exists_compl_mat`: for subspaces `N ≤ V ⊆ K^ι`, an injective matrix `G` whose column space is a
  complement `C` of `N` in `V`, with `dim C + dim N = dim V`, and a matrix `Pm` with `v − G (Pm v) ∈ N`
  for every `v ∈ V`.
* `ncrk_lift`: a compression of `{R(X) G}` lifts to one of `{R(X)}` when `R(X)` kills `N` and
  `range G ⊓ N = 0`; in sizes, `ncrk{R} + c + dim N ≤ ncrk{R G} + |ι|`.
* `rank_mul_add_rank_le`: if `A B = 0` and the columns of `B` and `G` lie in `V`, then
  `rank(A G) + rank B ≤ dim V`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K]

/-- Right multiplication by a fixed matrix, as a linear map. -/
def mulRightLin {p q c : Type*} [Fintype q] (G : Matrix q c K) : Matrix p q K →ₗ[K] Matrix p c K where
  toFun A := A * G
  map_add' A B := Matrix.add_mul A B G
  map_smul' r A := Matrix.smul_mul r A G

lemma mulRightLin_apply {p q c : Type*} [Fintype q] (G : Matrix q c K) (A : Matrix p q K) :
    mulRightLin G A = A * G := rfl

/-- Left multiplication by a fixed matrix, as a linear map. -/
def mulLeftLin {p q c : Type*} [Fintype p] (H : Matrix c p K) : Matrix p q K →ₗ[K] Matrix c q K where
  toFun A := H * A
  map_add' A B := Matrix.mul_add H A B
  map_smul' r A := Matrix.mul_smul H r A

lemma mulLeftLin_apply {p q c : Type*} [Fintype p] (H : Matrix c p K) (A : Matrix p q K) :
    mulLeftLin H A = H * A := rfl

lemma crk_le_of_forall {m n : Type*} [Fintype n] {L : Submodule K (Matrix m n K)} {j : ℕ}
    (h : ∀ A ∈ L, A.rank ≤ j) : crk L ≤ j :=
  csSup_le' (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

lemma exists_compl_mat {ι : Type*} [Fintype ι] [DecidableEq ι] {V N : Submodule K (ι → K)}
    (hNV : N ≤ V) :
    ∃ (c : ℕ) (G : Matrix ι (Fin c) K) (Pm : Matrix (Fin c) ι K), c + finrank K N = finrank K V ∧
      LinearMap.ker G.mulVecLin = ⊥ ∧ LinearMap.range G.mulVecLin ≤ V ∧
      LinearMap.range G.mulVecLin ⊓ N = ⊥ ∧ ∀ v ∈ V, v - G *ᵥ (Pm *ᵥ v) ∈ N := by
  classical
  set N' : Submodule K V := N.comap V.subtype with hN'
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl N'
  set C : Submodule K (ι → K) := C'.map V.subtype with hC
  obtain ⟨G, hGr, hGk⟩ := exists_basisMat C
  obtain ⟨V', hV'⟩ := Submodule.exists_isCompl V
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective G.mulVecLin hGk
  have hGg : ∀ w ∈ C, G *ᵥ (g w) = w := by
    intro w hw
    rw [← hGr] at hw
    obtain ⟨x, rfl⟩ := hw
    have hx : g (G.mulVecLin x) = x := by
      have := LinearMap.congr_fun hg x
      simpa using this
    rw [hx]
    rfl
  set Pl : (ι → K) →ₗ[K] (Fin (finrank K C) → K) :=
    g ∘ₗ V.subtype ∘ₗ C'.subtype ∘ₗ (C'.projectionOnto N' hC'.symm) ∘ₗ (V.projectionOnto V' hV')
    with hPl
  refine ⟨finrank K C, G, LinearMap.toMatrix' Pl, ?_, hGk, ?_, ?_, ?_⟩
  · have h1 : finrank K C' = finrank K C :=
      (Submodule.equivMapOfInjective V.subtype V.injective_subtype C').finrank_eq
    have h2 : finrank K N' = finrank K N := (Submodule.comapSubtypeEquivOfLe hNV).finrank_eq
    have h3 := Submodule.finrank_add_eq_of_isCompl hC'
    omega
  · rw [hGr]
    exact Submodule.map_subtype_le V C'
  · rw [hGr, eq_bot_iff]
    rintro w ⟨hwC, hwN⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hwC
    have hyN : y ∈ N' := hwN
    have : y ∈ N' ⊓ C' := ⟨hyN, hy⟩
    rw [hC'.inf_eq_bot, Submodule.mem_bot] at this
    rw [this, map_zero]
    exact Submodule.zero_mem _
  · intro v hv
    rw [LinearMap.toMatrix'_mulVec]
    set z := C'.projectionOnto N' hC'.symm ⟨v, hv⟩ with hz
    have hproj : V.projectionOnto V' hV' v = ⟨v, hv⟩ := Submodule.projectionOnto_apply_of_mem_left hV' hv
    have hPv : Pl v = g ((z : V) : ι → K) := by
      simp only [hPl, LinearMap.comp_apply, hproj, Submodule.subtype_apply, hz]
    have hzC : ((z : V) : ι → K) ∈ C := ⟨(z : V), z.2, rfl⟩
    rw [hPv, hGg _ hzC]
    -- `⟨v, hv⟩ − z ∈ N'`
    have hmem : (⟨v, hv⟩ : V) - (z : V) ∈ N' := by
      have := Submodule.projection_eq_self_sub_projection hC'.symm (⟨v, hv⟩ : V)
      rw [Submodule.projection_apply, Submodule.projection_apply] at this
      rw [hz, ← this]
      exact Submodule.coe_mem _
    exact hmem

/-- Lifting compressions through right multiplication by `G`. -/
lemma ncrk_lift {P : Type*} [AddCommGroup P] [Module K P] {m' ι : Type*} [Fintype m'] [Fintype ι]
    {c : ℕ} (rf : P →ₗ[K] Matrix m' ι K) (G : Matrix ι (Fin c) K)
    (hGk : LinearMap.ker G.mulVecLin = ⊥) (N : Submodule K (ι → K))
    (hN : ∀ X, ∀ n ∈ N, rf X *ᵥ n = 0) (hGN : LinearMap.range G.mulVecLin ⊓ N = ⊥) :
    ncrk (LinearMap.range rf) + c + finrank K N ≤
      ncrk (LinearMap.range (mulRightLin G ∘ₗ rf)) + Fintype.card ι := by
  obtain ⟨U', Y, hc, hsize⟩ := exists_compression_eq_ncrk (LinearMap.range (mulRightLin G ∘ₗ rf))
  set U := U'.map G.mulVecLin ⊔ N with hU
  have hcU : IsCompression (LinearMap.range rf) U Y := by
    rintro A ⟨X, rfl⟩ u hu
    obtain ⟨y, hy, n, hn, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    rw [Matrix.mulVec_add, hN X n hn, add_zero, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    exact hc _ ⟨X, rfl⟩ x hx
  have h1 := ncrk_le_of_compression hcU
  have hinf : U'.map G.mulVecLin ⊓ N = ⊥ :=
    eq_bot_iff.mpr (le_trans (inf_le_inf_right N (LinearMap.map_le_range)) hGN.le)
  have hmap : finrank K (U'.map G.mulVecLin) = finrank K U' :=
    (Submodule.equivMapOfInjective G.mulVecLin (LinearMap.ker_eq_bot.mp hGk) U').finrank_eq.symm
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (U'.map G.mulVecLin) N
  rw [hinf, finrank_bot, add_zero, hmap, ← hU] at h2
  have h3 : finrank K U ≤ Fintype.card ι :=
    (Submodule.finrank_le U).trans_eq (Module.finrank_fintype_fun_eq_card K)
  have h4 : finrank K U' ≤ c :=
    (Submodule.finrank_le U').trans_eq (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  rw [Fintype.card_fin] at hsize
  omega

/-- If `A B = 0` and the columns of `B` and `G` lie in `V`, then `rank(A G) + rank B ≤ dim V`. -/
lemma rank_mul_add_rank_le {m' ι n' c : Type*} [Fintype ι] [Fintype n'] [Fintype c] [DecidableEq n']
    [DecidableEq c] {V : Submodule K (ι → K)} {A : Matrix m' ι K} {B : Matrix ι n' K}
    {G : Matrix ι c K} (hAB : A * B = 0) (hB : LinearMap.range B.mulVecLin ≤ V)
    (hG : LinearMap.range G.mulVecLin ≤ V) : (A * G).rank + B.rank ≤ finrank K V := by
  obtain ⟨E, hEr, -⟩ := exists_basisMat V
  obtain ⟨B', hB'⟩ := exists_mul_eq_of_range_le (hB.trans hEr.ge)
  obtain ⟨G', hG'⟩ := exists_mul_eq_of_range_le (hG.trans hEr.ge)
  have h0 : (A * E) * B' = 0 := by rw [Matrix.mul_assoc, hB', hAB]
  have h1 := rank_add_rank_le_of_mul_eq_zero h0
  rw [Fintype.card_fin] at h1
  have h2 : B.rank ≤ B'.rank := hB' ▸ Matrix.rank_mul_le_right E B'
  have h3 : (A * G).rank ≤ (A * E).rank := by
    rw [← hG', ← Matrix.mul_assoc]
    exact Matrix.rank_mul_le_left _ _
  omega

end PaperIV
