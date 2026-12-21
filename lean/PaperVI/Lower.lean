/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.M11Upper
import MLNC.Main
import Bridge.Mmax

/-!
# Theorem 1.1(2), lower bound: `M(11) ≥ 17`, and `M(11) = 17` given `M(5) ≤ 7`

Paper VI source note, line 58: the direct sum in independent variables `X(2, 5) ⊕ Alt₃ ⊕ Alt₃ ⊕ E₁₁` has `crk = 11` and
`ncrk = 17`. Here the space is `X(2, 5) ⊕ L₅`, where `L₅` (`crk 5`, `ncrk 7`) is the three-generator space
`(Alt₃ ⊗ I₂) ⊕ E₁₁` of the MLNC record (`MLNC.thm_dim3_exact`), in which the two `Alt₃` copies and the `E₁₁` block
share variables (`E₁₁ = u`); its `crk` and `ncrk` are computed directly (MLNC), so no independence is needed.
All statements here are over infinite fields `K : Type`; finite fields are not covered.

* `crk_dsum`, `ncrk_dsum`: `crk` and `ncrk` are additive under direct sums in independent variables
  (Paper III Theorem 1.1). `ncrk ≥`: a compression `(U, Y)` of `L₁ ⊕ L₂` projects to compressions
  `(π₁ U, Y ∩ K^{m₁})`, `(π₂ U, Y ∩ K^{m₂})` of the summands, of total size at most its own.
* `spanM`, `crk_spanM`, `ncrk_spanM`: an `ℳ₁`-matrix `M` of the MLNC record gives the `K`-space spanned by its
  coefficient matrices, with `crk = CR(M)` (`MLNCBridge.crk_span_eq`, `K` infinite) and `ncrk = PR_K(M)`
  (`MLNCBridge.ncrk_span_eq` and the MLNC field-invariance lemma `MLNC.lem_field_invariance`).
* `Xsp`: `X(2, 5)`, the MLNC matrix `M_{2,1}` (`MLNC.kronX K 2 1`) with rows and columns re-indexed by `Fin`;
  `crk = C(4, 2) = 6` and `ncrk = C(5, 2) = 10` by `MLNC.thm_tight_ranks`.
* `exists_crk11_ncrk17`: over every infinite field `K : Type` there is a space with `crk = 11`, `ncrk = 17`.
* `exists_crk12_ncrk20`, `exists_crk13_ncrk21` (Paper VI, Theorem 1.2(1), lower bounds):
  `X(2, 5)^{⊕2}` and `X(2, 5)^{⊕2} ⊕ E₁₁`; `twenty_le_Mmax_twelve`, `twentyone_le_Mmax_thirteen`.
* `seventeen_le_Mmax_eleven : 17 ≤ Mmax 11` (Paper III's `M(11)`) and
  `Mmax_eleven_eq : Mmax 11 = 17` given `M(5) ≤ 7` over every algebraically closed `K : Type`;
  `ncrk_eleven_exact`: the same over a single infinite field `K` given `Base5 K`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

section DSum

variable {K : Type*} [Field K]

/-- The block-diagonal embedding `(A, B) ↦ diag(A, B)`. -/
def blkDiagLin {m₁ n₁ m₂ n₂ : Type*} :
    (Matrix m₁ n₁ K × Matrix m₂ n₂ K) →ₗ[K] Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K where
  toFun AB := Matrix.fromBlocks AB.1 0 0 AB.2
  map_add' _ _ := by ext (i | i) (j | j) <;> simp
  map_smul' _ _ := by ext (i | i) (j | j) <;> simp

/-- **Direct sum in independent variables**: `L₁ ⊕ L₂ = {diag(A, B) : A ∈ L₁, B ∈ L₂}`. -/
def dsum {m₁ n₁ m₂ n₂ : Type*} (L₁ : Submodule K (Matrix m₁ n₁ K)) (L₂ : Submodule K (Matrix m₂ n₂ K)) :
    Submodule K (Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K) :=
  (L₁.prod L₂).map blkDiagLin

lemma mem_dsum {m₁ n₁ m₂ n₂ : Type*} {L₁ : Submodule K (Matrix m₁ n₁ K)}
    {L₂ : Submodule K (Matrix m₂ n₂ K)} {X : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K} :
    X ∈ dsum L₁ L₂ ↔ ∃ A ∈ L₁, ∃ B ∈ L₂, Matrix.fromBlocks A 0 0 B = X := by
  constructor
  · rintro ⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩
    exact ⟨A, hA, B, hB, rfl⟩
  · rintro ⟨A, hA, B, hB, rfl⟩
    exact ⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩

variable {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]

/-- `rank diag(A, B) = rank A + rank B`. -/
lemma rank_fromBlocks_diag [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (A : Matrix m₁ n₁ K) (B : Matrix m₂ n₂ K) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  apply le_antisymm
  · have hle : LinearMap.range (Matrix.fromBlocks A 0 0 B).mulVecLin ≤
        sumSub (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin) := by
      rintro _ ⟨v, rfl⟩
      rw [mem_sumSub, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    have := Submodule.finrank_mono hle
    rw [finrank_sumSub] at this
    exact this
  · exact rank_add_rank_le_block A 0 B

/-- **`crk` is additive** under direct sums in independent variables. -/
theorem crk_dsum (L₁ : Submodule K (Matrix m₁ n₁ K)) (L₂ : Submodule K (Matrix m₂ n₂ K)) :
    crk (dsum L₁ L₂) = crk L₁ + crk L₂ := by
  classical
  apply le_antisymm
  · refine crk_le_of_forall ?_
    intro X hX
    obtain ⟨A, hA, B, hB, rfl⟩ := mem_dsum.mp hX
    rw [rank_fromBlocks_diag]
    exact Nat.add_le_add (rank_le_crk hA) (rank_le_crk hB)
  · obtain ⟨A, hA, hAr⟩ := exists_rank_eq_crk L₁
    obtain ⟨B, hB, hBr⟩ := exists_rank_eq_crk L₂
    have := rank_le_crk (mem_dsum.mpr ⟨A, hA, B, hB, rfl⟩)
    rw [rank_fromBlocks_diag, hAr, hBr] at this
    exact this

/-- `y ↦ (y, 0)`. -/
def inlV : (m₁ → K) →ₗ[K] (m₁ ⊕ m₂ → K) where
  toFun y := Sum.elim y 0
  map_add' y z := by ext (i | i) <;> simp
  map_smul' a y := by ext (i | i) <;> simp

/-- `z ↦ (0, z)`. -/
def inrV : (m₂ → K) →ₗ[K] (m₁ ⊕ m₂ → K) where
  toFun z := Sum.elim 0 z
  map_add' y z := by ext (i | i) <;> simp
  map_smul' a y := by ext (i | i) <;> simp

/-- **`ncrk` is additive** under direct sums in independent variables (Paper III Theorem 1.1). -/
theorem ncrk_dsum (L₁ : Submodule K (Matrix m₁ n₁ K)) (L₂ : Submodule K (Matrix m₂ n₂ K)) :
    ncrk (dsum L₁ L₂) = ncrk L₁ + ncrk L₂ := by
  classical
  have hU₁le : ∀ U : Submodule K (n₁ → K), finrank K U ≤ Fintype.card n₁ := fun U =>
    (Submodule.finrank_le U).trans_eq (Module.finrank_fintype_fun_eq_card K)
  have hU₂le : ∀ U : Submodule K (n₂ → K), finrank K U ≤ Fintype.card n₂ := fun U =>
    (Submodule.finrank_le U).trans_eq (Module.finrank_fintype_fun_eq_card K)
  apply le_antisymm
  · -- `≤`: the direct sum of two compressions
    obtain ⟨U₁, Y₁, hc₁, hs₁⟩ := exists_compression_eq_ncrk L₁
    obtain ⟨U₂, Y₂, hc₂, hs₂⟩ := exists_compression_eq_ncrk L₂
    have hc : IsCompression (dsum L₁ L₂) (sumSub U₁ U₂) (sumSub Y₁ Y₂) := by
      intro X hX u hu
      obtain ⟨A, hA, B, hB, rfl⟩ := mem_dsum.mp hX
      rw [mem_sumSub] at hu ⊢
      rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
      exact ⟨hc₁ A hA _ hu.1, hc₂ B hB _ hu.2⟩
    have := ncrk_le_of_compression hc
    rw [finrank_sumSub, finrank_sumSub, Fintype.card_sum] at this
    have := hU₁le U₁
    have := hU₂le U₂
    omega
  · -- `≥`: project a compression onto the two summands
    obtain ⟨U, Y, hc, hs⟩ := exists_compression_eq_ncrk (dsum L₁ L₂)
    set U₁ := U.map (LinearMap.funLeft K K (Sum.inl : n₁ → n₁ ⊕ n₂)) with hU₁
    set U₂ := U.map (LinearMap.funLeft K K (Sum.inr : n₂ → n₁ ⊕ n₂)) with hU₂
    set Y₁ := Y.comap (inlV (K := K) (m₁ := m₁) (m₂ := m₂)) with hY₁
    set Y₂ := Y.comap (inrV (K := K) (m₁ := m₁) (m₂ := m₂)) with hY₂
    have hc₁ : IsCompression L₁ U₁ Y₁ := by
      intro A hA u hu
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
      have h := hc _ (mem_dsum.mpr ⟨A, hA, 0, L₂.zero_mem, rfl⟩) v hv
      have e : inlV (A *ᵥ (v ∘ Sum.inl)) = Matrix.fromBlocks A 0 0 (0 : Matrix m₂ n₂ K) *ᵥ v := by
        rw [Matrix.fromBlocks_mulVec]
        ext (i | i) <;> simp [inlV]
      show inlV (A *ᵥ (v ∘ Sum.inl)) ∈ Y
      rw [e]
      exact h
    have hc₂ : IsCompression L₂ U₂ Y₂ := by
      intro B hB u hu
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
      have h := hc _ (mem_dsum.mpr ⟨0, L₁.zero_mem, B, hB, rfl⟩) v hv
      have e : inrV (B *ᵥ (v ∘ Sum.inr)) = Matrix.fromBlocks (0 : Matrix m₁ n₁ K) 0 0 B *ᵥ v := by
        rw [Matrix.fromBlocks_mulVec]
        ext (i | i) <;> simp [inrV]
      show inrV (B *ᵥ (v ∘ Sum.inr)) ∈ Y
      rw [e]
      exact h
    -- `dim U ≤ dim U₁ + dim U₂`
    have hUle : finrank K U ≤ finrank K U₁ + finrank K U₂ := by
      have hle : U ≤ sumSub U₁ U₂ := fun v hv =>
        (mem_sumSub).mpr ⟨Submodule.mem_map_of_mem hv, Submodule.mem_map_of_mem hv⟩
      have := Submodule.finrank_mono hle
      rwa [finrank_sumSub] at this
    -- `dim Y₁ + dim Y₂ ≤ dim Y`
    have hinjl : Function.Injective (inlV (K := K) (m₁ := m₁) (m₂ := m₂)) := by
      intro y z h
      funext i
      have := congrFun h (Sum.inl i)
      simpa [inlV] using this
    have hinjr : Function.Injective (inrV (K := K) (m₁ := m₁) (m₂ := m₂)) := by
      intro y z h
      funext i
      have := congrFun h (Sum.inr i)
      simpa [inrV] using this
    have hYle : finrank K Y₁ + finrank K Y₂ ≤ finrank K Y := by
      have hinf : Y₁.map inlV ⊓ Y₂.map inrV = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
        obtain ⟨y, -, rfl⟩ := Submodule.mem_map.mp hx1
        obtain ⟨z, -, hz⟩ := Submodule.mem_map.mp hx2
        rw [Submodule.mem_bot]
        have hy : y = 0 := by
          funext i
          have := congrFun hz (Sum.inl i)
          simpa [inlV, inrV] using this.symm
        rw [hy, map_zero]
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Y₁.map inlV) (Y₂.map inrV)
      rw [hinf, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective _ hinjl Y₁).finrank_eq,
        ← (Submodule.equivMapOfInjective _ hinjr Y₂).finrank_eq] at h1
      have hsup : Y₁.map inlV ⊔ Y₂.map inrV ≤ Y :=
        sup_le (Submodule.map_comap_le _ _) (Submodule.map_comap_le _ _)
      have := Submodule.finrank_mono hsup
      omega
    have h1 := ncrk_le_of_compression hc₁
    have h2 := ncrk_le_of_compression hc₂
    rw [Fintype.card_sum] at hs
    have := hU₁le U₁
    have := hU₂le U₂
    omega

end DSum

section Transfer

variable {K : Type} [Field K]

/-- Re-indexing the rows and columns of an `ℳ_d`-matrix (general version of `MLNC.Dim3.reidx`). -/
def reidxM {d : ℕ} {n : Fin d → ℕ} {α β α' β' : Type} (M : MLNC.MdMatrix K n α β) (eα : α ≃ α')
    (eβ : β ≃ β') : MLNC.MdMatrix K n α' β' :=
  fun a b j => M (eα.symm a) (eβ.symm b) j

theorem commRank_reidxM {d : ℕ} {n : Fin d → ℕ} {α β α' β' : Type} [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β'] (M : MLNC.MdMatrix K n α β) (eα : α ≃ α') (eβ : β ≃ β') :
    MLNC.commRank (reidxM M eα eβ) = MLNC.commRank M := by
  unfold MLNC.commRank
  have e : MLNC.generic (reidxM M eα eβ) = (MLNC.generic M).submatrix eα.symm eβ.symm := rfl
  rw [e, Matrix.rank_submatrix]

theorem partitionRank_reidxM {d : ℕ} {n : Fin d → ℕ} {α β α' β' : Type} [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β'] (M : MLNC.MdMatrix K n α β) (eα : α ≃ α') (eβ : β ≃ β') :
    MLNC.partitionRank (reidxM M eα eβ) = MLNC.partitionRank M := by
  have hpr : ∀ {γ δ γ' δ' : Type} [Fintype γ] [Fintype δ] [Fintype γ'] [Fintype δ']
      (N : MLNC.MdMatrix K n γ δ) (eγ : γ ≃ γ') (eδ : δ ≃ δ') {R : ℕ}
      (P : Fin R → MLNC.MdMatrix K n γ δ), (∀ l, MLNC.IsPR1 (P l)) → N = ∑ l, P l →
      MLNC.partitionRank (reidxM N eγ eδ) ≤ R := by
    intro γ δ γ' δ' _ _ _ _ N eγ eδ R P hP hN
    refine Nat.sInf_le ⟨fun l => reidxM (P l) eγ eδ, fun l => ?_, ?_⟩
    · obtain ⟨S, u, v, huv⟩ := hP l
      exact ⟨S, fun a => u (eγ.symm a), fun b => v (eδ.symm b), fun a b j => huv _ _ _⟩
    · funext a b j
      simp only [reidxM, hN, Finset.sum_apply]
  have hne : ∀ {γ δ : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] (N : MLNC.MdMatrix K n γ δ),
      {R | ∃ P : Fin R → MLNC.MdMatrix K n γ δ, (∀ l, MLNC.IsPR1 (P l)) ∧ N = ∑ l, P l}.Nonempty :=
    fun N => ⟨_, MLNC.Blowup.rowDecomp N⟩
  classical
  apply le_antisymm
  · obtain ⟨P, hP, hM⟩ := Nat.sInf_mem (hne M)
    exact hpr M eα eβ P hP hM
  · obtain ⟨P, hP, hM⟩ := Nat.sInf_mem (hne (reidxM M eα eβ))
    have h := hpr (reidxM M eα eβ) eα.symm eβ.symm P hP hM
    have e : reidxM (reidxM M eα eβ) eα.symm eβ.symm = M := by
      funext a b j
      simp [reidxM]
    rwa [e] at h

/-- The `K`-space spanned by the coefficient matrices of an `ℳ₁`-matrix of the MLNC record. -/
noncomputable def spanM {n : Fin 1 → ℕ} {c b : ℕ} (M : MLNC.MdMatrix K n (Fin c) (Fin b)) :
    Submodule K (Matrix (Fin c) (Fin b) K) :=
  Submodule.span K (Set.range fun k => (MLNC.coeffMats M k).map (algebraMap K K))

/-- `crk (span) = CR(M)` over an infinite field. -/
theorem crk_spanM [Infinite K] {n : Fin 1 → ℕ} {c b : ℕ} (M : MLNC.MdMatrix K n (Fin c) (Fin b)) :
    crk (spanM M) = MLNC.commRank M := by
  unfold spanM
  exact MLNCBridge.crk_span_eq (E := K) M

/-- `ncrk (span) = PR_K(M)` (MLNC field invariance, Paper III Lemma 2.1 for `ℳ₁`-matrices). -/
theorem ncrk_spanM {n : Fin 1 → ℕ} {c b : ℕ} (M : MLNC.MdMatrix K n (Fin c) (Fin b)) :
    ncrk (spanM M) = MLNC.partitionRank M := by
  unfold spanM
  rw [MLNCBridge.ncrk_span_eq]
  obtain ⟨h1, -⟩ := MLNC.lem_field_invariance K n c b M
  exact h1.symm

/-- **`X(2, 5)`** (Paper III), as the span of the coefficient matrices of the MLNC matrix `M_{2,1}`, re-indexed
by `Fin`. -/
noncomputable def Xsp (K : Type) [Field K] :
    Submodule K (Matrix (Fin (Fintype.card (Fin 1 → {T : Finset (Fin (2 * 2 + 1)) // T.card = 2 + 1})))
      (Fin (Fintype.card (Fin 1 → {S : Finset (Fin (2 * 2 + 1)) // S.card = 2}))) K) :=
  spanM (reidxM (MLNC.kronX K 2 1) (Fintype.equivFin _) (Fintype.equivFin _))

/-- `crk X(2, 5) = C(4, 2) = 6` over an infinite field. -/
theorem crk_Xsp (K : Type) [Field K] [Infinite K] : crk (Xsp K) = 6 := by
  rw [Xsp, crk_spanM, commRank_reidxM, (MLNC.thm_tight_ranks K 2 1 (by norm_num) (by norm_num)).2.1]
  decide

/-- `ncrk X(2, 5) = C(5, 2) = 10`. -/
theorem ncrk_Xsp (K : Type) [Field K] : ncrk (Xsp K) = 10 := by
  rw [Xsp, ncrk_spanM, partitionRank_reidxM, (MLNC.thm_tight_ranks K 2 1 (by norm_num) (by norm_num)).2.2]
  decide

end Transfer

/-- The MLNC three-generator spaces (`MLNC.thm_dim3_exact`): over every infinite field `K : Type` and for every
`r`, a space with `crk = r` and `ncrk = ⌊3r/2⌋`. -/
theorem exists_dim3_space (K : Type) [Field K] [Infinite K] (r : ℕ) :
    ∃ (c b : ℕ) (L : Submodule K (Matrix (Fin c) (Fin b) K)), crk L = r ∧ ncrk L = 3 * r / 2 := by
  obtain ⟨n, c, b, M, -, hc, hn⟩ := MLNC.thm_dim3_exact K r
  obtain ⟨h1, h2⟩ := MLNC.lem_field_invariance K n c b M
  refine ⟨c, b, spanM M, by rw [crk_spanM, hc], ?_⟩
  rw [ncrk_spanM, h1, h2]
  exact hn

/-- **`M(11) ≥ 17`** (Paper VI source note, line 58): over every infinite field `K : Type` there is a matrix space with
`crk = 11` and `ncrk = 17`, namely `X(2, 5) ⊕ L₅` with `L₅` the MLNC space `(Alt₃ ⊗ I₂) ⊕ E₁₁` (`crk 5`,
`ncrk 7`). -/
theorem exists_crk11_ncrk17 (K : Type) [Field K] [Infinite K] :
    ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule K (Matrix m n K)),
      crk L = 11 ∧ ncrk L = 17 := by
  obtain ⟨c, b, L5, hc5, hn5⟩ := exists_dim3_space K 5
  refine ⟨_, _, inferInstance, inferInstance, dsum (Xsp K) L5, ?_, ?_⟩
  · rw [crk_dsum, crk_Xsp, hc5]
  · rw [ncrk_dsum, ncrk_Xsp, hn5]

/-- **`M(12) ≥ 20`** (Paper VI, Theorem 1.2(1), lower bound): `X(2, 5) ⊕ X(2, 5)` has
`crk = 12` and `ncrk = 20` over every infinite field `K : Type`. -/
theorem exists_crk12_ncrk20 (K : Type) [Field K] [Infinite K] :
    ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule K (Matrix m n K)),
      crk L = 12 ∧ ncrk L = 20 :=
  ⟨_, _, inferInstance, inferInstance, dsum (Xsp K) (Xsp K), by rw [crk_dsum, crk_Xsp],
    by rw [ncrk_dsum, ncrk_Xsp]⟩

/-- **`M(13) ≥ 21`** (Paper VI, Theorem 1.2(1), lower bound): `X(2, 5) ⊕ X(2, 5) ⊕ E₁₁` has
`crk = 13` and `ncrk = 21` over every infinite field `K : Type`. -/
theorem exists_crk13_ncrk21 (K : Type) [Field K] [Infinite K] :
    ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule K (Matrix m n K)),
      crk L = 13 ∧ ncrk L = 21 := by
  obtain ⟨c, b, L1, hc1, hn1⟩ := exists_dim3_space K 1
  refine ⟨_, _, inferInstance, inferInstance, dsum (dsum (Xsp K) (Xsp K)) L1, ?_, ?_⟩
  · rw [crk_dsum, crk_dsum, crk_Xsp, hc1]
  · rw [ncrk_dsum, ncrk_dsum, ncrk_Xsp, hn1]

/-- A witness over every infinite field bounds Paper III's `M(r)` (`Mmax`) from below. -/
theorem le_Mmax_of_exists {r s : ℕ}
    (h : ∀ (K : Type) [Field K] [Infinite K], ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n)
      (L : Submodule K (Matrix m n K)), crk L = r ∧ ncrk L = s) : s ≤ Mmax r := by
  have hbdd : BddAbove {s | ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (m n : Type) (_ : Fintype m)
      (_ : Fintype n) (L : Submodule K (Matrix m n K)), crk L = r ∧ ncrk L = s} := by
    refine ⟨2 * r, ?_⟩
    rintro _ ⟨K, _, _, m, n, _, _, L, hc, rfl⟩
    have h := ncrk_le_two_mul_sub_popcount L
    rw [hc] at h
    omega
  obtain ⟨m, n, hm, hn, L, hc, hL⟩ := h (AlgebraicClosure ℚ)
  exact le_csSup hbdd ⟨AlgebraicClosure ℚ, inferInstance, inferInstance, m, n, hm, hn, L, hc, hL⟩

/-- **`M(11) ≥ 17`** for Paper III's `M(r)` (`Mmax`). -/
theorem seventeen_le_Mmax_eleven : 17 ≤ Mmax 11 :=
  le_Mmax_of_exists fun K _ _ => exists_crk11_ncrk17 K

/-- **`M(12) ≥ 20`** for Paper III's `M(r)` (`Mmax`). -/
theorem twenty_le_Mmax_twelve : 20 ≤ Mmax 12 :=
  le_Mmax_of_exists fun K _ _ => exists_crk12_ncrk20 K

/-- **`M(13) ≥ 21`** for Paper III's `M(r)` (`Mmax`). -/
theorem twentyone_le_Mmax_thirteen : 21 ≤ Mmax 13 :=
  le_Mmax_of_exists fun K _ _ => exists_crk13_ncrk21 K

/-- **`M(11) = 17`** (Theorem 1.1(2)) for Paper III's `M(r)`, given `M(5) ≤ 7` over every algebraically closed
field `K : Type`. -/
theorem Mmax_eleven_eq (h5 : ∀ (K : Type) [Field K] [IsAlgClosed K], Base5 K) : Mmax 11 = 17 :=
  le_antisymm (Mmax_eleven_le h5) seventeen_le_Mmax_eleven

/-- **`M(11) = 17` over a single infinite field `K`**, given `M(5) ≤ 7` over `K`: every space with `crk = 11` has
`ncrk ≤ 17`, and some space has `crk = 11`, `ncrk = 17`. -/
theorem ncrk_eleven_exact (K : Type) [Field K] [Infinite K] (h5 : Base5 K) :
    (∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)), crk L = 11 → ncrk L ≤ 17) ∧
      ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule K (Matrix m n K)),
        crk L = 11 ∧ ncrk L = 17 :=
  ⟨fun _ _ _ _ L hL => ncrk_le_17 h5 L hL, exists_crk11_ncrk17 K⟩

end PaperVI
