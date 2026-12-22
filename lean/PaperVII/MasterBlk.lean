/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.MasterAux

/-!
# Block compressions: lifting compressions of a block to the whole space

For `L ⊆ Mat_{(α ⊕ β) × (γ ⊕ δ)}` whose bottom-right block `β × δ` vanishes:
* `ncrk_le_card_add_ncrk_tr`: covering the columns `γ` and compressing the top-right block `α × δ` gives
  `ncrk L ≤ |γ| + ncrk L₁₂`.
* `ncrk_le_card_add_ncrk_bl`: covering the rows `α` and compressing the bottom-left block `β × γ` gives
  `ncrk L ≤ |α| + ncrk L₂₁`.

Also `ncrk_le_card_height` (`ncrk L ≤` the number of rows) and `subLin_comp`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVII

variable {K : Type*} [Field K]

@[simp] lemma subLin_apply {ι κ ι' κ' : Type*} (f : ι' → ι) (g : κ' → κ) (X : Matrix ι κ K) (i : ι') (j : κ') :
    subLin (K := K) f g X i j = X (f i) (g j) := rfl

lemma subLin_comp {ι κ ι' κ' ι'' κ'' : Type*} (f : ι' → ι) (g : κ' → κ) (f' : ι'' → ι') (g' : κ'' → κ') :
    (subLin (K := K) f' g').comp (subLin f g) = subLin (f ∘ f') (g ∘ g') := by
  ext X i j
  rfl

lemma map_subLin_map {ι κ ι' κ' ι'' κ'' : Type*} (L : Submodule K (Matrix ι κ K)) (f : ι' → ι) (g : κ' → κ)
    (f' : ι'' → ι') (g' : κ'' → κ') :
    (L.map (subLin f g)).map (subLin f' g') = L.map (subLin (f ∘ f') (g ∘ g')) := by
  rw [← Submodule.map_comp, subLin_comp]

lemma mulVec_sum_apply {α γ δ : Type*} [Fintype γ] [Fintype δ] (X : Matrix α (γ ⊕ δ) K)
    (u : γ ⊕ δ → K) (i : α) :
    (X *ᵥ u) i = (∑ c, X i (Sum.inl c) * u (Sum.inl c)) + ∑ d, X i (Sum.inr d) * u (Sum.inr d) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- `ncrk L` is at most the number of rows. -/
lemma ncrk_le_card_height {m n : Type*} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) :
    ncrk L ≤ Fintype.card m := by
  have h := ncrk_le_of_compression (L := L) (U := ⊤) (Y := ⊤) (fun _ _ _ _ => Submodule.mem_top)
  rw [finrank_top, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Nat.sub_self, add_zero] at h
  exact h

section Lift

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Cover the columns `γ` and compress the top-right block. -/
theorem ncrk_le_card_add_ncrk_tr (L : Submodule K (Matrix (α ⊕ β) (γ ⊕ δ) K))
    (hz : ∀ X ∈ L, ∀ i j, X (Sum.inr i) (Sum.inr j) = 0) :
    ncrk L ≤ Fintype.card γ + ncrk (L.map (subLin Sum.inl Sum.inr)) := by
  classical
  obtain ⟨U', Y', hc', hs'⟩ := exists_compression_eq_ncrk (L.map (subLin (K := K) (Sum.inl : α → α ⊕ β)
    (Sum.inr : δ → γ ⊕ δ)))
  have hc : IsCompression L (sumSub ⊥ U') (sumSub Y' ⊥) := by
    intro X hX u hu
    rw [mem_sumSub] at hu ⊢
    obtain ⟨hu1, hu2⟩ := hu
    have hu1' : ∀ c, u (Sum.inl c) = 0 := fun c => congrFun ((Submodule.mem_bot K).mp hu1) c
    constructor
    · have hmem : subLin Sum.inl Sum.inr X ∈ L.map (subLin (K := K) (Sum.inl : α → α ⊕ β)
          (Sum.inr : δ → γ ⊕ δ)) := Submodule.mem_map_of_mem hX
      have h := hc' _ hmem _ hu2
      convert h using 1
      ext i
      simp only [Function.comp_apply, mulVec_sum_apply, hu1', mul_zero, Finset.sum_const_zero,
        zero_add]
      simp [Matrix.mulVec, dotProduct]
    · rw [Submodule.mem_bot]
      ext i
      simp [mulVec_sum_apply, hu1', hz X hX]
  have h := ncrk_le_of_compression hc
  rw [finrank_sumSub, finrank_sumSub, finrank_bot, finrank_bot, Fintype.card_sum] at h
  have hU' : finrank K U' ≤ Fintype.card δ := by
    have := Submodule.finrank_le U'
    rwa [Module.finrank_fintype_fun_eq_card] at this
  omega

/-- Cover the rows `α` and compress the bottom-left block. -/
theorem ncrk_le_card_add_ncrk_bl (L : Submodule K (Matrix (α ⊕ β) (γ ⊕ δ) K))
    (hz : ∀ X ∈ L, ∀ i j, X (Sum.inr i) (Sum.inr j) = 0) :
    ncrk L ≤ Fintype.card α + ncrk (L.map (subLin Sum.inr Sum.inl)) := by
  classical
  obtain ⟨U', Y', hc', hs'⟩ := exists_compression_eq_ncrk (L.map (subLin (K := K) (Sum.inr : β → α ⊕ β)
    (Sum.inl : γ → γ ⊕ δ)))
  have hc : IsCompression L (sumSub U' ⊤) (sumSub ⊤ Y') := by
    intro X hX u hu
    rw [mem_sumSub] at hu ⊢
    obtain ⟨hu1, -⟩ := hu
    refine ⟨Submodule.mem_top, ?_⟩
    have hmem : subLin Sum.inr Sum.inl X ∈ L.map (subLin (K := K) (Sum.inr : β → α ⊕ β)
        (Sum.inl : γ → γ ⊕ δ)) := Submodule.mem_map_of_mem hX
    have h := hc' _ hmem _ hu1
    convert h using 1
    ext i
    simp only [Function.comp_apply, mulVec_sum_apply, hz X hX, zero_mul, Finset.sum_const_zero,
      add_zero]
    simp [Matrix.mulVec, dotProduct]
  have h := ncrk_le_of_compression hc
  rw [finrank_sumSub, finrank_sumSub, finrank_top, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h
  have hU' : finrank K U' ≤ Fintype.card γ := by
    have := Submodule.finrank_le U'
    rwa [Module.finrank_fintype_fun_eq_card] at this
  omega

end Lift

end PaperVII
