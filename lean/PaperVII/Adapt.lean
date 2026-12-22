/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.MasterSchur

/-!
# Changes of basis: adapted bases and pulling compressions back

* `exists_adapted`: for `U ⊆ K^ι` there is an invertible `G : K^{Fin dim U ⊕ Fin b} → K^ι` whose first coordinates
  span `U`.
* `Pulls Q' Q`: every compression of `Q'` comes from a compression of `Q` with the same dimensions, and the
  dimensions `dim X(U)` of members correspond.
* `pulls_transport`: `transport D E Q` pulls back to `Q` for two-sided invertible `D`, `E`.
* `card_eq_of_mul_eq_one`: a two-sided invertible rectangular matrix forces equal cardinalities.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

variable {K : Type*} [Field K]

/-- **Adapted basis** for a subspace `U ⊆ K^ι`. -/
theorem exists_adapted {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Submodule K (ι → K)) :
    ∃ (b : ℕ) (G : Matrix ι (Fin (finrank K U) ⊕ Fin b) K) (G' : Matrix (Fin (finrank K U) ⊕ Fin b) ι K),
      G * G' = 1 ∧ G' * G = 1 ∧ finrank K U + b = Fintype.card ι ∧
      (∀ v : Fin (finrank K U) → K, G *ᵥ Sum.elim v 0 ∈ U) ∧
      (∀ u ∈ U, ∀ j, (G' *ᵥ u) (Sum.inr j) = 0) := by
  classical
  obtain ⟨W, hW⟩ := U.exists_isCompl
  let bb : Basis (Fin (finrank K U) ⊕ Fin (finrank K W)) K (ι → K) :=
    ((Module.finBasis K U).prod (Module.finBasis K W)).map (Submodule.prodEquivOfIsCompl U W hW)
  have h1 : bb.equivFun.symm.toLinearMap.comp bb.equivFun.toLinearMap = LinearMap.id := by
    ext x; simp
  have h2 : bb.equivFun.toLinearMap.comp bb.equivFun.symm.toLinearMap = LinearMap.id := by
    ext x; simp
  refine ⟨finrank K W, LinearMap.toMatrix' bb.equivFun.symm.toLinearMap,
    LinearMap.toMatrix' bb.equivFun.toLinearMap, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, h1, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, h2, LinearMap.toMatrix'_id]
  · have := Submodule.finrank_add_eq_of_isCompl hW
    rwa [Module.finrank_fintype_fun_eq_card] at this
  · intro v
    rw [LinearMap.toMatrix'_mulVec]
    simp only [LinearEquiv.coe_coe, Basis.equivFun_symm_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    rcases s with i | j
    · refine Submodule.smul_mem _ _ ?_
      simp [bb, Basis.map_apply, Submodule.coe_prodEquivOfIsCompl']
    · simp
  · intro u hu j
    rw [LinearMap.toMatrix'_mulVec]
    have hu' : u = ((⟨u, hu⟩ : ↥U) : ι → K) := rfl
    simp only [LinearEquiv.coe_coe, Basis.equivFun_apply, bb, Basis.map_repr, LinearEquiv.trans_apply]
    rw [hu', Submodule.prodEquivOfIsCompl_symm_apply_left U W hW (⟨u, hu⟩ : ↥U), Basis.prod_repr_inr]
    simp

/-- A two-sided invertible rectangular matrix forces equal cardinalities. -/
lemma card_eq_of_mul_eq_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {E : Matrix m n K} {E' : Matrix n m K} (h1 : E * E' = 1) (h2 : E' * E = 1) :
    Fintype.card m = Fintype.card n := by
  have a := Matrix.rank_one (R := K) (n := m)
  have b := Matrix.rank_one (R := K) (n := n)
  rw [← h1] at a
  rw [← h2] at b
  have c := (Matrix.rank_mul_le_left E E').trans (Matrix.rank_le_card_width E)
  have d := (Matrix.rank_mul_le_left E' E).trans (Matrix.rank_le_card_width E')
  omega

/-- `Q'` **pulls back to** `Q`: compressions of `Q'` come from compressions of `Q` with the same dimensions, and
member dimensions `dim X(U)` correspond. -/
def Pulls {m n m' n' : Type*} (Q' : Submodule K (Matrix m' n' K)) (Q : Submodule K (Matrix m n K)) [Fintype n]
    [Fintype n'] : Prop :=
  ∀ (U : Submodule K (n' → K)) (Y : Submodule K (m' → K)), IsCompression Q' U Y →
    ∃ (U'' : Submodule K (n → K)) (Y'' : Submodule K (m → K)), IsCompression Q U'' Y'' ∧
      finrank K U'' = finrank K U ∧ finrank K Y'' = finrank K Y ∧
      ∀ X' ∈ Q', ∃ X ∈ Q, finrank K (U.map X'.mulVecLin) = finrank K (U''.map X.mulVecLin)

lemma Pulls.trans {m n m' n' m'' n'' : Type*} [Fintype n] [Fintype n'] [Fintype n'']
    {Q'' : Submodule K (Matrix m'' n'' K)} {Q' : Submodule K (Matrix m' n' K)} {Q : Submodule K (Matrix m n K)}
    (h₁ : Pulls Q'' Q') (h₂ : Pulls Q' Q) : Pulls Q'' Q := by
  intro U Y hc
  obtain ⟨U', Y', hc', hU', hY', hX'⟩ := h₁ U Y hc
  obtain ⟨U'', Y'', hc'', hU'', hY'', hX''⟩ := h₂ U' Y' hc'
  refine ⟨U'', Y'', hc'', hU''.trans hU', hY''.trans hY', fun X hX => ?_⟩
  obtain ⟨X', hX'm, e1⟩ := hX' X hX
  obtain ⟨X'', hX''m, e2⟩ := hX'' X' hX'm
  exact ⟨X'', hX''m, e1.trans e2⟩

/-- **Transports pull back.** -/
theorem pulls_transport {m n m₀ n₀ : Type*} [Fintype m] [Fintype n] [Fintype m₀] [Fintype n₀]
    [DecidableEq m] [DecidableEq n] [DecidableEq m₀] [DecidableEq n₀]
    {D : Matrix m₀ m K} {D' : Matrix m m₀ K} {E : Matrix n n₀ K} {E' : Matrix n₀ n K}
    (hD : D' * D = 1) (hD2 : D * D' = 1) (hE : E * E' = 1) (hE2 : E' * E = 1)
    (Q : Submodule K (Matrix m n K)) : Pulls (transport D E Q) Q := by
  intro U Y hc
  have h := comp_transport (P := D') hE2 hc
  rw [transport_transport hD hE] at h
  refine ⟨U.map E.mulVecLin, Y.map D'.mulVecLin, h, finrank_map_mulVecLin hE2 U,
    finrank_map_mulVecLin hD2 Y, ?_⟩
  intro X' hX'
  obtain ⟨B, hB, rfl⟩ := mem_transport.mp hX'
  refine ⟨B, hB, ?_⟩
  have e : U.map (D * B * E).mulVecLin = ((U.map E.mulVecLin).map B.mulVecLin).map D.mulVecLin := by
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, Submodule.map_comp, Submodule.map_comp]
  rw [e]
  exact finrank_map_mulVecLin hD _

end PaperVII
