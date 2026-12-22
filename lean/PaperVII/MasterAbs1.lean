/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.Adapt

/-!
# Auxiliary lemmas for the basis-free form of Proposition 2.2

* `Realized K c s`: some matrix space over `K` has `crk = c` and `ncrk = s`.
* `diag_mul_mul`, `map_sub21_transport`, `map_sub12r_transport`: blocks of a block-diagonal transport.
* In the coordinates of `MasterSchur`:
  - `cover_QQ` is the covering bound `ncrk Q_Q ≤ |C_unc| + |C₁| + |J₁'|`;
  - `comp_kab` is the `(k + a, b)`-compression, together with a member whose image of the uncovered columns has
    dimension at least `crk Q₀,₁₂`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

variable {K : Type*} [Field K]

/-- Some matrix space over `K` has `crk = c` and `ncrk = s`. -/
def Realized (K : Type*) [Field K] (c s : ℕ) : Prop :=
  ∃ (p q : Type) (_ : Fintype p) (_ : Fintype q) (M : Submodule K (Matrix p q K)), crk M = c ∧ ncrk M = s

lemma realized {p q : Type} [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)) :
    Realized K (crk M) (ncrk M) := ⟨p, q, inferInstance, inferInstance, M, rfl, rfl⟩

section Blocks

variable {α β γ δ α' β' γ' δ' : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

lemma diag_mul_mul (D1 : Matrix α' α K) (D2 : Matrix β' β K) (E1 : Matrix γ γ' K) (E2 : Matrix δ δ' K)
    (X : Matrix (α ⊕ β) (γ ⊕ δ) K) :
    Matrix.fromBlocks D1 0 0 D2 * X * Matrix.fromBlocks E1 0 0 E2 =
      Matrix.fromBlocks (D1 * X.toBlocks₁₁ * E1) (D1 * X.toBlocks₁₂ * E2) (D2 * X.toBlocks₂₁ * E1)
        (D2 * X.toBlocks₂₂ * E2) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

/-- The bottom-left block of a block-diagonal transport. -/
lemma map_sub21_transport (D1 : Matrix α' α K) (D2 : Matrix β' β K) (E1 : Matrix γ γ' K)
    (E2 : Matrix δ δ' K) (Q : Submodule K (Matrix (α ⊕ β) (γ ⊕ δ) K)) :
    (transport (Matrix.fromBlocks D1 0 0 D2) (Matrix.fromBlocks E1 0 0 E2) Q).map
        (subLin Sum.inr Sum.inl) = transport D2 E1 (Q.map (subLin Sum.inr Sum.inl)) := by
  ext Z
  simp only [Submodule.mem_map, mem_transport]
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    refine ⟨subLin Sum.inr Sum.inl X, ⟨X, hX, rfl⟩, ?_⟩
    rw [diag_mul_mul]
    ext i j
    rfl
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    refine ⟨_, ⟨X, hX, rfl⟩, ?_⟩
    rw [diag_mul_mul]
    ext i j
    rfl

/-- The block "second part of the first row block × second column block" of a nested block-diagonal
transport. -/
lemma map_sub12r_transport {ρ σ' : Type*} [Fintype ρ] [Fintype σ'] [DecidableEq ρ]
    (G : Matrix σ' β K) (D2 : Matrix β' γ K) (E1 : Matrix (ρ ⊕ β) γ' K) (E2 : Matrix δ δ' K)
    (Q : Submodule K (Matrix ((ρ ⊕ β) ⊕ γ) ((ρ ⊕ β) ⊕ δ) K)) :
    (transport (Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix ρ ρ K) 0 0 G) 0 0 D2)
        (Matrix.fromBlocks E1 0 0 E2) Q).map (subLin (fun c => Sum.inl (Sum.inr c)) Sum.inr) =
      transport G E2 (Q.map (subLin (fun c => Sum.inl (Sum.inr c)) Sum.inr)) := by
  ext Z
  simp only [Submodule.mem_map, mem_transport]
  have key : ∀ X : Matrix ((ρ ⊕ β) ⊕ γ) ((ρ ⊕ β) ⊕ δ) K,
      subLin (K := K) (fun c => Sum.inl (Sum.inr c)) Sum.inr
        (Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix ρ ρ K) 0 0 G) 0 0 D2 * X *
          Matrix.fromBlocks E1 0 0 E2) =
        G * subLin (fun c => Sum.inl (Sum.inr c)) Sum.inr X * E2 := by
    intro X
    rw [diag_mul_mul]
    ext i j
    simp only [subLin_apply, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Fintype.sum_sum_type, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.toBlocks₁₂, Matrix.of_apply]
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨subLin _ _ X, ⟨X, hX, rfl⟩, (key X).symm⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨_, ⟨X, hX, rfl⟩, key X⟩

end Blocks

section Coords

variable {Cu C1 C2 Rc Ru J1 J2 : Type} [Fintype Cu] [Fintype C1] [Fintype C2] [Fintype Rc] [Fintype Ru]
  [Fintype J1] [Fintype J2] [DecidableEq Cu] [DecidableEq C1] [DecidableEq C2] [DecidableEq Rc]
  [DecidableEq Ru] [DecidableEq J1] [DecidableEq J2]

omit [Fintype Rc] [Fintype Ru] [DecidableEq Cu] [DecidableEq C1] [DecidableEq C2] [DecidableEq Rc]
  [DecidableEq Ru] [DecidableEq J1] [DecidableEq J2] in
/-- **Covering bound**: covering the rows `C_unc ⊔ C₁` and the columns `J₁'` compresses `Q_Q`, because
`Q_c,₂₂ = 0`. -/
theorem cover_QQ
    (Q₀ : Submodule K (Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru)) ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) K))
    (hQcz : ∀ X ∈ Q₀, ∀ (i : C2) (j : J2), X (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j)) = 0) :
    ncrk (Q₀.map blkQQ) ≤ Fintype.card Cu + Fintype.card C1 + Fintype.card J1 := by
  classical
  have hc : IsCompression (Q₀.map blkQQ) (sumSub ⊥ ⊤) (sumSub ⊤ (sumSub ⊤ ⊥)) := by
    rintro _ ⟨X, hX, rfl⟩ u hu
    rw [mem_sumSub] at hu
    obtain ⟨hu1, -⟩ := hu
    have hu1' : ∀ j, u (Sum.inl j) = 0 := fun j => congrFun ((Submodule.mem_bot K).mp hu1) j
    rw [mem_sumSub]
    refine ⟨Submodule.mem_top, ?_⟩
    rw [mem_sumSub]
    refine ⟨Submodule.mem_top, ?_⟩
    rw [Submodule.mem_bot]
    funext c
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hu1', hQcz X hX]
  have h := ncrk_le_of_compression hc
  rw [finrank_sumSub, finrank_sumSub, finrank_sumSub, finrank_bot, finrank_top, finrank_top, finrank_top,
    finrank_bot] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h
  omega

omit [DecidableEq Rc] [DecidableEq Ru] [DecidableEq J1] [DecidableEq J2] in
/-- **The `(k + a, b)`-compression** in the coordinates of `MasterSchur`. Its dimensions are
`(|C| + |R_cov|, |C_cov|)`, and some member maps the uncovered columns onto a space of dimension
`≥ crk Q₀,₁₂`. -/
theorem comp_kab [Infinite K]
    {Q₀ : Submodule K (Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru)) ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) K)}
    (hB0 : Matrix.fromBlocks 1 0 0 0 ∈ Q₀) (hcrk : crk Q₀ ≤ Fintype.card (Cu ⊕ (C1 ⊕ C2)))
    (hRz : ∀ X ∈ Q₀, ∀ (i : Ru) (j : Cu), X (Sum.inr (Sum.inr i)) (Sum.inl (Sum.inl j)) = 0) :
    ∃ (U : Submodule K ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2) → K))
      (Y : Submodule K ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru) → K)), IsCompression Q₀ U Y ∧
      finrank K Y = Fintype.card Cu + (Fintype.card C1 + Fintype.card C2) + Fintype.card Rc ∧
      Fintype.card ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) - finrank K U = Fintype.card C1 + Fintype.card C2 ∧
      ∃ X ∈ Q₀, crk (Q₀.map blkQ012) ≤ finrank K (U.map X.mulVecLin) := by
  classical
  have hS : ∀ X ∈ Q₀, ∀ (i : Rc ⊕ Ru) (j : J1 ⊕ J2), X (Sum.inr i) (Sum.inr j) = 0 := fun X hX i j => by
    have := congrFun (congrFun (block_core_gen hB0 hcrk hX).1 i) j
    simpa [Matrix.toBlocks₂₂] using this
  set U : Submodule K ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2) → K) := sumSub (sumSub ⊤ ⊥) ⊤ with hU
  set Y : Submodule K ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru) → K) := sumSub ⊤ (sumSub ⊤ ⊥) with hY
  have hc : IsCompression Q₀ U Y := by
    intro X hX u hu
    rw [hU, mem_sumSub] at hu
    rw [hY, mem_sumSub]
    rw [mem_sumSub] at hu
    obtain ⟨⟨-, hu0⟩, -⟩ := hu
    have hu0' : ∀ c, u (Sum.inl (Sum.inr c)) = 0 := fun c => congrFun ((Submodule.mem_bot K).mp hu0) c
    refine ⟨Submodule.mem_top, ?_⟩
    rw [mem_sumSub]
    refine ⟨Submodule.mem_top, ?_⟩
    rw [Submodule.mem_bot]
    funext r
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hu0', hRz X hX, hS X hX]
  refine ⟨U, Y, hc, ?_, ?_, ?_⟩
  · rw [hY, finrank_sumSub, finrank_sumSub, finrank_top, finrank_top, finrank_bot]
    simp [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
  · rw [hU, finrank_sumSub, finrank_sumSub, finrank_top, finrank_top, finrank_bot]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
    omega
  · obtain ⟨A, hA, hAr⟩ := exists_rank_eq_crk (Q₀.map (blkQ012 (K := K) (Cu := Cu) (C1 := C1)
      (C2 := C2) (Rc := Rc) (Ru := Ru) (J1 := J1) (J2 := J2)))
    obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.mp hA
    refine ⟨X, hX, ?_⟩
    rw [← hAr]
    set π : ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru) → K) →ₗ[K] ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc → K) :=
      LinearMap.funLeft K K (Sum.map id Sum.inl) with hπ
    have hle : LinearMap.range (blkQ012 X).mulVecLin ≤ (U.map X.mulVecLin).map π := by
      rintro _ ⟨v, rfl⟩
      refine ⟨X *ᵥ Sum.elim (Sum.elim (v ∘ Sum.inl) 0) (v ∘ Sum.inr), ⟨_, ?_, rfl⟩, ?_⟩
      · show _ ∈ sumSub (sumSub ⊤ ⊥) ⊤
        rw [mem_sumSub, mem_sumSub]
        refine ⟨⟨Submodule.mem_top, ?_⟩, Submodule.mem_top⟩
        rw [Submodule.mem_bot]
        funext c
        rfl
      · funext i
        simp [hπ, LinearMap.funLeft_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_map_le π (U.map X.mulVecLin)
    unfold Matrix.rank
    omega

end Coords

end PaperVII
