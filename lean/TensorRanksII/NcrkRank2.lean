/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.NcrkPopcount
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Matrix spaces of rank at most 2 (`main.tex` Lemma `lem:rank2-class`, lines 409–448)

We work with a normalised space `L ⊆ Mat_{(2 + m') × (2 + n')}(K)` over an infinite field, with
`diag(I_2, 0) ∈ L` and `crk L ≤ 2`, and write `B = [[P, Q], [R, S]]`. This file proves the parts of
the classification of rank-`≤ 2` spaces used in Theorem 1.4(2):

* `ncrk_le_two_of_colLine`: if all columns of all `Q(B)` lie on one line `K ∙ x`, then `L` has a
  `(1, 1)`-compression or a smaller one, so `ncrk L ≤ 2` (Type `(1, 1)`, `main.tex` line 433);
* `colLine_of_kerLine`: if all `R(B)` kill a common nonzero `x ∈ K²` (and `R ≢ 0`), then all columns
  of all `Q(B)` lie on `K ∙ x` ("symmetrically", `main.tex` line 433);

and, in the remaining primitive case (`main.tex` lines 435–447), the facts about the primitive
`Alt₃` type that the proof of Theorem 1.4(2) uses.
-/

open scoped BigOperators Matrix
open Module

namespace TensorRanksII

section Helpers

variable {K : Type*} [Field K]

/-- `z ↦ c ⬝ᵥ z` as a linear functional. -/
def dotL {ι : Type*} [Fintype ι] (c : ι → K) : (ι → K) →ₗ[K] K where
  toFun z := c ⬝ᵥ z
  map_add' a b := dotProduct_add c a b
  map_smul' t a := dotProduct_smul t c a

/-- `M ↦ M *ᵥ e` as a linear map. -/
def mulVecRight {m n : Type*} [Fintype n] (e : n → K) : Matrix m n K →ₗ[K] (m → K) where
  toFun M := M *ᵥ e
  map_add' M N := Matrix.add_mulVec M N e
  map_smul' t M := Matrix.smul_mulVec t M e

/-- `M ↦ c ᵥ* M` as a linear map. -/
def vecMulLeft {m n : Type*} [Fintype m] (c : m → K) : Matrix m n K →ₗ[K] (n → K) where
  toFun M := c ᵥ* M
  map_add' M N := Matrix.vecMul_add M N c
  map_smul' t M := Matrix.vecMul_smul c t M

/-- `B ↦ P(B)`, the top-left block. -/
def blkP {r : ℕ} {m' n' : Type*} : Matrix (Fin r ⊕ m') (Fin r ⊕ n') K →ₗ[K] Matrix (Fin r) (Fin r) K where
  toFun B := B.toBlocks₁₁
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- The functional `z ↦ x₀ z₁ − x₁ z₀` on `K²`; for `x ≠ 0` its kernel is `K ∙ x`. -/
def cross2 (x : Fin 2 → K) : (Fin 2 → K) →ₗ[K] K where
  toFun z := x 0 * z 1 - x 1 * z 0
  map_add' a b := by simp only [Pi.add_apply]; ring
  map_smul' t a := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma cross2_apply (x z : Fin 2 → K) : cross2 x z = x 0 * z 1 - x 1 * z 0 := rfl

lemma cross2_self (x : Fin 2 → K) : cross2 x x = 0 := by rw [cross2_apply]; ring

lemma mem_span_of_cross2_eq_zero {x z : Fin 2 → K} (hx : x ≠ 0) (h : cross2 x z = 0) :
    z ∈ K ∙ x := by
  rw [cross2_apply] at h
  rw [Submodule.mem_span_singleton]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h1; apply hx; ext i; fin_cases i
      · exact h0
      · exact h1
    have hz0 : z 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    refine ⟨z 1 / x 1, ?_⟩
    ext i; fin_cases i
    · show z 1 / x 1 * x 0 = z 0
      rw [h0, mul_zero, hz0]
    · show z 1 / x 1 * x 1 = z 1
      field_simp
  · refine ⟨z 0 / x 0, ?_⟩
    ext i; fin_cases i
    · show z 0 / x 0 * x 0 = z 0
      field_simp
    · show z 0 / x 0 * x 1 = z 1
      rw [div_mul_eq_mul_div, div_eq_iff h0]
      linear_combination -h

lemma exists_cross2_eq_one {x : Fin 2 → K} (hx : x ≠ 0) : ∃ y, cross2 x y = 1 := by
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h1; apply hx; ext i; fin_cases i
      · exact h0
      · exact h1
    refine ⟨![-(x 1)⁻¹, 0], ?_⟩
    rw [cross2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · refine ⟨![0, (x 0)⁻¹], ?_⟩
    rw [cross2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

lemma dot2 (a b : Fin 2 → K) : a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- A coordinate functional for a line: `c ⬝ᵥ v = 1` and `y = (c ⬝ᵥ y) • v` on `K ∙ v`. -/
lemma exists_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → K} (hv : v ≠ 0) :
    ∃ c : ι → K, c ⬝ᵥ v = 1 ∧ ∀ y ∈ K ∙ v, y = (c ⬝ᵥ y) • v := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  refine ⟨Pi.single i₀ (v i₀)⁻¹, ?_, ?_⟩
  · rw [single_dotProduct]; exact inv_mul_cancel₀ hi₀
  · intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [dotProduct_smul, single_dotProduct, inv_mul_cancel₀ hi₀, smul_eq_mul, mul_one]

lemma exists_mulVec_ne_zero {p q : Type*} [Fintype q] [DecidableEq q] {M : Matrix p q K}
    (h : M ≠ 0) : ∃ y, M *ᵥ y ≠ 0 := by
  by_contra h'
  push Not at h'
  apply h
  ext i j
  have := congrFun (h' (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

lemma eq_zero_of_mulVec_eq_zero {p q : Type*} [Fintype q] [DecidableEq q] {M : Matrix p q K}
    (h : ∀ y, M *ᵥ y = 0) : M = 0 := by
  by_contra hM
  obtain ⟨y, hy⟩ := exists_mulVec_ne_zero hM
  exact hy (h y)

lemma le_rank_of_linearIndependent {p q : Type*} [Fintype p] [Fintype q] {k : ℕ}
    (B : Matrix p q K) (x : Fin k → q → K) (h : LinearIndependent K fun i => B *ᵥ x i) :
    k ≤ B.rank := by
  have hle : Submodule.span K (Set.range fun i => B *ᵥ x i) ≤ LinearMap.range B.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨x i, rfl⟩
  have := Submodule.finrank_mono hle
  rw [finrank_span_eq_card h, Fintype.card_fin] at this
  exact this

lemma two_le_rank_of_det {p q : Type*} [Fintype p] [Fintype q] (B : Matrix p q K)
    (f : Fin 2 → p) (g : Fin 2 → q) (h : (B.submatrix f g).det ≠ 0) : 2 ≤ B.rank := by
  have h1 := Matrix.rank_of_det_ne_zero h
  rw [Fintype.card_fin] at h1
  rw [← h1]
  exact Matrix.rank_submatrix_le _ _ _

lemma three_le_rank_of_det {p q : Type*} [Fintype p] [Fintype q] (B : Matrix p q K)
    (f : Fin 3 → p) (g : Fin 3 → q) (h : (B.submatrix f g).det ≠ 0) : 3 ≤ B.rank := by
  have h1 := Matrix.rank_of_det_ne_zero h
  rw [Fintype.card_fin] at h1
  rw [← h1]
  exact Matrix.rank_submatrix_le _ _ _

lemma mulVec_sumElim {α β γ δ : Type*} [Fintype γ] [Fintype δ] (B : Matrix (α ⊕ β) (γ ⊕ δ) K)
    (a : γ → K) (b : δ → K) :
    B *ᵥ Sum.elim a b = Sum.elim (B.toBlocks₁₁ *ᵥ a + B.toBlocks₁₂ *ᵥ b)
      (B.toBlocks₂₁ *ᵥ a + B.toBlocks₂₂ *ᵥ b) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]

lemma sumElim_zero_zero {α β : Type*} : (Sum.elim 0 0 : α ⊕ β → K) = 0 := by
  funext x; rcases x with x | x <;> rfl

section Generic

variable {V : Type*} [AddCommGroup V] [Module K V]

lemma subsingleton_zero_line {W : Type*} [AddCommGroup W] [Module K W] (f : V →ₗ[K] W)
    (B₁ B₂ : V) (h : f B₁ ≠ 0 ∨ f B₂ ≠ 0) : {c : K | f (B₁ + c • B₂) = 0}.Subsingleton := by
  intro c hc c' hc'
  simp only [Set.mem_ofPred_eq, map_add, map_smul] at hc hc'
  have e : (c - c') • f B₂ = (f B₁ + c • f B₂) - (f B₁ + c' • f B₂) := by
    rw [sub_smul]; abel
  rw [hc, hc', sub_zero] at e
  rcases smul_eq_zero.mp e with h1 | h1
  · exact sub_eq_zero.mp h1
  · rw [h1, smul_zero, add_zero] at hc
    rcases h with h | h
    · exact absurd hc h
    · exact absurd h1 h

lemma exists_ne_zero_two [Infinite K] {W₁ W₂ : Type*} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] (L : Submodule K V) (f₁ : V →ₗ[K] W₁) (f₂ : V →ₗ[K] W₂)
    (h₁ : ∃ B ∈ L, f₁ B ≠ 0) (h₂ : ∃ B ∈ L, f₂ B ≠ 0) : ∃ B ∈ L, f₁ B ≠ 0 ∧ f₂ B ≠ 0 := by
  obtain ⟨B₁, hB₁, h1⟩ := h₁
  obtain ⟨B₂, hB₂, h2⟩ := h₂
  have hfin : ({c : K | f₁ (B₁ + c • B₂) = 0} ∪ {c : K | f₂ (B₁ + c • B₂) = 0}).Finite :=
    (subsingleton_zero_line f₁ B₁ B₂ (Or.inl h1)).finite.union
      (subsingleton_zero_line f₂ B₁ B₂ (Or.inr h2)).finite
  obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
  exact ⟨B₁ + c • B₂, L.add_mem hB₁ (L.smul_mem c hB₂),
    fun h => hc (Set.mem_union_left _ h), fun h => hc (Set.mem_union_right _ h)⟩

lemma exists_ne_zero_three [Infinite K] {W₁ W₂ W₃ : Type*} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] [AddCommGroup W₃] [Module K W₃] (L : Submodule K V)
    (f₁ : V →ₗ[K] W₁) (f₂ : V →ₗ[K] W₂) (f₃ : V →ₗ[K] W₃)
    (h₁ : ∃ B ∈ L, f₁ B ≠ 0) (h₂ : ∃ B ∈ L, f₂ B ≠ 0) (h₃ : ∃ B ∈ L, f₃ B ≠ 0) :
    ∃ B ∈ L, f₁ B ≠ 0 ∧ f₂ B ≠ 0 ∧ f₃ B ≠ 0 := by
  obtain ⟨B₁, hB₁, h1, h2⟩ := exists_ne_zero_two L f₁ f₂ h₁ h₂
  obtain ⟨B₃, hB₃, h3⟩ := h₃
  have hfin : ({c : K | f₁ (B₁ + c • B₃) = 0} ∪ {c : K | f₂ (B₁ + c • B₃) = 0} ∪
      {c : K | f₃ (B₁ + c • B₃) = 0}).Finite :=
    ((subsingleton_zero_line f₁ B₁ B₃ (Or.inl h1)).finite.union
      (subsingleton_zero_line f₂ B₁ B₃ (Or.inl h2)).finite).union
      (subsingleton_zero_line f₃ B₁ B₃ (Or.inr h3)).finite
  obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
  exact ⟨B₁ + c • B₃, L.add_mem hB₁ (L.smul_mem c hB₃),
    fun h => hc (Set.mem_union_left _ (Set.mem_union_left _ h)),
    fun h => hc (Set.mem_union_left _ (Set.mem_union_right _ h)),
    fun h => hc (Set.mem_union_right _ h)⟩

/-- If `g(B) • f(B) = 0` on `L` and `g ≢ 0` on `L`, then `f ≡ 0` on `L`. -/
lemma eq_zero_of_smul_eq_zero_right [Infinite K] {W : Type*} [AddCommGroup W] [Module K W]
    (L : Submodule K V) (g : V →ₗ[K] K) (f : V →ₗ[K] W) (h : ∀ B ∈ L, g B • f B = 0)
    (hg : ∃ B ∈ L, g B ≠ 0) : ∀ B ∈ L, f B = 0 := by
  by_contra hf
  push Not at hf
  obtain ⟨B, hB, h1, h2⟩ := exists_ne_zero_two L g f hg hf
  exact smul_ne_zero h1 h2 (h B hB)

/-- If `g(B) • f(B) = 0` on `L` and `f ≢ 0` on `L`, then `g ≡ 0` on `L`. -/
lemma eq_zero_of_smul_eq_zero_left [Infinite K] {W : Type*} [AddCommGroup W] [Module K W]
    (L : Submodule K V) (g : V →ₗ[K] K) (f : V →ₗ[K] W) (h : ∀ B ∈ L, g B • f B = 0)
    (hf : ∃ B ∈ L, f B ≠ 0) : ∀ B ∈ L, g B = 0 := by
  by_contra hg
  push Not at hg
  obtain ⟨B, hB, h1, h2⟩ := exists_ne_zero_two L g f hg hf
  exact smul_ne_zero h1 h2 (h B hB)

end Generic

/-- A hyperplane `U` (codimension `≤ 1`, `U ≠ ⊤`) is the kernel of a functional `w` with `w e = 1`. -/
lemma exists_functional_of_hyperplane {ι : Type*} [Fintype ι] (U : Submodule K (ι → K))
    (hU : Fintype.card ι ≤ finrank K U + 1) (htop : U ≠ ⊤) :
    ∃ (w : (ι → K) →ₗ[K] K) (e : ι → K), w e = 1 ∧ ∀ x, x - w x • e ∈ U := by
  obtain ⟨e₀, -, he₀⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr htop)
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem he₀ inferInstance
  set w : (ι → K) →ₗ[K] K := (f e₀)⁻¹ • f with hw
  have hwe : w e₀ = 1 := by
    rw [hw, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf]
  have hUw : U ≤ LinearMap.ker w := by
    intro u hu
    have : f u ∈ U.map f := Submodule.mem_map_of_mem hu
    rw [hmap, Submodule.mem_bot] at this
    rw [LinearMap.mem_ker, hw, LinearMap.smul_apply, this, smul_zero]
  have hrange : LinearMap.range w = ⊤ :=
    LinearMap.range_eq_top.mpr fun c => ⟨c • e₀, by rw [map_smul, hwe, smul_eq_mul, mul_one]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker w
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at hrk
  have heq : U = LinearMap.ker w := Submodule.eq_of_le_of_finrank_le hUw (by omega)
  refine ⟨w, e₀, hwe, fun x => ?_⟩
  rw [heq, LinearMap.mem_ker, map_sub, map_smul, hwe, smul_eq_mul, mul_one, sub_self]

/-- A proper subspace of `K²` lies on a line. -/
lemma exists_line_of_ne_top {W : Submodule K (Fin 2 → K)} (hW : W ≠ ⊤) :
    ∃ x : Fin 2 → K, x ≠ 0 ∧ W ≤ K ∙ x := by
  have hlt := Submodule.finrank_lt hW
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hlt
  by_cases hW0 : W = ⊥
  · refine ⟨![1, 0], fun h => ?_, by rw [hW0]; exact bot_le⟩
    have := congrFun h 0
    simp at this
  · obtain ⟨x, hxW, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    refine ⟨x, hx, le_of_eq (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm⟩
    · exact (Submodule.span_singleton_le_iff_mem x W).mpr hxW
    · rw [finrank_span_singleton hx]; omega

/-- A `1`-dimensional subspace is a line `K ∙ x`. -/
lemma exists_eq_span_of_finrank_eq_one {ι : Type*} [Fintype ι] {Y : Submodule K (ι → K)}
    (hY : finrank K Y = 1) : ∃ x : ι → K, x ≠ 0 ∧ Y = K ∙ x := by
  have hY0 : Y ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hY; exact zero_ne_one hY
  obtain ⟨x, hxY, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY0
  refine ⟨x, hx, (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm⟩
  · exact (Submodule.span_singleton_le_iff_mem x Y).mpr hxY
  · rw [finrank_span_singleton hx, hY]

end Helpers

section Normalized

variable {K : Type*} [Field K] {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq m']
  [DecidableEq n']

omit [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n'] in
lemma crk_map_eq_zero_of_forall {r : ℕ} {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)}
    {p q : Type*} [Fintype q] (f : Matrix (Fin r ⊕ m') (Fin r ⊕ n') K →ₗ[K] Matrix p q K)
    (h : ∀ B ∈ L, f B = 0) : crk (L.map f) = 0 := by
  obtain ⟨X, hX, hXr⟩ := exists_rank_eq_crk (L.map f)
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hX
  rw [← hXr, h B hB, Matrix.rank_zero]

omit [DecidableEq m'] [DecidableEq n'] in
lemma ncrk_le_of_blkQ_zero {r : ℕ} {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)}
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) (hQ : ∀ B ∈ L, B.toBlocks₁₂ = 0) : ncrk L ≤ r := by
  have h := ncrk_le_add_ncrk_blkQ hS
  rw [ncrk_eq_zero_of_crk_eq_zero (crk_map_eq_zero_of_forall blkQ hQ)] at h
  omega

omit [DecidableEq m'] [DecidableEq n'] in
lemma ncrk_le_of_blkR_zero {r : ℕ} {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)}
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) (hR : ∀ B ∈ L, B.toBlocks₂₁ = 0) : ncrk L ≤ r := by
  have h := ncrk_le_add_ncrk_blkR hS
  rw [ncrk_eq_zero_of_crk_eq_zero (crk_map_eq_zero_of_forall blkR hR)] at h
  omega

omit [DecidableEq m'] in
/-- **Type `(1, 1)`** (`main.tex` line 433): if all columns of all `Q(B)` lie on a line `K ∙ x`, then
`ncrk L ≤ 2`. -/
theorem ncrk_le_two_of_colLine [Infinite K] {L : Submodule K (Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K)}
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hr : crk L ≤ 2) {x : Fin 2 → K} (hx : x ≠ 0)
    (hQ : ∀ B ∈ L, ∀ y, B.toBlocks₁₂ *ᵥ y ∈ K ∙ x) : ncrk L ≤ 2 := by
  classical
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA hr hB).1
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => (block_core hA hr hB).2
  by_cases hQ0 : ∀ B ∈ L, B.toBlocks₁₂ = 0
  · exact ncrk_le_of_blkQ_zero hS hQ0
  by_cases hR0 : ∀ B ∈ L, B.toBlocks₂₁ = 0
  · exact ncrk_le_of_blkR_zero hS hR0
  push Not at hQ0 hR0
  obtain ⟨B₀, hB₀, hQB₀⟩ := hQ0
  obtain ⟨y₀, hy₀⟩ := exists_mulVec_ne_zero hQB₀
  obtain ⟨c, -, hc⟩ := exists_coord hx
  set g : Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K →ₗ[K] K :=
    dotL c ∘ₗ mulVecRight y₀ ∘ₗ blkQ with hg
  have hgB : ∀ B ∈ L, B.toBlocks₁₂ *ᵥ y₀ = g B • x := fun B hB => hc _ (hQ B hB y₀)
  have hgB₀ : g B₀ ≠ 0 := by
    intro h; apply hy₀; rw [hgB B₀ hB₀, h, zero_smul]
  -- `R(B) x = 0`
  have hRx : ∀ B ∈ L, B.toBlocks₂₁ *ᵥ x = 0 := by
    refine eq_zero_of_smul_eq_zero_right L g (mulVecRight x ∘ₗ blkR) (fun B hB => ?_)
      ⟨B₀, hB₀, hgB₀⟩
    show g B • (B.toBlocks₂₁ *ᵥ x) = 0
    rw [← Matrix.mulVec_smul, ← hgB B hB, Matrix.mulVec_mulVec, hRQ B hB, Matrix.zero_mulVec]
  -- `P(B) x ∈ K ∙ x`
  have hPx : ∀ B ∈ L, cross2 x (B.toBlocks₁₁ *ᵥ x) = 0 := by
    by_contra hP
    push Not at hP
    obtain ⟨B₁, hB₁, hPB₁⟩ := hP
    obtain ⟨B₂, hB₂, hRB₂⟩ := hR0
    obtain ⟨z, hz⟩ := exists_mulVec_ne_zero hRB₂
    obtain ⟨B, hB, h1, h2, h3⟩ := exists_ne_zero_three L (cross2 x ∘ₗ mulVecRight x ∘ₗ blkP) g
      (mulVecRight z ∘ₗ blkR) ⟨B₁, hB₁, hPB₁⟩ ⟨B₀, hB₀, hgB₀⟩ ⟨B₂, hB₂, hz⟩
    change cross2 x (B.toBlocks₁₁ *ᵥ x) ≠ 0 at h1
    change B.toBlocks₂₁ *ᵥ z ≠ 0 at h3
    have hrank : 3 ≤ B.rank := by
      refine le_rank_of_linearIndependent B ![Sum.elim x 0, Sum.elim 0 y₀, Sum.elim z 0] ?_
      rw [Fintype.linearIndependent_iff]
      intro a ha
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, mulVec_sumElim,
        Matrix.mulVec_zero, add_zero, zero_add, hRx B hB, hS B hB, Matrix.zero_mulVec,
        hgB B hB] at ha
      have ha2 : a 2 = 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h3
        have := congrFun ha (Sum.inr i)
        simp only [Pi.add_apply, Pi.smul_apply, Sum.elim_inr, Pi.zero_apply, smul_eq_mul,
          mul_zero, zero_add] at this
        exact (mul_eq_zero.mp this).resolve_right hi
      have htop : a 0 • (B.toBlocks₁₁ *ᵥ x) + (a 1 * g B) • x = 0 := by
        funext j
        have := congrFun ha (Sum.inl j)
        simp only [Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Pi.zero_apply, smul_eq_mul,
          ha2, zero_mul, add_zero] at this
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination this
      have ha0 : a 0 = 0 := by
        have := congrArg (cross2 x) htop
        rw [map_add, map_smul, map_smul, cross2_self, smul_zero, add_zero, map_zero,
          smul_eq_mul] at this
        exact (mul_eq_zero.mp this).resolve_right h1
      have ha1 : a 1 = 0 := by
        rw [ha0, zero_smul, zero_add, smul_eq_zero] at htop
        rcases htop with h | h
        · exact (mul_eq_zero.mp h).resolve_right h2
        · exact absurd h hx
      intro i; fin_cases i
      · exact ha0
      · exact ha1
      · exact ha2
    have := (rank_le_crk hB).trans hr
    omega
  -- the compression `(K ∙ x × K^{n'}, K ∙ x × 0)`
  have hc' : IsCompression L (sumSub (K ∙ x) (⊤ : Submodule K (n' → K)))
      (sumSub (K ∙ x) (⊥ : Submodule K (m' → K))) := by
    intro B hB v hv
    rw [mem_sumSub] at hv ⊢
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv.1
    rw [← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_mulVec, hS B hB, ← ha]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
      Matrix.mulVec_smul, hRx B hB, smul_zero]
    refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_span_of_cross2_eq_zero hx
      (hPx B hB))) (hQ B hB _), Submodule.zero_mem _⟩
  have h := ncrk_le_of_compression hc'
  rw [finrank_sumSub, finrank_sumSub, finrank_span_singleton hx, finrank_bot, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h
  omega

omit [Fintype m'] [DecidableEq m'] [DecidableEq n'] in
/-- If all `R(B)` kill a common `x ≠ 0` and `R ≢ 0`, then all columns of all `Q(B)` lie on `K ∙ x`
(`main.tex` line 433, "symmetrically"). -/
theorem colLine_of_kerLine [Infinite K] {L : Submodule K (Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K)}
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hr : crk L ≤ 2) (hR0 : ∃ B ∈ L, B.toBlocks₂₁ ≠ 0)
    {x : Fin 2 → K} (hx : x ≠ 0) (hker : ∀ B ∈ L, B.toBlocks₂₁ *ᵥ x = 0) :
    ∀ B ∈ L, ∀ y, B.toBlocks₁₂ *ᵥ y ∈ K ∙ x := by
  classical
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => (block_core hA hr hB).2
  obtain ⟨y₀, hy₀⟩ := exists_cross2_eq_one hx
  have hdec : ∀ B ∈ L, ∀ z, B.toBlocks₂₁ *ᵥ z = cross2 x z • (B.toBlocks₂₁ *ᵥ y₀) := by
    intro B hB z
    have hmem : z - cross2 x z • y₀ ∈ K ∙ x := by
      apply mem_span_of_cross2_eq_zero hx
      rw [map_sub, map_smul, hy₀, smul_eq_mul, mul_one, sub_self]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 : B.toBlocks₂₁ *ᵥ (z - cross2 x z • y₀) = 0 := by
      rw [← ha, Matrix.mulVec_smul, hker B hB, smul_zero]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at h1
    exact h1
  obtain ⟨B₂, hB₂, hRB₂⟩ := hR0
  have hf : ∃ B ∈ L, (mulVecRight y₀ ∘ₗ blkR) B ≠ 0 := by
    obtain ⟨z, hz⟩ := exists_mulVec_ne_zero hRB₂
    refine ⟨B₂, hB₂, fun h => hz ?_⟩
    change B₂.toBlocks₂₁ *ᵥ y₀ = 0 at h
    rw [hdec B₂ hB₂ z, h, smul_zero]
  intro B hB y
  apply mem_span_of_cross2_eq_zero hx
  refine eq_zero_of_smul_eq_zero_left L (cross2 x ∘ₗ mulVecRight y ∘ₗ blkQ)
    (mulVecRight y₀ ∘ₗ blkR) (fun B' hB' => ?_) hf B hB
  show cross2 x (B'.toBlocks₁₂ *ᵥ y) • (B'.toBlocks₂₁ *ᵥ y₀) = 0
  rw [← hdec B' hB', Matrix.mulVec_mulVec, hRQ B' hB', Matrix.zero_mulVec]

end Normalized

end TensorRanksII
