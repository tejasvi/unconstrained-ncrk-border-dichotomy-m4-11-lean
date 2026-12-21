/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.NcrkRank2

/-!
# The primitive case of rank-`≤ 2` spaces (`main.tex` lines 435–447)

In the normalised setting of `NcrkRank2.lean`, assume all `Q(B)` kill a common hyperplane `U` and
all columns of all `R(B)` lie on a line `K ∙ v` (and `Q, R ≢ 0`, and the columns of the `Q(B)` do not
all lie on one line). Writing `Q(B) y = w(y) q(B)` and `R(B) y = (r(B) ⬝ y) v`, the paper's argument
(`main.tex` lines 437–443) shows `r(B) = λ (−q₁, q₀)`, `P(C)` scalar for `q(C) = 0`, and the relations
for `P(B₁)`, `P(B₂)`; we bundle the outcome as `PrimFacts`. From it we derive the properties of the
primitive `Alt₃` type used in Theorem 1.4(2) (consequences only; the normal form `P L Q ⊆ Alt₃` is not
formalized):

* `PrimFacts.two_le_rank`: every nonzero `B ∈ L` has rank `≥ 2`;
* `PrimFacts.exists_psi`: a functional `ψ(B)` on `K^{2 + m'}`, linear in `B`, vanishing on `im B`,
  and such that every vector lying in `im B₀` for some `B₀ ∈ L` and killed by all `ψ(B)`, `B ∈ L`, is `0`
  (for `Alt₃` these are
  `im X(u, s, t) = (s, t, −u)^⊥`);
* `kernel_vector_of_hyperplane`: if `n' ≥ 2`, a common nonzero kernel vector.
-/

open scoped BigOperators Matrix
open Module

namespace TensorRanksII

section GenericPrim

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- `r(B) = λ (−q₁(B), q₀(B))` from `r(B) ⬝ q(B) = 0` (`main.tex` line 437). -/
lemma rv_formula (L : Submodule K V) (qv rv : V →ₗ[K] (Fin 2 → K))
    (hrq : ∀ B ∈ L, rv B ⬝ᵥ qv B = 0) {B₁ B₂ : V} (hB₁ : B₁ ∈ L) (hB₂ : B₂ ∈ L)
    (hq₁ : qv B₁ = ![1, 0]) (hq₂ : qv B₂ = ![0, 1]) :
    ∀ B ∈ L, rv B = ![-(rv B₁ 1) * qv B 1, rv B₁ 1 * qv B 0] := by
  have hd : ∀ B ∈ L, rv B 0 * qv B 0 + rv B 1 * qv B 1 = 0 := fun B hB => by
    rw [← dot2]; exact hrq B hB
  have q10 : qv B₁ 0 = 1 := by rw [hq₁]; rfl
  have q11 : qv B₁ 1 = 0 := by rw [hq₁]; rfl
  have q20 : qv B₂ 0 = 0 := by rw [hq₂]; rfl
  have q21 : qv B₂ 1 = 1 := by rw [hq₂]; rfl
  have e1 := hd B₁ hB₁
  have e2 := hd B₂ hB₂
  have e12 := hd (B₁ + B₂) (L.add_mem hB₁ hB₂)
  rw [q10, q11] at e1
  rw [q20, q21] at e2
  simp only [map_add, Pi.add_apply, q10, q11, q20, q21] at e12
  have hC : ∀ C ∈ L, qv C = 0 → rv C = 0 := by
    intro C hC hqC
    have c0 : qv C 0 = 0 := by rw [hqC]; rfl
    have c1 : qv C 1 = 0 := by rw [hqC]; rfl
    have f1 := hd (C + B₁) (L.add_mem hC hB₁)
    have f2 := hd (C + B₂) (L.add_mem hC hB₂)
    simp only [map_add, Pi.add_apply, q10, q11, q20, q21, c0, c1] at f1 f2
    funext i; fin_cases i
    · show rv C 0 = 0
      linear_combination f1 - e1
    · show rv C 1 = 0
      linear_combination f2 - e2
  intro B hB
  set C := B - qv B 0 • B₁ - qv B 1 • B₂ with hCdef
  have hCL : C ∈ L := L.sub_mem (L.sub_mem hB (L.smul_mem _ hB₁)) (L.smul_mem _ hB₂)
  have hqC : qv C = 0 := by
    funext i; fin_cases i
    · show qv C 0 = 0
      simp only [hCdef, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, q10, q20]
      ring
    · show qv C 1 = 0
      simp only [hCdef, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, q11, q21]
      ring
  have hrC := hC C hCL hqC
  have r0 := congrFun hrC 0
  have r1 := congrFun hrC 1
  simp only [hCdef, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at r0 r1
  funext i; fin_cases i
  · show rv B 0 = -(rv B₁ 1) * qv B 1
    linear_combination r0 + qv B 0 * e1 + qv B 1 * e12 - qv B 1 * e1 - qv B 1 * e2
  · show rv B 1 = rv B₁ 1 * qv B 0
    linear_combination r1 + qv B 1 * e2

/-- The consequences of the identity `p₁₀ q₀² + (p₁₁ − p₀₀) q₀ q₁ − p₀₁ q₁² ≡ 0` on `L`
(`main.tex` line 443): `P(C)` is scalar when `q(C) = 0`, and the relations for `P(B₁)`, `P(B₂)`. -/
lemma P_structure (L : Submodule K V) (qv : V →ₗ[K] (Fin 2 → K)) (p₀₀ p₀₁ p₁₀ p₁₁ : V →ₗ[K] K)
    (hI : ∀ B ∈ L, p₁₀ B * qv B 0 ^ 2 + (p₁₁ B - p₀₀ B) * qv B 0 * qv B 1 - p₀₁ B * qv B 1 ^ 2 = 0)
    {B₁ B₂ : V} (hB₁ : B₁ ∈ L) (hB₂ : B₂ ∈ L) (hq₁ : qv B₁ = ![1, 0]) (hq₂ : qv B₂ = ![0, 1])
    {μ : K} (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) :
    ∀ B ∈ L, p₀₁ B = (p₁₁ B₂ - p₀₀ B₂) * qv B 0 ∧ p₁₀ B = (p₀₀ B₁ - p₁₁ B₁) * qv B 1 ∧
      p₁₁ B - p₀₀ B = (p₁₁ B₂ - p₀₀ B₂) * qv B 1 - (p₀₀ B₁ - p₁₁ B₁) * qv B 0 := by
  have q10 : qv B₁ 0 = 1 := by rw [hq₁]; rfl
  have q11 : qv B₁ 1 = 0 := by rw [hq₁]; rfl
  have q20 : qv B₂ 0 = 0 := by rw [hq₂]; rfl
  have q21 : qv B₂ 1 = 1 := by rw [hq₂]; rfl
  have h1 := hI B₁ hB₁
  have h2 := hI B₂ hB₂
  rw [q10, q11] at h1
  rw [q20, q21] at h2
  have h12 := hI (B₁ + B₂) (L.add_mem hB₁ hB₂)
  have h1μ := hI (B₁ + μ • B₂) (L.add_mem hB₁ (L.smul_mem μ hB₂))
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, q10, q11, q20,
    q21] at h12 h1μ
  -- `X = p₁₀ B₂ + δ B₁`, `Y = δ B₂ − p₀₁ B₁` with `X + Y = 0` and `μ X + μ² Y = 0`
  have hY : (μ * (μ - 1)) * ((p₁₁ B₂ - p₀₀ B₂) - p₀₁ B₁) = 0 := by
    linear_combination h1μ - μ * h12 - (1 - μ) * h1 + (μ - μ ^ 3) * h2
  have hμ : μ * (μ - 1) ≠ 0 := mul_ne_zero hμ0 (sub_ne_zero.mpr hμ1)
  have hY' : p₀₁ B₁ = p₁₁ B₂ - p₀₀ B₂ := by
    have := (mul_eq_zero.mp hY).resolve_left hμ
    linear_combination -this
  have hX' : p₁₀ B₂ = p₀₀ B₁ - p₁₁ B₁ := by
    linear_combination h12 - h1 + hY' - h2
  have hC : ∀ C ∈ L, qv C = 0 → p₁₀ C = 0 ∧ p₀₁ C = 0 ∧ p₁₁ C = p₀₀ C := by
    intro C hC hqC
    have c0 : qv C 0 = 0 := by rw [hqC]; rfl
    have c1 : qv C 1 = 0 := by rw [hqC]; rfl
    have f1 := hI (C + B₁) (L.add_mem hC hB₁)
    have f2 := hI (C + B₂) (L.add_mem hC hB₂)
    have f12 := hI (C + (B₁ + B₂)) (L.add_mem hC (L.add_mem hB₁ hB₂))
    simp only [map_add, Pi.add_apply, q10, q11, q20, q21, c0, c1] at f1 f2 f12
    refine ⟨?_, ?_, ?_⟩
    · linear_combination f1 - h1
    · linear_combination -f2 + h2
    · linear_combination f12 - h12 - f1 + h1 - f2 + h2
  intro B hB
  set C := B - qv B 0 • B₁ - qv B 1 • B₂ with hCdef
  have hCL : C ∈ L := L.sub_mem (L.sub_mem hB (L.smul_mem _ hB₁)) (L.smul_mem _ hB₂)
  have hqC : qv C = 0 := by
    funext i; fin_cases i
    · show qv C 0 = 0
      simp only [hCdef, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, q10, q20]
      ring
    · show qv C 1 = 0
      simp only [hCdef, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, q11, q21]
      ring
  obtain ⟨c10, c01, c11⟩ := hC C hCL hqC
  simp only [hCdef, map_sub, map_smul, smul_eq_mul] at c10 c01 c11
  refine ⟨?_, ?_, ?_⟩
  · linear_combination c01 + qv B 0 * hY' - qv B 1 * h2
  · linear_combination c10 + qv B 0 * h1 + qv B 1 * hX'
  · linear_combination c11

end GenericPrim

section Primitive

variable {K : Type*} [Field K] {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq m']
  [DecidableEq n']

/-- The entry `B ↦ B i j` as a linear functional. -/
def entryL {α β : Type*} (i : α) (j : β) : Matrix α β K →ₗ[K] K where
  toFun B := B i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `y ↦ c ⬝ᵥ (y ∘ inr)` as a linear functional. -/
def botL {α : Type*} (c : m' → K) : (α ⊕ m' → K) →ₗ[K] K where
  toFun y := c ⬝ᵥ fun i => y (Sum.inr i)
  map_add' a b := dotProduct_add c (fun i => a (Sum.inr i)) (fun i => b (Sum.inr i))
  map_smul' t a := dotProduct_smul t c (fun i => a (Sum.inr i))

omit [Fintype m'] [Fintype n'] [DecidableEq m'] in
lemma mulVec_single_one_apply {p q : Type*} [Fintype q] [DecidableEq q] (M : Matrix p q K)
    (i : p) (j : q) : (M *ᵥ Pi.single j 1) i = M i j := by
  rw [Matrix.mulVec_single_one]; rfl

omit [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n'] in
lemma mulVec2_apply {p : Type*} (M : Matrix p (Fin 2) K) (y : Fin 2 → K) (i : p) :
    (M *ᵥ y) i = M i 0 * y 0 + M i 1 * y 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The outcome of the primitive-case analysis (`main.tex` lines 435–447), with
`q(B) = Q(B) e`, `r(B) = c ᵥ* R(B)`. -/
structure PrimFacts (L : Submodule K (Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K)) (v : m' → K) where
  w : (n' → K) →ₗ[K] K
  e : n' → K
  c : m' → K
  lam : K
  al : K
  be : K
  B₁ : Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K
  B₂ : Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K
  i₀ : m'
  j₀ : n'
  hB₁ : B₁ ∈ L
  hB₂ : B₂ ∈ L
  hq₁ : B₁.toBlocks₁₂ *ᵥ e = ![1, 0]
  hq₂ : B₂.toBlocks₁₂ *ᵥ e = ![0, 1]
  hQrep : ∀ B ∈ L, ∀ y, B.toBlocks₁₂ *ᵥ y = w y • (B.toBlocks₁₂ *ᵥ e)
  hRrep : ∀ B ∈ L, ∀ y, B.toBlocks₂₁ *ᵥ y = ((c ᵥ* B.toBlocks₂₁) ⬝ᵥ y) • v
  hcv : c ⬝ᵥ v = 1
  hS : ∀ B ∈ L, B.toBlocks₂₂ = 0
  hrv : ∀ B ∈ L, c ᵥ* B.toBlocks₂₁ =
    ![-lam * (B.toBlocks₁₂ *ᵥ e) 1, lam * (B.toBlocks₁₂ *ᵥ e) 0]
  hlam : lam ≠ 0
  hF : ∀ B ∈ L, B (Sum.inl 0) (Sum.inl 1) = be * (B.toBlocks₁₂ *ᵥ e) 0 ∧
    B (Sum.inl 1) (Sum.inl 0) = al * (B.toBlocks₁₂ *ᵥ e) 1 ∧
    B (Sum.inl 1) (Sum.inl 1) - B (Sum.inl 0) (Sum.inl 0) =
      be * (B.toBlocks₁₂ *ᵥ e) 1 - al * (B.toBlocks₁₂ *ᵥ e) 0
  hvi : v i₀ ≠ 0
  hwj : w (Pi.single j₀ 1) ≠ 0

omit [DecidableEq m'] in
/-- The `t⁰`-identity `p₁₀ q₀² + (p₁₁ − p₀₀) q₀ q₁ − p₀₁ q₁² ≡ 0` (`main.tex` lines 439–442), from the
vanishing of a `3 × 3` minor. -/
lemma identity_I {L : Submodule K (Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K)} (hr : crk L ≤ 2)
    {v : m' → K} (w : (n' → K) →ₗ[K] K) (e : n' → K) (c : m' → K) (lam : K) (i₀ : m') (j₀ : n')
    (hQrep : ∀ B ∈ L, ∀ y, B.toBlocks₁₂ *ᵥ y = w y • (B.toBlocks₁₂ *ᵥ e))
    (hRrep : ∀ B ∈ L, ∀ y, B.toBlocks₂₁ *ᵥ y = ((c ᵥ* B.toBlocks₂₁) ⬝ᵥ y) • v)
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0)
    (hrv : ∀ B ∈ L, c ᵥ* B.toBlocks₂₁ =
      ![-lam * (B.toBlocks₁₂ *ᵥ e) 1, lam * (B.toBlocks₁₂ *ᵥ e) 0])
    (hlam : lam ≠ 0) (hvi : v i₀ ≠ 0) (hwj : w (Pi.single j₀ 1) ≠ 0) :
    ∀ B ∈ L, B (Sum.inl 1) (Sum.inl 0) * (B.toBlocks₁₂ *ᵥ e) 0 ^ 2 +
      (B (Sum.inl 1) (Sum.inl 1) - B (Sum.inl 0) (Sum.inl 0)) * (B.toBlocks₁₂ *ᵥ e) 0 *
        (B.toBlocks₁₂ *ᵥ e) 1 - B (Sum.inl 0) (Sum.inl 1) * (B.toBlocks₁₂ *ᵥ e) 1 ^ 2 = 0 := by
  intro B hB
  by_contra hE
  set q := B.toBlocks₁₂ *ᵥ e with hq
  have hQe : ∀ a, B (Sum.inl a) (Sum.inr j₀) = w (Pi.single j₀ 1) * q a := by
    intro a
    have := congrFun (hQrep B hB (Pi.single j₀ 1)) a
    rw [mulVec_single_one_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this
  have hRe : ∀ b, B (Sum.inr i₀) (Sum.inl b) = (c ᵥ* B.toBlocks₂₁) b * v i₀ := by
    intro b
    have := congrFun (hRrep B hB (Pi.single b 1)) i₀
    rw [mulVec_single_one_apply, Pi.smul_apply, smul_eq_mul, dotProduct_single_one] at this
    exact this
  have hR0 : B (Sum.inr i₀) (Sum.inl 0) = -lam * q 1 * v i₀ := by
    rw [hRe, hrv B hB]; rfl
  have hR1 : B (Sum.inr i₀) (Sum.inl 1) = lam * q 0 * v i₀ := by
    rw [hRe, hrv B hB]; rfl
  have hSe : B (Sum.inr i₀) (Sum.inr j₀) = 0 := congrFun (congrFun (hS B hB) i₀) j₀
  have hdet : (B.submatrix ![Sum.inl 0, Sum.inl 1, Sum.inr i₀]
      ![Sum.inl 0, Sum.inl 1, Sum.inr j₀]).det =
      w (Pi.single j₀ 1) * v i₀ * lam * (B (Sum.inl 1) (Sum.inl 0) * q 0 ^ 2 +
        (B (Sum.inl 1) (Sum.inl 1) - B (Sum.inl 0) (Sum.inl 0)) * q 0 * q 1 -
          B (Sum.inl 0) (Sum.inl 1) * q 1 ^ 2) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    rw [hQe, hQe, hR0, hR1, hSe]
    ring
  have h3 := three_le_rank_of_det B _ _ (by
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hwj hvi) hlam) hE)
  have := (rank_le_crk hB).trans hr
  omega

omit [DecidableEq m'] in
/-- Every nonzero element has rank `≥ 2` (`Alt₃` has no rank-one elements). -/
theorem PrimFacts.two_le_rank {L : Submodule K (Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K)}
    {v : m' → K} (F : PrimFacts L v) : ∀ B ∈ L, B ≠ 0 → 2 ≤ B.rank := by
  intro B hB hB0
  set q := B.toBlocks₁₂ *ᵥ F.e with hq
  have hQe : ∀ a, B (Sum.inl a) (Sum.inr F.j₀) = F.w (Pi.single F.j₀ 1) * q a := by
    intro a
    have := congrFun (F.hQrep B hB (Pi.single F.j₀ 1)) a
    rw [mulVec_single_one_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this
  have hRe : ∀ b, B (Sum.inr F.i₀) (Sum.inl b) = (F.c ᵥ* B.toBlocks₂₁) b * v F.i₀ := by
    intro b
    have := congrFun (F.hRrep B hB (Pi.single b 1)) F.i₀
    rw [mulVec_single_one_apply, Pi.smul_apply, smul_eq_mul, dotProduct_single_one] at this
    exact this
  have hR0 : B (Sum.inr F.i₀) (Sum.inl 0) = -F.lam * q 1 * v F.i₀ := by
    rw [hRe, F.hrv B hB]; rfl
  have hR1 : B (Sum.inr F.i₀) (Sum.inl 1) = F.lam * q 0 * v F.i₀ := by
    rw [hRe, F.hrv B hB]; rfl
  have hSe : B (Sum.inr F.i₀) (Sum.inr F.j₀) = 0 := congrFun (congrFun (F.hS B hB) F.i₀) F.j₀
  obtain ⟨h01, h10, h11⟩ := F.hF B hB
  rw [← hq] at h01 h10 h11
  by_cases hq0 : q 0 ≠ 0
  · refine two_le_rank_of_det B ![Sum.inl 0, Sum.inr F.i₀] ![Sum.inr F.j₀, Sum.inl 1] ?_
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hQe, hR1, hSe]
    have : F.w (Pi.single F.j₀ 1) * q 0 * (F.lam * q 0 * v F.i₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero F.hwj hq0) (mul_ne_zero (mul_ne_zero F.hlam hq0) F.hvi)
    intro h; apply this; linear_combination h
  by_cases hq1 : q 1 ≠ 0
  · refine two_le_rank_of_det B ![Sum.inl 1, Sum.inr F.i₀] ![Sum.inr F.j₀, Sum.inl 0] ?_
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hQe, hR0, hSe]
    have : F.w (Pi.single F.j₀ 1) * q 1 * (F.lam * q 1 * v F.i₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero F.hwj hq1) (mul_ne_zero (mul_ne_zero F.hlam hq1) F.hvi)
    intro h; apply this; linear_combination -h
  push Not at hq0 hq1
  -- `q(B) = 0`: `B = P₀₀(B) • diag(I₂, 0)`
  have hqz : q = 0 := by
    funext i; fin_cases i
    · exact hq0
    · exact hq1
  rw [hq0, mul_zero] at h01
  rw [hq1, mul_zero] at h10
  rw [hq0, hq1, mul_zero, mul_zero, sub_zero, sub_eq_zero] at h11
  by_cases hp : B (Sum.inl 0) (Sum.inl 0) = 0
  · exfalso
    apply hB0
    rw [← Matrix.fromBlocks_toBlocks B]
    have hP : B.toBlocks₁₁ = 0 := by
      ext a b; fin_cases a <;> fin_cases b
      · exact hp
      · exact h01
      · exact h10
      · exact h11.trans hp
    have hQ : B.toBlocks₁₂ = 0 := eq_zero_of_mulVec_eq_zero fun y => by
      rw [F.hQrep B hB y, ← hq, hqz, smul_zero]
    have hR : B.toBlocks₂₁ = 0 := eq_zero_of_mulVec_eq_zero fun y => by
      rw [F.hRrep B hB y, F.hrv B hB, ← hq, hqz]
      simp
    rw [hP, hQ, hR, F.hS B hB, Matrix.fromBlocks_zero]
  · refine two_le_rank_of_det B ![Sum.inl 0, Sum.inl 1] ![Sum.inl 0, Sum.inl 1] ?_
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h01, h10, h11, mul_zero, sub_zero]
    exact mul_ne_zero hp hp

omit [DecidableEq m'] in
/-- **The annihilating functional** of the primitive type: `ψ(B)` kills `im B`, and every vector lying
in `im B₀` for some `B₀ ∈ L` and killed by all `ψ(B)`, `B ∈ L`, is `0` (for `Alt₃`: `im X(u, s, t) = (s, t, −u)^⊥`). -/
theorem PrimFacts.exists_psi {L : Submodule K (Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K)}
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) {v : m' → K} (F : PrimFacts L v) :
    ∃ ψ : Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K →ₗ[K] (Fin 2 ⊕ m' → K) →ₗ[K] K,
      (∀ X ∈ L, ∀ x, ψ X (X *ᵥ x) = 0) ∧
      (∀ z, (∃ X₀ ∈ L, ∃ x, X₀ *ᵥ x = z) → (∀ X ∈ L, ψ X z = 0) → z = 0) := by
  set qL : Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K →ₗ[K] (Fin 2 → K) := mulVecRight F.e ∘ₗ blkQ
    with hqL
  have hqL_apply : ∀ X, qL X = X.toBlocks₁₂ *ᵥ F.e := fun X => rfl
  let f : Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K → (Fin 2 ⊕ m' → K) → K := fun X y =>
    F.lam * qL X 1 * y (Sum.inl 0) - F.lam * qL X 0 * y (Sum.inl 1) +
      (entryL (Sum.inl 0) (Sum.inl 0) X - F.al * qL X 0) * botL F.c y
  refine ⟨LinearMap.mk₂ K f ?_ ?_ ?_ ?_, ?_, ?_⟩
  · intro X₁ X₂ y
    simp only [f, map_add, Pi.add_apply]; ring
  · intro t X y
    simp only [f, map_smul, Pi.smul_apply, smul_eq_mul]; ring
  · intro X y₁ y₂
    simp only [f, map_add, Pi.add_apply]; ring
  · intro t X y
    simp only [f, map_smul, Pi.smul_apply, smul_eq_mul]; ring
  · -- `ψ(B)` kills `im B`
    intro B hB x
    rw [LinearMap.mk₂_apply]
    obtain ⟨h01, h10, h11⟩ := F.hF B hB
    have hrvB := F.hrv B hB
    set q := B.toBlocks₁₂ *ᵥ F.e with hq
    have hsplit : B *ᵥ x = Sum.elim (B.toBlocks₁₁ *ᵥ (x ∘ Sum.inl) +
        B.toBlocks₁₂ *ᵥ (x ∘ Sum.inr)) (B.toBlocks₂₁ *ᵥ (x ∘ Sum.inl)) := by
      conv_lhs => rw [← Sum.elim_comp_inl_inr x]
      rw [mulVec_sumElim, F.hS B hB, Matrix.zero_mulVec, add_zero]
    have v0 : (B *ᵥ x) (Sum.inl 0) = B (Sum.inl 0) (Sum.inl 0) * x (Sum.inl 0) +
        B (Sum.inl 0) (Sum.inl 1) * x (Sum.inl 1) + F.w (x ∘ Sum.inr) * q 0 := by
      rw [hsplit, Sum.elim_inl, Pi.add_apply, F.hQrep B hB, ← hq, Pi.smul_apply, smul_eq_mul,
        mulVec2_apply]
      rfl
    have v1 : (B *ᵥ x) (Sum.inl 1) = B (Sum.inl 1) (Sum.inl 0) * x (Sum.inl 0) +
        B (Sum.inl 1) (Sum.inl 1) * x (Sum.inl 1) + F.w (x ∘ Sum.inr) * q 1 := by
      rw [hsplit, Sum.elim_inl, Pi.add_apply, F.hQrep B hB, ← hq, Pi.smul_apply, smul_eq_mul,
        mulVec2_apply]
      rfl
    have vb : botL F.c (B *ᵥ x) = -F.lam * q 1 * x (Sum.inl 0) + F.lam * q 0 * x (Sum.inl 1) := by
      rw [hsplit]
      show F.c ⬝ᵥ (B.toBlocks₂₁ *ᵥ (x ∘ Sum.inl)) = _
      rw [F.hRrep B hB, dotProduct_smul, F.hcv, smul_eq_mul, mul_one, hrvB, dot2]
      rfl
    show F.lam * qL B 1 * (B *ᵥ x) (Sum.inl 0) - F.lam * qL B 0 * (B *ᵥ x) (Sum.inl 1) +
      (B (Sum.inl 0) (Sum.inl 0) - F.al * qL B 0) * botL F.c (B *ᵥ x) = 0
    rw [hqL_apply, ← hq, v0, v1, vb]
    linear_combination (F.lam * q 1 * x (Sum.inl 1)) * h01 - (F.lam * q 0 * x (Sum.inl 0)) * h10 -
      (F.lam * q 0 * x (Sum.inl 1)) * h11
  · -- only `0` in some `im B₀` is killed by every `ψ(B)`
    rintro z ⟨X₀, hX₀, x, rfl⟩ hz
    set κ := (F.c ᵥ* X₀.toBlocks₂₁) ⬝ᵥ (x ∘ Sum.inl) with hκ
    have hbot : ∀ i, (X₀ *ᵥ x) (Sum.inr i) = κ * v i := by
      intro i
      conv_lhs => rw [← Sum.elim_comp_inl_inr x]
      rw [mulVec_sumElim, F.hS X₀ hX₀, Matrix.zero_mulVec, add_zero, Sum.elim_inr,
        F.hRrep X₀ hX₀, Pi.smul_apply, smul_eq_mul]
    have hbotL : botL F.c (X₀ *ᵥ x) = κ := by
      show F.c ⬝ᵥ (fun i => (X₀ *ᵥ x) (Sum.inr i)) = κ
      simp_rw [hbot]
      rw [show (fun i => κ * v i) = κ • v from rfl, dotProduct_smul, F.hcv, smul_eq_mul, mul_one]
    have hqA : qL (Matrix.fromBlocks 1 0 0 0) = 0 := by
      rw [hqL_apply, Matrix.toBlocks_fromBlocks₁₂, Matrix.zero_mulVec]
    have hzA := hz _ hA
    rw [LinearMap.mk₂_apply] at hzA
    change F.lam * qL (Matrix.fromBlocks 1 0 0 0) 1 * (X₀ *ᵥ x) (Sum.inl 0) -
      F.lam * qL (Matrix.fromBlocks 1 0 0 0) 0 * (X₀ *ᵥ x) (Sum.inl 1) +
      (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) K) (0 : Matrix (Fin 2) n' K)
        (0 : Matrix m' (Fin 2) K) 0 (Sum.inl 0) (Sum.inl 0) -
        F.al * qL (Matrix.fromBlocks 1 0 0 0) 0) * botL F.c (X₀ *ᵥ x) = 0 at hzA
    rw [hqA, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq, hbotL] at hzA
    simp only [Pi.zero_apply, mul_zero, zero_mul, sub_zero, zero_add, one_mul] at hzA
    have hz1 := hz _ F.hB₁
    have hz2 := hz _ F.hB₂
    rw [LinearMap.mk₂_apply] at hz1 hz2
    change F.lam * qL F.B₁ 1 * (X₀ *ᵥ x) (Sum.inl 0) - F.lam * qL F.B₁ 0 * (X₀ *ᵥ x) (Sum.inl 1) +
      (F.B₁ (Sum.inl 0) (Sum.inl 0) - F.al * qL F.B₁ 0) * botL F.c (X₀ *ᵥ x) = 0 at hz1
    change F.lam * qL F.B₂ 1 * (X₀ *ᵥ x) (Sum.inl 0) - F.lam * qL F.B₂ 0 * (X₀ *ᵥ x) (Sum.inl 1) +
      (F.B₂ (Sum.inl 0) (Sum.inl 0) - F.al * qL F.B₂ 0) * botL F.c (X₀ *ᵥ x) = 0 at hz2
    rw [hqL_apply, F.hq₁, hbotL, hzA] at hz1
    rw [hqL_apply, F.hq₂, hbotL, hzA] at hz2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, mul_one] at hz1 hz2
    have e0 : (X₀ *ᵥ x) (Sum.inl 0) = 0 := by
      rcases mul_eq_zero.mp hz2 with h | h
      · exact absurd h F.hlam
      · exact h
    have e1 : (X₀ *ᵥ x) (Sum.inl 1) = 0 := by
      have : F.lam * (X₀ *ᵥ x) (Sum.inl 1) = 0 := by linear_combination -hz1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h F.hlam
      · exact h
    funext j
    rcases j with a | i
    · fin_cases a
      · exact e0
      · exact e1
    · rw [hbot, hzA, zero_mul]; rfl

omit [Fintype m'] [DecidableEq m'] [DecidableEq n'] in
/-- A common nonzero kernel vector when all `Q(B)` kill a hyperplane of `K^{n'}`, `n' ≥ 2`. -/
theorem kernel_vector_of_hyperplane {L : Submodule K (Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K)}
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) (U : Submodule K (n' → K))
    (hUdim : Fintype.card n' ≤ finrank K U + 1) (hQU : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u = 0)
    (hn : 2 ≤ Fintype.card n') : ∃ z : Fin 2 ⊕ n' → K, z ≠ 0 ∧ ∀ X ∈ L, X *ᵥ z = 0 := by
  have hU0 : U ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hUdim; omega
  obtain ⟨u, huU, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  refine ⟨Sum.elim 0 u, fun h => hu ?_, fun X hX => ?_⟩
  · funext j; exact congrFun h (Sum.inr j)
  · rw [mulVec_sumElim, hQU X hX u huU, hS X hX, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.zero_mulVec, add_zero, add_zero, sumElim_zero_zero]

end Primitive

end TensorRanksII
