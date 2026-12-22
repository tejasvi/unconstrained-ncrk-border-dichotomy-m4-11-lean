/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.AnyFieldSR
import PaperVI.Instanton

/-!
# Paper VI: the constant border ranks of Theorem 1.3 (3), and the list of Theorem 1.2 (1)

* `border_rank_B`, `border_rank_C` — **the constant border ranks of Theorem 1.3 (3)**: for the `12 × 12` linear matrix
  `M(t, x, y) = instFam K (t, x, y)` of `inst_counterexample`, the border `B` (rows `1–8`, columns `9–12`, i.e.
  `diag(B₀, B₀)` with `B₀ = [[t, 0], [x, t], [y, x], [0, y]]`) and the border `C` (rows `9–12`, columns `1–8`, i.e.
  `diag(B₀ᵀ, B₀ᵀ)`) have rank `4` at every point `(t, x, y) ≠ 0`, over every field `K` (in particular at every point
  of `ℙ²` over the algebraic closure). Over `K`, `B v = 0` forces `v = 0`: from the rows `t v₁ = 0`,
  `x v₁ + t v₂ = 0`, `y v₁ + x v₂ = 0`, `y v₂ = 0` (and the same for `v₃, v₄`), as in the paper's argument with the
  `2 × 2` minors `t²`, `x²`, `y²`; and `C = Bᵀ`.
* `Mmax_values_0_13_final` — **the list of Theorem 1.2 (1)**: `M(0), …, M(13) = 0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16,
  17, 20, 21` for Paper III's `M(r)` (`Mmax`), with no named input. The upper bounds are `M(r) ≤ H*_17(r)`
  (`Mmax_le_H17s_final`); the lower bounds come from the three-generator spaces `L_r` (`r ≤ 5`), from
  `X(2, 5) ⊕ L_{r−6}` (`6 ≤ r ≤ 10`) and from the witnesses of `M(11) ≥ 17`, `M(12) ≥ 20`, `M(13) ≥ 21`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

variable {K : Type*} [Field K]

/-- The rows `1–8` of `M(t, x, y)` (indices `0–7`). -/
def rowsB : Fin 8 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 7]

/-- The columns `9–12` of `M(t, x, y)` (indices `8–11`). -/
def colsB : Fin 4 → Fin 12 := ![8, 9, 10, 11]

/-- The border `B` of `M(c)`: rows `1–8`, columns `9–12`. -/
def borderB (c : Fin 3 → K) : Matrix (Fin 8) (Fin 4) K := (instFam K c).submatrix rowsB colsB

/-- The border `C` of `M(c)`: rows `9–12`, columns `1–8`. -/
def borderC (c : Fin 3 → K) : Matrix (Fin 4) (Fin 8) K := (instFam K c).submatrix colsB rowsB

/-- `B = diag(B₀, B₀)` with `B₀ = [[t, 0], [x, t], [y, x], [0, y]]` and `(t, x, y) = (c₀, c₁, c₂)`. -/
lemma borderB_eq (c : Fin 3 → K) : borderB c = Matrix.of ![![c 0, 0, 0, 0], ![c 1, c 0, 0, 0], ![c 2, c 1, 0, 0],
    ![0, c 2, 0, 0], ![0, 0, c 0, 0], ![0, 0, c 1, c 0], ![0, 0, c 2, c 1], ![0, 0, 0, c 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [borderB, rowsB, colsB, instFam, instB, instAt, instAx, instAy, Matrix.submatrix_apply, Fin.sum_univ_succ]

/-- `C = Bᵀ`. -/
lemma borderC_eq (c : Fin 3 → K) : borderC c = (borderB c)ᵀ := by
  rw [borderB_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [borderC, rowsB, colsB, instFam, instB, instAt, instAx, instAy, Matrix.submatrix_apply, Fin.sum_univ_succ]

/-- The pattern of `B₀`: if `t a = 0`, `x a + t b = 0`, `y a + x b = 0`, `y b = 0` and `(t, x, y) ≠ 0`, then
`a = b = 0`. -/
lemma B0_ker {t x y a b : K} (hne : ¬ (t = 0 ∧ x = 0 ∧ y = 0)) (h1 : t * a = 0) (h2 : x * a + t * b = 0)
    (h3 : y * a + x * b = 0) (h4 : y * b = 0) : a = 0 ∧ b = 0 := by
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    simp only [zero_mul, add_zero] at h2
    rcases eq_or_ne x 0 with hx | hx
    · subst hx
      have hy : y ≠ 0 := fun hy => hne ⟨rfl, rfl, hy⟩
      simp only [zero_mul, add_zero] at h3
      exact ⟨(mul_eq_zero.mp h3).resolve_left hy, (mul_eq_zero.mp h4).resolve_left hy⟩
    · have ha : a = 0 := (mul_eq_zero.mp h2).resolve_left hx
      subst ha
      simp only [mul_zero, zero_add] at h3
      exact ⟨rfl, (mul_eq_zero.mp h3).resolve_left hx⟩
  · have ha : a = 0 := (mul_eq_zero.mp h1).resolve_left ht
    subst ha
    simp only [mul_zero, zero_add] at h2
    exact ⟨rfl, (mul_eq_zero.mp h2).resolve_left ht⟩

/-- A matrix `A : Matrix (Fin 8) (Fin 4) K` with `A v = 0 → v = 0` has rank `4`. -/
lemma rank_eq_four_of_ker {A : Matrix (Fin 8) (Fin 4) K} (h : ∀ v, A.mulVec v = 0 → v = 0) : A.rank = 4 := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj]
  · simp
  · intro v w hvw
    have hvw' : A.mulVec v = A.mulVec w := hvw
    have h0 := h (v - w) (by rw [Matrix.mulVec_sub, hvw', sub_self])
    exact sub_eq_zero.mp h0

/-- **The border `B` has rank `4`** at every point `(t, x, y) ≠ 0`, over every field (Theorem 1.3 (3)). -/
theorem border_rank_B (c : Fin 3 → K) (hc : c ≠ 0) : (borderB c).rank = 4 := by
  have hne : ¬ (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    exact hc (funext fun i => by fin_cases i <;> simp [h0, h1, h2])
  refine rank_eq_four_of_ker fun v hv => ?_
  rw [borderB_eq] at hv
  have e := congrFun hv
  have h1 : c 0 * v 0 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using e 0
  have h2 : c 1 * v 0 + c 0 * v 1 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using e 1
  have h3 : c 2 * v 0 + c 1 * v 1 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using e 2
  have h4 : c 2 * v 1 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using e 3
  have h5 : c 0 * v 2 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using e 4
  have h6 : c 1 * v 2 + c 0 * v 3 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using e 5
  have h7 : c 2 * v 2 + c 1 * v 3 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using e 6
  have h8 : c 2 * v 3 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using e 7
  obtain ⟨hv0, hv1⟩ := B0_ker hne h1 h2 h3 h4
  obtain ⟨hv2, hv3⟩ := B0_ker hne h5 h6 h7 h8
  funext i
  fin_cases i <;> simp [hv0, hv1, hv2, hv3]

/-- **The border `C` has rank `4`** at every point `(t, x, y) ≠ 0`, over every field (Theorem 1.3 (3)). -/
theorem border_rank_C (c : Fin 3 → K) (hc : c ≠ 0) : (borderC c).rank = 4 := by
  rw [borderC_eq, Matrix.rank_transpose]
  exact border_rank_B c hc

/-- `⌊3r/2⌋ ≤ M(r)`: the three-generator space `L_r` (`exists_dim3_space`). -/
theorem le_Mmax_dim3' (r : ℕ) : 3 * r / 2 ≤ Mmax r :=
  le_Mmax_of_exists fun K _ _ => by
    obtain ⟨c, b, L, hc, hn⟩ := exists_dim3_space K r
    exact ⟨_, _, inferInstance, inferInstance, L, hc, hn⟩

/-- `10 + ⌊3k/2⌋ ≤ M(6 + k)`: the space `X(2, 5) ⊕ L_k`. -/
theorem le_Mmax_X' (k : ℕ) : 10 + 3 * k / 2 ≤ Mmax (6 + k) :=
  le_Mmax_of_exists fun K _ _ => by
    obtain ⟨c, b, L, hc, hn⟩ := exists_dim3_space K k
    exact ⟨_, _, inferInstance, inferInstance, dsum (Xsp K) L, by rw [crk_dsum, crk_Xsp, hc],
      by rw [ncrk_dsum, ncrk_Xsp, hn]⟩

/-- **The list of Theorem 1.2 (1)**, with no named input: for Paper III's `M(r)` (`Mmax`),
`M(0), …, M(13) = 0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16, 17, 20, 21`. -/
theorem Mmax_values_0_13_final : Mmax 0 = 0 ∧ Mmax 1 = 1 ∧ Mmax 2 = 3 ∧ Mmax 3 = 4 ∧ Mmax 4 = 6 ∧ Mmax 5 = 7 ∧
    Mmax 6 = 10 ∧ Mmax 7 = 11 ∧ Mmax 8 = 13 ∧ Mmax 9 = 14 ∧ Mmax 10 = 16 ∧ Mmax 11 = 17 ∧ Mmax 12 = 20 ∧
    Mmax 13 = 21 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := H17s_values_1_25
  have h0 : H17s 0 = 0 := H17s_base.1
  have u := Mmax_le_H17s_final
  have l1 : 1 ≤ Mmax 1 := by simpa using le_Mmax_dim3' 1
  have l2 : 3 ≤ Mmax 2 := by simpa using le_Mmax_dim3' 2
  have l3 : 4 ≤ Mmax 3 := by simpa using le_Mmax_dim3' 3
  have l4 : 6 ≤ Mmax 4 := by simpa using le_Mmax_dim3' 4
  have l5 : 7 ≤ Mmax 5 := by simpa using le_Mmax_dim3' 5
  have l6 : 10 ≤ Mmax 6 := by simpa using le_Mmax_X' 0
  have l7 : 11 ≤ Mmax 7 := by simpa using le_Mmax_X' 1
  have l8 : 13 ≤ Mmax 8 := by simpa using le_Mmax_X' 2
  have l9 : 14 ≤ Mmax 9 := by simpa using le_Mmax_X' 3
  have l10 : 16 ≤ Mmax 10 := by simpa using le_Mmax_X' 4
  exact ⟨le_antisymm ((u 0).trans h0.le) (Nat.zero_le _), le_antisymm ((u 1).trans h1.le) l1,
    le_antisymm ((u 2).trans h2.le) l2, le_antisymm ((u 3).trans h3.le) l3, le_antisymm ((u 4).trans h4.le) l4,
    le_antisymm ((u 5).trans h5.le) l5, le_antisymm ((u 6).trans h6.le) l6, le_antisymm ((u 7).trans h7.le) l7,
    le_antisymm ((u 8).trans h8.le) l8, le_antisymm ((u 9).trans h9.le) l9,
    le_antisymm ((u 10).trans h10.le) l10, Mmax_eleven_eq_final, Mmax_twelve_eq_final, Mmax_thirteen_eq_final⟩

end PaperVI
