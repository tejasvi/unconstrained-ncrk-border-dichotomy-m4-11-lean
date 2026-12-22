/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.BorderPoly
import TensorRanksII.NcrkDefs
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Fin.VecNotation

/-!
# Theorem 1.3(1) in the case `δ = 0` (`main.tex` lines 130–141; proof lines 428–436 and 447)

Let `K` be algebraically closed (the paper's `F̄`) and let `P`, `B`, `C` be linear matrices in three variables, given by
their coefficient matrices `P i`, `B i`, `C i` (`i : Fin 3`); at `z ∈ K³` they are `∑ i, z i • P i`, etc.
Suppose `B(z)` has full column rank `k_R` and `C(z)` full row rank `k_Q` at every `z ≠ 0`, and let `M = (P B; C 0)`.

* `border_delta0`: if `P(z)(ker C(z)) ⊆ im B(z)` for every `z`, then `P = B W + A C` for constant matrices `W`, `A`.
* `thm13_1_delta0` (**Theorem 1.3(1), `δ = 0`**): if `crk M ≤ k_Q + k_R` (that is, `δ = crk M − (k_Q + k_R) = 0`),
  then `P = B W + A C` for constant `W`, `A`, and `ncrk M ≤ k_Q + k_R`. Here `crk` and `ncrk` are those of the
  matrix space spanned by the three coefficient matrices of `M` (`TensorRanksII`).

The paper proves the case `δ = 0` with the cohomology vanishing `H¹(ℙ², 𝒪(d)) = 0`. The proof here uses no sheaf
cohomology. On each line `span(e₀ + c e₁, e₂)` through `e₂`, the pencil results of `PaperVI.BorderPoly` give a
unique decomposition. Its coefficients solve a linear system that is affine in `c` and has a unique solution for every
`c`, so by `exists_poly_left_inv` the solution is a polynomial in `c`. By downward induction on the degree, each of its
coefficients of positive degree solves the homogeneous system on the line `span(e₁, e₂)`, so it vanishes; the solution
is constant, and it decomposes `P`.
-/

open Polynomial Matrix Module

namespace PaperVI

/-! ### Vectorizing the unknowns `(A, W)` -/

section Vec

variable {R : Type*} {pR pQ kR kQ : Type*}

/-- The unknowns `(A, W)` as one vector, indexed by `(kQ × pR) ⊕ (kR × pQ)`. -/
def vecAW (A : Matrix pR kQ R) (W : Matrix kR pQ R) : (kQ × pR) ⊕ (kR × pQ) → R :=
  Sum.elim (fun li => A li.2 li.1) (fun lj => W lj.1 lj.2)

/-- The `A`-part of a vector of unknowns. -/
def unA (u : (kQ × pR) ⊕ (kR × pQ) → R) : Matrix pR kQ R := Matrix.of fun i l => u (Sum.inl (l, i))

/-- The `W`-part of a vector of unknowns. -/
def unW (u : (kQ × pR) ⊕ (kR × pQ) → R) : Matrix kR pQ R := Matrix.of fun l j => u (Sum.inr (l, j))

lemma unA_vecAW (A : Matrix pR kQ R) (W : Matrix kR pQ R) : unA (vecAW A W) = A := by
  ext i l
  rfl

lemma unW_vecAW (A : Matrix pR kQ R) (W : Matrix kR pQ R) : unW (vecAW A W) = W := by
  ext l j
  rfl

lemma vecAW_un (u : (kQ × pR) ⊕ (kR × pQ) → R) : vecAW (unA u) (unW u) = u := by
  ext (⟨l, i⟩ | ⟨l, j⟩) <;> rfl

lemma vecAW_zero [Zero R] : vecAW (0 : Matrix pR kQ R) (0 : Matrix kR pQ R) = 0 := by
  ext (⟨l, i⟩ | ⟨l, j⟩) <;> rfl

variable [CommRing R] [DecidableEq pR] [DecidableEq pQ]

/-- The matrix of `(A, W) ↦ A C + B W` on vectorized unknowns. -/
def sysMat (B : Matrix pR kR R) (C : Matrix kQ pQ R) : Matrix (pR × pQ) ((kQ × pR) ⊕ (kR × pQ)) R :=
  Matrix.of fun ij t => Sum.elim (fun li : kQ × pR => if li.2 = ij.1 then C li.1 ij.2 else 0)
    (fun lj : kR × pQ => if lj.2 = ij.2 then B ij.1 lj.1 else 0) t

lemma sysMat_map {S : Type*} [CommRing S] (f : R →+* S) (B : Matrix pR kR R) (C : Matrix kQ pQ R) :
    (sysMat B C).map f = sysMat (B.map f) (C.map f) := by
  ext ⟨i, j⟩ (⟨l, i'⟩ | ⟨l, j'⟩) <;> simp [sysMat, apply_ite f]

variable [Fintype pR] [Fintype pQ] [Fintype kR] [Fintype kQ]

lemma sysMat_mulVec (B : Matrix pR kR R) (C : Matrix kQ pQ R) (u : (kQ × pR) ⊕ (kR × pQ) → R)
    (i : pR) (j : pQ) : (sysMat B C *ᵥ u) (i, j) = (unA u * C + B * unW u) i j := by
  simp only [Matrix.mulVec, dotProduct, sysMat, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.add_apply, Matrix.mul_apply, unA, unW]
  congr 1
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- If a block of the system vanishes, the corresponding matrix equation holds. -/
lemma sysMat_mulVec_eq_zero {B : Matrix pR kR R} {C : Matrix kQ pQ R} {u : (kQ × pR) ⊕ (kR × pQ) → R}
    (h : sysMat B C *ᵥ u = 0) : unA u * C + B * unW u = 0 := by
  ext i j
  have h1 := congrFun h (i, j)
  rwa [sysMat_mulVec] at h1

end Vec

/-! ### The linear system on the lines through `e₂` -/

section Line

variable {K : Type*} [Field K] {pR pQ kR kQ : Type*} [DecidableEq pR] [DecidableEq pQ]

/-- The system for `(A, W)` on the line `span(e₀ + X e₁, e₂)`: the rows `A C(e₀ + X e₁) + B(e₀ + X e₁) W` and
`A C(e₂) + B(e₂) W`. -/
noncomputable def lineSys (B₀ B₁ B₂ : Matrix pR kR K) (C₀ C₁ C₂ : Matrix kQ pQ K) :
    Matrix ((pR × pQ) ⊕ (pR × pQ)) ((kQ × pR) ⊕ (kR × pQ)) K[X] :=
  Matrix.fromRows (sysMat (chartMat B₀ B₁) (chartMat C₀ C₁)) (sysMat (B₂.map Polynomial.C) (C₂.map Polynomial.C))

lemma lineSys_eval (B₀ B₁ B₂ : Matrix pR kR K) (C₀ C₁ C₂ : Matrix kQ pQ K) (c : K) :
    (lineSys B₀ B₁ B₂ C₀ C₁ C₂).map (evalRingHom c) =
      Matrix.fromRows (sysMat (B₀ + c • B₁) (C₀ + c • C₁)) (sysMat B₂ C₂) := by
  have h1 : (sysMat (chartMat B₀ B₁) (chartMat C₀ C₁)).map (evalRingHom c) =
      sysMat (B₀ + c • B₁) (C₀ + c • C₁) := by
    rw [sysMat_map, chartMat_eval, chartMat_eval]
  have h2 : (sysMat (B₂.map Polynomial.C) (C₂.map Polynomial.C)).map (evalRingHom c) = sysMat B₂ C₂ := by
    rw [sysMat_map]
    congr 1 <;> ext <;> simp
  ext (ij | ij) t
  · simp only [lineSys, Matrix.map_apply, Matrix.fromRows_apply_inl]
    rw [← Matrix.map_apply (f := evalRingHom c), h1]
  · simp only [lineSys, Matrix.map_apply, Matrix.fromRows_apply_inr]
    rw [← Matrix.map_apply (f := evalRingHom c), h2]

lemma lineSys_eq_chart (B₀ B₁ B₂ : Matrix pR kR K) (C₀ C₁ C₂ : Matrix kQ pQ K) :
    lineSys B₀ B₁ B₂ C₀ C₁ C₂ =
      chartMat (Matrix.fromRows (sysMat B₀ C₀) (sysMat B₂ C₂)) (Matrix.fromRows (sysMat B₁ C₁) 0) := by
  ext (⟨i, j⟩ | ⟨i, j⟩) (⟨l, i'⟩ | ⟨l, j'⟩) <;>
    simp only [lineSys, sysMat, chartMat_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.map_apply, Matrix.zero_apply] <;>
    split_ifs <;> simp

lemma coeff_chart_mulVec_succ {m n : Type*} [Fintype n] (E₀ E₁ : Matrix m n K) (x : n → K[X]) (N : ℕ) :
    (fun t => ((chartMat E₀ E₁ *ᵥ x) t).coeff (N + 1)) =
      E₀ *ᵥ (fun s => (x s).coeff (N + 1)) + E₁ *ᵥ (fun s => (x s).coeff N) := by
  funext t
  simp only [Matrix.mulVec, dotProduct, chartMat_apply, finsetSum_coeff, Pi.add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm, coeff_mul_lin, mul_comm (E₀ t s), mul_comm (E₁ t s)]

lemma coeff_chart_mulVec_zero {m n : Type*} [Fintype n] (E₀ E₁ : Matrix m n K) (x : n → K[X]) :
    (fun t => ((chartMat E₀ E₁ *ᵥ x) t).coeff 0) = E₀ *ᵥ (fun s => (x s).coeff 0) := by
  funext t
  simp only [Matrix.mulVec, dotProduct, chartMat_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm, coeff_mul_lin_zero, mul_comm]

end Line

/-! ### Theorem 1.3(1), `δ = 0` -/

section Main

variable {K : Type*} [Field K] {pR pQ kR kQ : Type*}

lemma sum_three_line {α : Type*} [AddCommGroup α] [Module K α] (X : Fin 3 → α) (s c r : K) :
    (∑ i, (![s, s * c, r] : Fin 3 → K) i • X i) = s • (X 0 + c • X 1) + r • X 2 := by
  simp [Fin.sum_univ_three, smul_add, mul_smul]

lemma sum_three_line' {α : Type*} [AddCommGroup α] [Module K α] (X : Fin 3 → α) (s r : K) :
    (∑ i, (![0, s, r] : Fin 3 → K) i • X i) = s • X 1 + r • X 2 := by
  simp [Fin.sum_univ_three]

lemma vec_line_ne_zero (s c r : K) (h : s ≠ 0 ∨ r ≠ 0) : (![s, s * c, r] : Fin 3 → K) ≠ 0 := by
  intro h0
  rcases h with h | h
  · exact h (by simpa using congrFun h0 0)
  · exact h (by simpa using congrFun h0 2)

lemma vec_line_ne_zero' (s r : K) (h : s ≠ 0 ∨ r ≠ 0) : (![0, s, r] : Fin 3 → K) ≠ 0 := by
  intro h0
  rcases h with h | h
  · exact h (by simpa using congrFun h0 1)
  · exact h (by simpa using congrFun h0 2)

lemma injective_of_mulVec_eq_zero {m n : Type*} [Fintype n] (M : Matrix m n K)
    (h : ∀ u, M *ᵥ u = 0 → u = 0) : Function.Injective M.mulVec := by
  intro u u' huu'
  exact sub_eq_zero.mp (h _ (by rw [Matrix.mulVec_sub, huu', sub_self]))

lemma fromBlocks_sum (z : Fin 3 → K) (P : Fin 3 → Matrix pR pQ K) (B : Fin 3 → Matrix pR kR K)
    (C : Fin 3 → Matrix kQ pQ K) :
    ∑ i, z i • Matrix.fromBlocks (P i) (B i) (C i) (0 : Matrix kQ kR K) =
      Matrix.fromBlocks (∑ i, z i • P i) (∑ i, z i • B i) (∑ i, z i • C i) 0 := by
  ext (a | a) (b | b) <;> simp [Matrix.sum_apply]

variable [Fintype pR] [Fintype pQ] [Fintype kR] [Fintype kQ]

/-- **The decomposition for `δ = 0`.** If `B(z)` is injective and `C(z)ᵀ` is injective for `z ≠ 0`, and
`P(z)(ker C(z)) ⊆ im B(z)` for every `z`, then `P i = B i W + A C i` for constant `W`, `A`. -/
theorem border_delta0 [IsAlgClosed K] (P : Fin 3 → Matrix pR pQ K) (B : Fin 3 → Matrix pR kR K)
    (C : Fin 3 → Matrix kQ pQ K)
    (hB : ∀ z : Fin 3 → K, z ≠ 0 → Function.Injective (∑ i, z i • B i).mulVec)
    (hC : ∀ z : Fin 3 → K, z ≠ 0 → Function.Injective (∑ i, z i • C i)ᵀ.mulVec)
    (hK : ∀ z : Fin 3 → K, ∀ v : pQ → K, (∑ i, z i • C i) *ᵥ v = 0 →
      ∃ w, (∑ i, z i • P i) *ᵥ v = (∑ i, z i • B i) *ᵥ w) :
    ∃ (W : Matrix kR pQ K) (A : Matrix pR kQ K), ∀ i, P i = B i * W + A * C i := by
  classical
  -- the pencils on the lines `span(e₀ + c e₁, e₂)` and `span(e₁, e₂)`
  have hBc : ∀ c s r : K, (s ≠ 0 ∨ r ≠ 0) →
      Function.Injective (s • (B 0 + c • B 1) + r • B 2).mulVec := fun c s r h => by
    rw [← sum_three_line B s c r]
    exact hB _ (vec_line_ne_zero s c r h)
  have hCc : ∀ c s r : K, (s ≠ 0 ∨ r ≠ 0) →
      Function.Injective (s • (C 0 + c • C 1) + r • C 2)ᵀ.mulVec := fun c s r h => by
    rw [← sum_three_line C s c r]
    exact hC _ (vec_line_ne_zero s c r h)
  have hKc : ∀ c d : K, ∀ v : pQ → K, ((C 0 + c • C 1) + d • C 2) *ᵥ v = 0 →
      ∃ w, ((P 0 + c • P 1) + d • P 2) *ᵥ v = ((B 0 + c • B 1) + d • B 2) *ᵥ w := fun c d v hv => by
    have h1 := hK ![1, 1 * c, d] v (by rw [sum_three_line C 1 c d, one_smul]; exact hv)
    rwa [sum_three_line P 1 c d, sum_three_line B 1 c d, one_smul, one_smul] at h1
  have hB12 : ∀ s r : K, (s ≠ 0 ∨ r ≠ 0) → Function.Injective (s • B 1 + r • B 2).mulVec :=
    fun s r h => by
      rw [← sum_three_line' B s r]
      exact hB _ (vec_line_ne_zero' s r h)
  have hC12 : ∀ s r : K, (s ≠ 0 ∨ r ≠ 0) → Function.Injective (s • C 1 + r • C 2)ᵀ.mulVec :=
    fun s r h => by
      rw [← sum_three_line' C s r]
      exact hC _ (vec_line_ne_zero' s r h)
  -- the system is injective at every `c` (uniqueness on the line)
  have hEinj : ∀ c : K,
      Function.Injective ((lineSys (B 0) (B 1) (B 2) (C 0) (C 1) (C 2)).map (evalRingHom c)).mulVec := by
    intro c
    rw [lineSys_eval]
    apply injective_of_mulVec_eq_zero
    intro u hu
    rw [Matrix.fromRows_mulVec] at hu
    have hu1 : sysMat (B 0 + c • B 1) (C 0 + c • C 1) *ᵥ u = 0 := by
      funext ij
      have := congrFun hu (Sum.inl ij)
      simpa using this
    have hu2 : sysMat (B 2) (C 2) *ᵥ u = 0 := by
      funext ij
      have := congrFun hu (Sum.inr ij)
      simpa using this
    obtain ⟨hA0, hW0⟩ := pencil_unique (B 0 + c • B 1) (B 2) (C 0 + c • C 1) (C 2) (hBc c) (hCc c)
      (unA u) (unW u) (sysMat_mulVec_eq_zero hu1) (sysMat_mulVec_eq_zero hu2)
    rw [← vecAW_un u, hA0, hW0, vecAW_zero]
  obtain ⟨L, hL⟩ := exists_poly_left_inv _ hEinj
  -- the right-hand side and the polynomial solution
  set rhs : (pR × pQ) ⊕ (pR × pQ) → K[X] :=
    Sum.elim (fun ij => chartMat (P 0) (P 1) ij.1 ij.2) (fun ij => Polynomial.C (P 2 ij.1 ij.2)) with hrhs
  set Xv := L *ᵥ rhs with hXv
  have hrhs_eval : ∀ c : K, (fun t => (evalRingHom c) (rhs t)) =
      Sum.elim (fun ij : pR × pQ => (P 0 + c • P 1) ij.1 ij.2) (fun ij => P 2 ij.1 ij.2) := by
    intro c
    funext t
    rcases t with ij | ij
    · simp only [hrhs, Sum.elim_inl, chartMat_apply, coe_evalRingHom, eval_add, eval_C, eval_mul, eval_X,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [hrhs]
  -- at every `c`, `E(c) Xv(c) = rhs(c)`
  have hpt : ∀ c : K, (lineSys (B 0) (B 1) (B 2) (C 0) (C 1) (C 2)).map (evalRingHom c) *ᵥ
      (fun s => (evalRingHom c) (Xv s)) = fun t => (evalRingHom c) (rhs t) := by
    intro c
    obtain ⟨Ac, Wc, h0, h1⟩ := pencil_exists (P 0 + c • P 1) (P 2) (B 0 + c • B 1) (B 2) (C 0 + c • C 1) (C 2)
      (hBc c) (hCc c) (hKc c)
    have hsol : (lineSys (B 0) (B 1) (B 2) (C 0) (C 1) (C 2)).map (evalRingHom c) *ᵥ vecAW Ac Wc =
        fun t => (evalRingHom c) (rhs t) := by
      rw [hrhs_eval, lineSys_eval, Matrix.fromRows_mulVec]
      funext t
      rcases t with ⟨i, j⟩ | ⟨i, j⟩
      · simp only [Sum.elim_inl]
        rw [sysMat_mulVec, unA_vecAW, unW_vecAW, h0]
      · simp only [Sum.elim_inr]
        rw [sysMat_mulVec, unA_vecAW, unW_vecAW, h1]
    have hX : (fun s => (evalRingHom c) (Xv s)) = vecAW Ac Wc := by
      have h2 : (fun s => (evalRingHom c) (Xv s)) =
          L.map (evalRingHom c) *ᵥ (fun t => (evalRingHom c) (rhs t)) := by
        funext s
        rw [hXv, RingHom.map_mulVec]
        rfl
      have hL' : L.map (evalRingHom c) *
          (lineSys (B 0) (B 1) (B 2) (C 0) (C 1) (C 2)).map (evalRingHom c) = 1 := by
        rw [← Matrix.map_mul, hL, map_one_hom]
      rw [h2, ← hsol, Matrix.mulVec_mulVec, hL', Matrix.one_mulVec]
    rw [hX, hsol]
  -- the polynomial identity `E Xv = rhs`
  have hid : lineSys (B 0) (B 1) (B 2) (C 0) (C 1) (C 2) *ᵥ Xv = rhs := by
    funext t
    apply Polynomial.funext
    intro c
    have h1 := congrFun (hpt c) t
    rw [← coe_evalRingHom, RingHom.map_mulVec]
    exact h1
  rw [lineSys_eq_chart] at hid
  set E₀ := Matrix.fromRows (sysMat (B 0) (C 0)) (sysMat (B 2) (C 2)) with hE₀
  set E₁ := Matrix.fromRows (sysMat (B 1) (C 1)) (0 : Matrix (pR × pQ) ((kQ × pR) ⊕ (kR × pQ)) K) with hE₁
  -- coefficients of the identity
  have hco : ∀ N, E₀ *ᵥ (fun s => (Xv s).coeff (N + 1)) + E₁ *ᵥ (fun s => (Xv s).coeff N) =
      fun t => (rhs t).coeff (N + 1) := by
    intro N
    rw [← coeff_chart_mulVec_succ, hid]
  have hco0 : E₀ *ᵥ (fun s => (Xv s).coeff 0) = fun t => (rhs t).coeff 0 := by
    rw [← coeff_chart_mulVec_zero, hid]
  have hrhs_hi : ∀ N, (fun t => (rhs t).coeff (N + 1 + 1)) = 0 := by
    intro N
    funext t
    rcases t with ij | ij
    · simp [hrhs, chartMat_apply]
    · simp [hrhs]
  -- all coefficients of positive degree vanish
  obtain ⟨D₀, hD₀⟩ : ∃ D, ∀ N, D < N → (fun s => (Xv s).coeff N) = 0 := by
    refine ⟨Finset.univ.sup (fun s => (Xv s).natDegree), fun N hN => ?_⟩
    funext s
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Finset.le_sup (f := fun s => (Xv s).natDegree) (Finset.mem_univ s)) hN)
  have key : ∀ k N, D₀ < N + 1 + k → (fun s => (Xv s).coeff (N + 1)) = 0 := by
    intro k
    induction k with
    | zero => intro N hN; exact hD₀ (N + 1) (by omega)
    | succ k ih =>
      intro N hN
      have hN1 : (fun s => (Xv s).coeff (N + 1 + 1)) = 0 := ih (N + 1) (by omega)
      set u := fun s => (Xv s).coeff (N + 1) with hu
      -- the `e₁`-row: coefficient `N + 2`
      have h1 := hco (N + 1)
      rw [hN1, Matrix.mulVec_zero, zero_add, hrhs_hi N] at h1
      have hu1 : sysMat (B 1) (C 1) *ᵥ u = 0 := by
        funext ij
        have := congrFun h1 (Sum.inl ij)
        simpa [hE₁, Matrix.fromRows_mulVec] using this
      -- the `e₂`-row: coefficient `N + 1`
      have h2 := hco N
      have hu2 : sysMat (B 2) (C 2) *ᵥ u = 0 := by
        funext ij
        have := congrFun h2 (Sum.inr ij)
        simpa [hE₀, hE₁, Matrix.fromRows_mulVec, hrhs, coeff_C] using this
      obtain ⟨hA0, hW0⟩ := pencil_unique (B 1) (B 2) (C 1) (C 2) hB12 hC12 (unA u) (unW u)
        (sysMat_mulVec_eq_zero hu1) (sysMat_mulVec_eq_zero hu2)
      rw [← vecAW_un u, hA0, hW0, vecAW_zero]
  have hpos : ∀ N, (fun s => (Xv s).coeff (N + 1)) = 0 := fun N => key (D₀ + 1) N (by omega)
  -- the constant solution
  set X₀ := fun s => (Xv s).coeff 0 with hX₀
  have hrow0 : sysMat (B 0) (C 0) *ᵥ X₀ = fun ij => P 0 ij.1 ij.2 := by
    funext ij
    have := congrFun hco0 (Sum.inl ij)
    simpa [hE₀, Matrix.fromRows_mulVec, hrhs, chartMat_apply] using this
  have hrow2 : sysMat (B 2) (C 2) *ᵥ X₀ = fun ij => P 2 ij.1 ij.2 := by
    funext ij
    have := congrFun hco0 (Sum.inr ij)
    simpa [hE₀, Matrix.fromRows_mulVec, hrhs] using this
  have hrow1 : sysMat (B 1) (C 1) *ᵥ X₀ = fun ij => P 1 ij.1 ij.2 := by
    have h1 := hco 0
    rw [hpos 0, Matrix.mulVec_zero, zero_add] at h1
    funext ij
    have := congrFun h1 (Sum.inl ij)
    simpa [hE₁, Matrix.fromRows_mulVec, hrhs, chartMat_apply, coeff_C] using this
  have hmat : ∀ i : Fin 3, sysMat (B i) (C i) *ᵥ X₀ = (fun ij => P i ij.1 ij.2) → P i = B i * unW X₀ + unA X₀ * C i := by
    intro i hi
    ext a b
    have := congrFun hi (a, b)
    rw [sysMat_mulVec] at this
    rw [← this, Matrix.add_apply, Matrix.add_apply, add_comm]
  refine ⟨unW X₀, unA X₀, fun i => ?_⟩
  fin_cases i
  · exact hmat 0 hrow0
  · exact hmat 1 hrow1
  · exact hmat 2 hrow2

/-- **Theorem 1.3(1), case `δ = 0`** (`main.tex` lines 130–141; the bound on `ncrk` as at line 447). Let `K` be algebraically closed, and let
`M = (P B; C 0)` be a linear matrix in three variables, with coefficient matrices `P i`, `B i`, `C i`. Suppose that
`B(z)` has rank `k_R` (constant column rank) and `C(z)` has rank `k_Q` (constant row rank) for every `z ≠ 0`, and that
`crk M ≤ k_Q + k_R`, i.e. `δ = crk M − (k_Q + k_R) = 0`. Then `P = B W + A C` for constant matrices `W`, `A`, and
`ncrk M ≤ k_Q + k_R`. -/
theorem thm13_1_delta0 [IsAlgClosed K] (P : Fin 3 → Matrix pR pQ K) (B : Fin 3 → Matrix pR kR K)
    (C : Fin 3 → Matrix kQ pQ K)
    (hB : ∀ z : Fin 3 → K, z ≠ 0 → (∑ i, z i • B i).rank = Fintype.card kR)
    (hC : ∀ z : Fin 3 → K, z ≠ 0 → (∑ i, z i • C i).rank = Fintype.card kQ)
    (hδ : TensorRanksII.crk (Submodule.span K
      (Set.range fun i : Fin 3 => Matrix.fromBlocks (P i) (B i) (C i) (0 : Matrix kQ kR K))) ≤
        Fintype.card kQ + Fintype.card kR) :
    (∃ (W : Matrix kR pQ K) (A : Matrix pR kQ K), ∀ i, P i = B i * W + A * C i) ∧
    TensorRanksII.ncrk (Submodule.span K
      (Set.range fun i : Fin 3 => Matrix.fromBlocks (P i) (B i) (C i) (0 : Matrix kQ kR K))) ≤
        Fintype.card kQ + Fintype.card kR := by
  classical
  set L := Submodule.span K
    (Set.range fun i : Fin 3 => Matrix.fromBlocks (P i) (B i) (C i) (0 : Matrix kQ kR K)) with hL
  have hBi : ∀ z : Fin 3 → K, z ≠ 0 → Function.Injective (∑ i, z i • B i).mulVec :=
    fun z hz => injective_of_rank_eq_card _ (hB z hz)
  have hCi : ∀ z : Fin 3 → K, z ≠ 0 → Function.Injective (∑ i, z i • C i)ᵀ.mulVec :=
    fun z hz => injective_of_rank_eq_card _ (by rw [Matrix.rank_transpose]; exact hC z hz)
  have hmem : ∀ z : Fin 3 → K, Matrix.fromBlocks (∑ i, z i • P i) (∑ i, z i • B i) (∑ i, z i • C i)
      (0 : Matrix kQ kR K) ∈ L := by
    intro z
    rw [← fromBlocks_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hK : ∀ z : Fin 3 → K, ∀ v : pQ → K, (∑ i, z i • C i) *ᵥ v = 0 →
      ∃ w, (∑ i, z i • P i) *ᵥ v = (∑ i, z i • B i) *ᵥ w := by
    intro z v hv
    by_cases hz : z = 0
    · subst hz
      exact ⟨0, by simp⟩
    · exact ker_sub_range_of_rank_le _ _ _ (hBi z hz) (hCi z hz)
        ((TensorRanksII.rank_le_crk (hmem z)).trans hδ) v hv
  obtain ⟨W, A, hdec⟩ := border_delta0 P B C hBi hCi hK
  refine ⟨⟨W, A, hdec⟩, ?_⟩
  -- the compression `U = {(v, -W v)}`, `Y = {(A x, x)}`
  let gU : (pQ → K) →ₗ[K] (pQ ⊕ kR → K) :=
    { toFun := fun v => Sum.elim v (-(W *ᵥ v))
      map_add' := by
        intro x y
        ext (i | i)
        · simp
        · simp [Matrix.mulVec_add]
          abel
      map_smul' := by
        intro a x
        ext (i | i) <;> simp [Matrix.mulVec_smul] }
  let gY : (kQ → K) →ₗ[K] (pR ⊕ kQ → K) :=
    { toFun := fun x => Sum.elim (A *ᵥ x) x
      map_add' := by
        intro x y
        ext (i | i) <;> simp [Matrix.mulVec_add]
      map_smul' := by
        intro a x
        ext (i | i) <;> simp [Matrix.mulVec_smul] }
  have hgU : Function.Injective gU := by
    intro x y hxy
    funext i
    have := congrFun hxy (Sum.inl i)
    simpa [gU] using this
  have hgY : Function.Injective gY := by
    intro x y hxy
    funext i
    have := congrFun hxy (Sum.inr i)
    simpa [gY] using this
  have hcomp : TensorRanksII.IsCompression L (LinearMap.range gU) (LinearMap.range gY) := by
    intro M hM u hu
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hu
    obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hM
    rw [fromBlocks_sum]
    have hPz : (∑ i, z i • P i) = (∑ i, z i • B i) * W + A * (∑ i, z i • C i) := by
      rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdec i, smul_add, Matrix.smul_mul, Matrix.mul_smul]
    refine ⟨(∑ i, z i • C i) *ᵥ v, ?_⟩
    ext (i | k)
    · simp only [gY, gU, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Matrix.fromBlocks_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr, hPz, Matrix.add_mulVec, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec, Pi.add_apply, Pi.neg_apply]
      ring
    · simp [gY, gU, Matrix.fromBlocks_mulVec]
  have h := TensorRanksII.ncrk_le_of_compression hcomp
  rw [LinearMap.finrank_range_of_inj hgU, LinearMap.finrank_range_of_inj hgY,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h
  omega

end Main

end PaperVI
