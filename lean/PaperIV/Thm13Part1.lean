/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Nonvanish

/-!
# Theorem 1.3(1): `MRk_{F_q}(M) = CR(M)` when `CR(M) ≤ q` (`main.tex` lines 139–143, 476–484)

* `MRk_eq_CR`: for an `𝓜_d`-matrix `M` over a finite field `F = F_q` with `CR(M) ≤ q`,
  `MRk_{F_q}(M) = CR(M)`. A nonzero `k × k` minor of `M` over `F(x)` (`k = CR(M)`) is a nonzero
  polynomial homogeneous of degree `k ≤ q` in each tuple, so it is nonzero at some `F_q`-point.
* `sharpEx`, `sharp_at_q_succ`: the threshold is sharp at `k = q + 1` for every `d ≥ 1`: the
  `(q+1) × (q+1)` matrix `diag(x_{1,1}, (x_{1,2} − c x_{1,1})_{c ∈ F_q}) · ∏_{i ≥ 2} x_{i,1}` has
  `CR = q + 1` but `MRk_{F_q} ≤ q`; `sharpEx_MRk_eq`: in fact `MRk_{F_q} = q` (`main.tex` line 484).
-/

open scoped BigOperators Matrix
open MvPolynomial

namespace PaperIV

variable {d : ℕ} {n : Fin d → ℕ} {F : Type*} [Field F]

/-- The determinant of a `k × k` matrix with entries in `𝓜_d` is homogeneous of degree `k` in each tuple. -/
lemma det_isWeightedHomogeneous {k : ℕ} (A : Matrix (Fin k) (Fin k) (MvPolynomial (Var n) F))
    (hA : ∀ x y, IsMultilinOn Finset.univ (A x y)) (i : Fin d) :
    IsWeightedHomogeneous (modeWt i) A.det k := by
  rw [Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  have hprod : IsWeightedHomogeneous (modeWt i) (∏ x, A (σ x) x) k := by
    have := IsWeightedHomogeneous.prod Finset.univ (fun x => A (σ x) x) (fun _ => 1)
      (fun x _ => by simpa using hA (σ x) x i)
    simpa using this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact hprod
  · rw [h, Units.neg_smul, one_smul]; exact hprod.neg

variable {a b : Type*} [Fintype a] [Fintype b]

/-- **Theorem 1.3(1)** (`main.tex` line 139): over `F_q`, an `𝓜_d`-matrix with `CR(M) ≤ q` has
`MRk_{F_q}(M) = CR(M)`. -/
theorem MRk_eq_CR [Fintype F] [DecidableEq F] {M : Matrix a b (MvPolynomial (Var n) F)}
    (hM : IsMdMatrix M) (hk : CR M ≤ Fintype.card F) : MRk M = CR M := by
  apply le_antisymm
  · exact Finset.sup_le fun p _ => rankAt_le_CR M p
  · obtain ⟨f, g, h⟩ := exists_submatrix_det_ne_zero
      (M.map (algebraMap (MvPolynomial (Var n) F) (FractionRing (MvPolynomial (Var n) F))))
    have hP : (M.submatrix f g).det ≠ 0 := by
      intro h0
      apply h
      change ((algebraMap (MvPolynomial (Var n) F) (FractionRing (MvPolynomial (Var n) F))).mapMatrix
        (M.submatrix f g)).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    have hhom := det_isWeightedHomogeneous (M.submatrix f g) (fun x y => hM _ _)
    obtain ⟨p, hp⟩ := exists_eval_ne_zero_of_modeHomog _ hP hk hhom
    have hrank : CR M ≤ rankAt M p := by
      refine le_rank_of_submatrix_det_ne_zero (M.map (eval p)) f g ?_
      change ((eval p).mapMatrix (M.submatrix f g)).det ≠ 0
      rw [← RingHom.map_det]
      exact hp
    exact hrank.trans (Finset.le_sup (f := fun p => rankAt M p) (Finset.mem_univ p))

section Sharp

variable (F) [Fintype F] [DecidableEq F]

/-- The `(q+1) × (q+1)` example of `main.tex` line 482, rows and columns indexed by `Option F`:
`diag(x_{1,1}, (x_{1,2} − c x_{1,1})_{c ∈ F_q}) · ∏_{i ≥ 2} x_{i,1}`. -/
noncomputable def sharpEx (h0 : 0 < d) (hn1 : ∀ i, 0 < n i) (hn0 : 2 ≤ n ⟨0, h0⟩) :
    Matrix (Option F) (Option F) (MvPolynomial (Var n) F) :=
  Matrix.diagonal fun o =>
    Option.elim o (X ⟨⟨0, h0⟩, ⟨0, by omega⟩⟩)
      (fun c => X ⟨⟨0, h0⟩, ⟨1, by omega⟩⟩ - C c * X ⟨⟨0, h0⟩, ⟨0, by omega⟩⟩) *
    ∏ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin d), X ⟨i, ⟨0, hn1 i⟩⟩

variable {F}

omit [Fintype F] [DecidableEq F] in
lemma sharpEx_entry_ne_zero (h0 : 0 < d) (hn1 : ∀ i, 0 < n i) (hn0 : 2 ≤ n ⟨0, h0⟩) (o : Option F) :
    (Option.elim o (X ⟨⟨0, h0⟩, ⟨0, by omega⟩⟩)
      (fun c => X ⟨⟨0, h0⟩, ⟨1, by omega⟩⟩ - C c * X ⟨⟨0, h0⟩, ⟨0, by omega⟩⟩) *
    ∏ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin d), X ⟨i, ⟨0, hn1 i⟩⟩ : MvPolynomial (Var n) F) ≠ 0 := by
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero _)
  rcases o with _ | c
  · exact X_ne_zero _
  · intro h
    have hne : (⟨⟨0, h0⟩, ⟨0, by omega⟩⟩ : Var n) ≠ ⟨⟨0, h0⟩, ⟨1, by omega⟩⟩ := by
      intro h'
      have := congrArg (fun v : Var n => (v.2 : ℕ)) h'
      simp at this
    have := congrArg (eval fun v : Var n => if v = ⟨⟨0, h0⟩, ⟨1, by omega⟩⟩ then (1 : F) else 0) h
    simp only [Option.elim_some, map_sub, map_mul, eval_X, eval_C, ↓reduceIte, hne, mul_zero,
      sub_zero] at this
    exact one_ne_zero this

/-- **Sharpness of `k ≤ q`** (`main.tex` lines 143, 480–484): for every `d ≥ 1` (with `n_1 ≥ 2` and all `n_i ≥ 1`),
`sharpEx` is an `𝓜_d`-matrix with `CR = q + 1` and `MRk_{F_q} ≤ q < CR`. -/
theorem sharp_at_q_succ (h0 : 0 < d) (hn1 : ∀ i, 0 < n i) (hn0 : 2 ≤ n ⟨0, h0⟩) :
    IsMdMatrix (sharpEx F h0 hn1 hn0) ∧ CR (sharpEx F h0 hn1 hn0) = Fintype.card F + 1 ∧
      MRk (sharpEx F h0 hn1 hn0) ≤ Fintype.card F := by
  classical
  set x11 : Var n := ⟨⟨0, h0⟩, ⟨0, by omega⟩⟩ with hx11
  set x12 : Var n := ⟨⟨0, h0⟩, ⟨1, by omega⟩⟩ with hx12
  refine ⟨?_, ?_, ?_⟩
  · -- multilinearity
    intro x y j
    by_cases hxy : x = y
    · subst hxy
      simp only [sharpEx, Matrix.diagonal_apply_eq]
      have hprod : IsWeightedHomogeneous (modeWt j)
          (∏ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin d), (X ⟨i, ⟨0, hn1 i⟩⟩ : MvPolynomial (Var n) F))
          (∑ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin d), modeWt j (⟨i, ⟨0, hn1 i⟩⟩ : Var n)) :=
        IsWeightedHomogeneous.prod _ _ _ fun i _ => isWeightedHomogeneous_X F _ _
      have hlin : IsWeightedHomogeneous (modeWt j)
          (Option.elim x (X x11) (fun c => X x12 - C c * X x11) : MvPolynomial (Var n) F)
          (modeWt j x11) := by
        rcases x with _ | c
        · exact isWeightedHomogeneous_X F _ _
        · have hX12 : IsWeightedHomogeneous (modeWt j) (X x12 : MvPolynomial (Var n) F)
              (modeWt j x11) := isWeightedHomogeneous_X F (modeWt j) x12
          exact hX12.sub ((isWeightedHomogeneous_X F _ x11).C_mul c)
      convert hlin.mul hprod using 1
      simp only [Finset.mem_univ, ite_true]
      by_cases hj : j = ⟨0, h0⟩
      · subst hj
        rw [Finset.sum_eq_zero]
        · simp [modeWt, hx11]
        · intro i hi
          have : i ≠ ⟨0, h0⟩ := Finset.ne_of_mem_erase hi
          simp [modeWt, this]
      · rw [Finset.sum_eq_single j]
        · simp [modeWt, hx11, Ne.symm hj]
        · intro i _ hij
          simp [modeWt, hij]
        · intro hj'
          exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hj'
    · simp only [sharpEx, Matrix.diagonal_apply_ne _ hxy]
      exact isWeightedHomogeneous_zero F _ _
  · -- `CR = q + 1`
    have hdet : (sharpEx F h0 hn1 hn0).det ≠ 0 := by
      rw [sharpEx, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun o _ => sharpEx_entry_ne_zero h0 hn1 hn0 o
    have hdetK : ((sharpEx F h0 hn1 hn0).map
        (algebraMap (MvPolynomial (Var n) F) (FractionRing (MvPolynomial (Var n) F)))).det ≠ 0 := by
      change ((algebraMap (MvPolynomial (Var n) F) (FractionRing (MvPolynomial (Var n) F))).mapMatrix
        (sharpEx F h0 hn1 hn0)).det ≠ 0
      rw [← RingHom.map_det]
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hdet
    unfold CR
    rw [Matrix.rank_of_det_ne_zero hdetK, Fintype.card_option]
  · -- `MRk ≤ q`: every `M(p)` has a zero diagonal entry
    refine Finset.sup_le fun p _ => ?_
    have hdiag : (sharpEx F h0 hn1 hn0).map (eval p) = Matrix.diagonal fun o =>
        eval p (Option.elim o (X x11) (fun c => X x12 - C c * X x11) *
          ∏ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin d), X ⟨i, ⟨0, hn1 i⟩⟩) := by
      refine Matrix.ext fun x y => ?_
      by_cases hxy : x = y
      · subst hxy
        simp only [sharpEx, Matrix.map_apply, Matrix.diagonal_apply_eq]
        rfl
      · simp only [sharpEx, Matrix.map_apply, Matrix.diagonal_apply_ne _ hxy, map_zero]
    obtain ⟨o₀, ho₀⟩ : ∃ o₀ : Option F, eval p (Option.elim o₀ (X x11) (fun c => X x12 - C c * X x11) *
        ∏ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin d), (X ⟨i, ⟨0, hn1 i⟩⟩ : MvPolynomial (Var n) F)) = 0 := by
      by_cases hp : p x11 = 0
      · exact ⟨none, by simp [hp]⟩
      · refine ⟨some (p x12 / p x11), ?_⟩
        simp only [Option.elim, map_mul, map_sub, eval_X, eval_C]
        rw [div_mul_cancel₀ _ hp, sub_self, zero_mul]
    unfold rankAt
    rw [hdiag, Matrix.rank_diagonal]
    have hlt : Fintype.card {o // eval p (Option.elim o (X x11) (fun c => X x12 - C c * X x11) *
        ∏ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin d), (X ⟨i, ⟨0, hn1 i⟩⟩ : MvPolynomial (Var n) F)) ≠ 0} <
        Fintype.card (Option F) :=
      Fintype.card_subtype_lt (fun h => h ho₀)
    rw [Fintype.card_option] at hlt
    omega

/-- In the sharpness example, `MRk_{F_q} = q` exactly (`main.tex` line 484): at the point with
`x_{1,2} = 0` and every other variable `1`, exactly one diagonal entry (`c = 0`) vanishes. -/
theorem sharpEx_MRk_eq (h0 : 0 < d) (hn1 : ∀ i, 0 < n i) (hn0 : 2 ≤ n ⟨0, h0⟩) :
    MRk (sharpEx F h0 hn1 hn0) = Fintype.card F := by
  classical
  refine le_antisymm (sharp_at_q_succ h0 hn1 hn0).2.2 ?_
  set x11 : Var n := ⟨⟨0, h0⟩, ⟨0, by omega⟩⟩ with hx11
  set x12 : Var n := ⟨⟨0, h0⟩, ⟨1, by omega⟩⟩ with hx12
  let p : Var n → F := fun v => if v = x12 then 0 else 1
  have hne : x11 ≠ x12 := by
    intro h'
    have := congrArg (fun v : Var n => (v.2 : ℕ)) h'
    simp at this
  have hprod : eval p (∏ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin d),
      (X ⟨i, ⟨0, hn1 i⟩⟩ : MvPolynomial (Var n) F)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    have hi : (⟨i, ⟨0, hn1 i⟩⟩ : Var n) ≠ x12 := by
      intro h'
      have := congrArg (fun v : Var n => (v.2 : ℕ)) h'
      simp at this
    rw [eval_X]
    simp only [p, hi, ↓reduceIte]
  have hentry : ∀ o : Option F, eval p (Option.elim o (X x11) (fun c => X x12 - C c * X x11) *
      ∏ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin d), (X ⟨i, ⟨0, hn1 i⟩⟩ : MvPolynomial (Var n) F)) ≠ 0 ↔
      o ≠ some 0 := by
    intro o
    rw [map_mul, hprod, mul_one]
    rcases o with _ | c
    · simp [p, hne]
    · simp [p, hne]
  have hdiag : (sharpEx F h0 hn1 hn0).map (eval p) = Matrix.diagonal fun o =>
      eval p (Option.elim o (X x11) (fun c => X x12 - C c * X x11) *
        ∏ i ∈ Finset.univ.erase (⟨0, h0⟩ : Fin d), X ⟨i, ⟨0, hn1 i⟩⟩) := by
    refine Matrix.ext fun x y => ?_
    by_cases hxy : x = y
    · subst hxy
      simp only [sharpEx, Matrix.map_apply, Matrix.diagonal_apply_eq]
      rfl
    · simp only [sharpEx, Matrix.map_apply, Matrix.diagonal_apply_ne _ hxy, map_zero]
  have hrank : rankAt (sharpEx F h0 hn1 hn0) p = Fintype.card F := by
    unfold rankAt
    rw [hdiag, Matrix.rank_diagonal, Fintype.card_congr (Equiv.subtypeEquivRight hentry),
      Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_option, Nat.add_sub_cancel]
  rw [← hrank]
  exact Finset.le_sup (f := fun p => rankAt (sharpEx F h0 hn1 hn0) p) (Finset.mem_univ p)

end Sharp

end PaperIV
