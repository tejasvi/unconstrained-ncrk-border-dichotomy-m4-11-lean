/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Basis

/-!
# Matrices of multilinear forms (`main.tex` lines 68–72)

Variables `x_{i,j}` (`i ∈ [d]`, `j ∈ [n_i]`) form the type `Var n = Σ i : Fin d, Fin (n i)`; the
tuple `x_i` is "mode `i`". For a field `F`:

* `IsMultilinOn T f`: `f ∈ F[x]` is homogeneous of degree `1` in each tuple `x_i`, `i ∈ T`, and of
  degree `0` in the other tuples (`T = [d]`: `f ∈ 𝓜_d`, "individually linear in each tuple").
* `IsMdMatrix M`: an `𝓜_d`-matrix, i.e. all entries in `𝓜_d`.
* `evalS S p`, `pevalM S p M = M[p_S]`: partial evaluation `x_i = p_i` for `i ∈ S`.
* `CR M`: the commutative rank, the rank of `M` over the field of rational functions
  `F(x) = FractionRing F[x]`.
* `rankAt M p = rank_F M(p)` and `MRk M = max_p rank_F M(p)` (finite `F`).
* `PR M`: the partition rank, the least `R` such that `M` is a sum of `R` multilinear outer products
  `u(x_S) v(x_{[d] \ S})ᵀ` with `S ⊆ [d]` varying (`IsPRDecomp`). Every `𝓜_d`-matrix has such a
  decomposition (`exists_hasPRDecomp`), so `PR` is a genuine minimum.
-/

open scoped BigOperators Matrix
open MvPolynomial

namespace PaperIV

/-- The variables `x_{i,j}`, `i ∈ [d]`, `j ∈ [n_i]`. -/
abbrev Var {d : ℕ} (n : Fin d → ℕ) := Σ i : Fin d, Fin (n i)

variable {d : ℕ} {n : Fin d → ℕ}

/-- The weight counting the variables of mode `i`. -/
def modeWt (i : Fin d) : Var n → ℕ := fun v => if v.1 = i then 1 else 0

variable {F : Type*} [Field F]

/-- `f` is multilinear in the modes `T`: homogeneous of degree `1` in each tuple `x_i` (`i ∈ T`) and of
degree `0` in the tuples `x_i` (`i ∉ T`). -/
def IsMultilinOn (T : Finset (Fin d)) (f : MvPolynomial (Var n) F) : Prop :=
  ∀ i, IsWeightedHomogeneous (modeWt i) f (if i ∈ T then 1 else 0)

/-- An `𝓜_d`-matrix (`main.tex` line 68): every entry is multilinear in all `d` modes. -/
def IsMdMatrix {a b : Type*} (M : Matrix a b (MvPolynomial (Var n) F)) : Prop :=
  ∀ x y, IsMultilinOn Finset.univ (M x y)

lemma isMultilinOn_zero (T : Finset (Fin d)) : IsMultilinOn T (0 : MvPolynomial (Var n) F) :=
  fun _ => isWeightedHomogeneous_zero F _ _

lemma IsMultilinOn.add {T : Finset (Fin d)} {f g : MvPolynomial (Var n) F} (hf : IsMultilinOn T f)
    (hg : IsMultilinOn T g) : IsMultilinOn T (f + g) := fun i => (hf i).add (hg i)

lemma IsMultilinOn.sub {T : Finset (Fin d)} {f g : MvPolynomial (Var n) F} (hf : IsMultilinOn T f)
    (hg : IsMultilinOn T g) : IsMultilinOn T (f - g) := fun i => (hf i).sub (hg i)

lemma IsMultilinOn.neg {T : Finset (Fin d)} {f : MvPolynomial (Var n) F} (hf : IsMultilinOn T f) :
    IsMultilinOn T (-f) := fun i => (hf i).neg

lemma IsMultilinOn.C_mul {T : Finset (Fin d)} {f : MvPolynomial (Var n) F} (hf : IsMultilinOn T f)
    (c : F) : IsMultilinOn T (C c * f) := fun i => (hf i).C_mul c

lemma isMultilinOn_one : IsMultilinOn ∅ (1 : MvPolynomial (Var n) F) := by
  intro i
  simpa using isWeightedHomogeneous_one F (modeWt (n := n) i)

lemma IsMdMatrix.sub {a b : Type*} {M N : Matrix a b (MvPolynomial (Var n) F)} (hM : IsMdMatrix M)
    (hN : IsMdMatrix N) : IsMdMatrix (M - N) := fun x y => (hM x y).sub (hN x y)

/-! ### Partial evaluation -/

/-- Substitute `x_i = p_i` for the modes `i ∈ S`. -/
noncomputable def evalS (S : Finset (Fin d)) (p : Var n → F) :
    MvPolynomial (Var n) F →ₐ[F] MvPolynomial (Var n) F :=
  aeval fun v => if v.1 ∈ S then C (p v) else X v

/-- `M[p_S]`: the partial evaluation of a matrix (`main.tex` line 488). -/
noncomputable def pevalM {a b : Type*} (S : Finset (Fin d)) (p : Var n → F)
    (M : Matrix a b (MvPolynomial (Var n) F)) : Matrix a b (MvPolynomial (Var n) F) :=
  M.map (evalS S p)

lemma evalS_empty (p : Var n → F) (f : MvPolynomial (Var n) F) : evalS ∅ p f = f := by
  have : (fun v : Var n => if v.1 ∈ (∅ : Finset (Fin d)) then C (p v) else X v) = X := by
    funext v; simp
  rw [evalS, this, aeval_X_left_apply]

lemma pevalM_empty {a b : Type*} (p : Var n → F) (M : Matrix a b (MvPolynomial (Var n) F)) :
    pevalM ∅ p M = M := by
  exact Matrix.ext fun x y => evalS_empty p _

lemma evalS_univ (p : Var n → F) (f : MvPolynomial (Var n) F) :
    evalS Finset.univ p f = C (eval p f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [evalS]
  | add f g hf hg => rw [map_add, hf, hg, map_add, map_add]
  | mul_X f v hf =>
    rw [map_mul, hf, map_mul, map_mul]
    congr 1
    simp [evalS]

lemma eval_evalS (S : Finset (Fin d)) (p : Var n → F) (f : MvPolynomial (Var n) F) :
    eval p (evalS S p f) = eval p f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [evalS]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f v hf =>
    rw [map_mul, map_mul, hf, map_mul]
    congr 1
    simp only [evalS, aeval_X]
    split_ifs <;> simp

lemma evalS_evalS (S T : Finset (Fin d)) (p : Var n → F) (f : MvPolynomial (Var n) F) :
    evalS T p (evalS S p f) = evalS (S ∪ T) p f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [evalS]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f v hf =>
    rw [map_mul, map_mul, hf, map_mul]
    congr 1
    simp only [evalS, aeval_X, Finset.mem_union]
    by_cases hS : v.1 ∈ S
    · simp [hS]
    · by_cases hT : v.1 ∈ T <;> simp [hS, hT]

lemma evalS_congr (S : Finset (Fin d)) {p p' : Var n → F} (h : ∀ v : Var n, v.1 ∈ S → p v = p' v)
    (f : MvPolynomial (Var n) F) : evalS S p f = evalS S p' f := by
  have : (fun v : Var n => if v.1 ∈ S then C (p v) else X v) =
      fun v => if v.1 ∈ S then C (p' v) else X v := by
    funext v; split_ifs with hv
    · rw [h v hv]
    · rfl
  simp only [evalS, this]

/-- Partial evaluation of the modes `S` turns a form multilinear in `T` into one multilinear in
`T \ S`. -/
lemma isMultilinOn_evalS {T : Finset (Fin d)} {f : MvPolynomial (Var n) F} (hf : IsMultilinOn T f)
    (S : Finset (Fin d)) (p : Var n → F) : IsMultilinOn (T \ S) (evalS S p f) := by
  intro i
  rw [f.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  have hw := hf i (mem_support_iff.mp hs)
  rw [PaperIV.evalS, aeval_monomial, Finsupp.prod]
  have key : ∀ v ∈ s.support, IsWeightedHomogeneous (modeWt i)
      ((if v.1 ∈ S then C (p v) else X v) ^ s v) (if v.1 ∈ S then 0 else s v * modeWt i v) := by
    intro v _
    split_ifs
    · rw [← C_pow]; exact isWeightedHomogeneous_C _ _
    · have := (isWeightedHomogeneous_X F (modeWt (n := n) i) v).pow (s v)
      rwa [smul_eq_mul] at this
  have hprod := IsWeightedHomogeneous.prod _ _ _ key
  have hC := hprod.C_mul (f.coeff s)
  rw [algebraMap_eq]
  convert hC using 1
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  simp only [smul_eq_mul] at hw
  by_cases hiS : i ∈ S
  · have : ∀ v ∈ s.support, (if v.1 ∈ S then 0 else s v * modeWt i v) = 0 := by
      intro v _
      split_ifs with hv
      · rfl
      · have : v.1 ≠ i := fun h => hv (h ▸ hiS)
        simp [modeWt, this]
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
    simp [hiS]
  · have : ∀ v ∈ s.support, (if v.1 ∈ S then 0 else s v * modeWt i v) = s v * modeWt i v := by
      intro v _
      split_ifs with hv
      · have : v.1 ≠ i := fun h => hiS (h ▸ hv)
        simp [modeWt, this]
      · rfl
    rw [Finset.sum_congr rfl this, hw]
    simp [hiS, Finset.mem_sdiff]

lemma IsMdMatrix.pevalM {a b : Type*} {M : Matrix a b (MvPolynomial (Var n) F)} (hM : IsMdMatrix M)
    (S : Finset (Fin d)) (p : Var n → F) (x : a) (y : b) :
    IsMultilinOn (Finset.univ \ S) (PaperIV.pevalM S p M x y) :=
  isMultilinOn_evalS (hM x y) S p

/-! ### Ranks -/

/-- The commutative rank `CR(M)`: the rank of `M` over `F(x) = FractionRing F[x]` (`main.tex` line 71). -/
noncomputable def CR {a b : Type*} [Fintype b] (M : Matrix a b (MvPolynomial (Var n) F)) : ℕ :=
  (M.map (algebraMap (MvPolynomial (Var n) F) (FractionRing (MvPolynomial (Var n) F)))).rank

/-- `rank_F M(p)`. -/
noncomputable def rankAt {a b : Type*} [Fintype b] (M : Matrix a b (MvPolynomial (Var n) F))
    (p : Var n → F) : ℕ :=
  (M.map (eval p)).rank

/-- The max-rank `MRk_F(M) = max_p rank_F M(p)` over a finite field (`main.tex` line 70). -/
noncomputable def MRk [Fintype F] [DecidableEq F] {a b : Type*} [Fintype b]
    (M : Matrix a b (MvPolynomial (Var n) F)) : ℕ :=
  Finset.univ.sup fun p : Var n → F => rankAt M p

/-! ### Partition rank -/

/-- A decomposition of `M` into multilinear outer products `u_t(x_{S_t}) v_t(x_{[d] \ S_t})ᵀ`, indexed by
`ι` (`main.tex` line 72). -/
def IsPRDecomp {a b ι : Type*} [Fintype ι] (M : Matrix a b (MvPolynomial (Var n) F))
    (S : ι → Finset (Fin d)) (u : ι → a → MvPolynomial (Var n) F)
    (v : ι → b → MvPolynomial (Var n) F) : Prop :=
  (∀ t x, IsMultilinOn (S t) (u t x)) ∧ (∀ t y, IsMultilinOn (Finset.univ \ S t) (v t y)) ∧
    M = ∑ t, Matrix.vecMulVec (u t) (v t)

/-- `M` is a sum of `R` multilinear outer products. -/
def HasPRDecomp {a b : Type*} (M : Matrix a b (MvPolynomial (Var n) F)) (R : ℕ) : Prop :=
  ∃ (S : Fin R → Finset (Fin d)) (u : Fin R → a → MvPolynomial (Var n) F)
    (v : Fin R → b → MvPolynomial (Var n) F), IsPRDecomp M S u v

/-- The partition rank `PR_F(M)` (`main.tex` line 72). -/
noncomputable def PR {a b : Type*} (M : Matrix a b (MvPolynomial (Var n) F)) : ℕ :=
  sInf {R | HasPRDecomp M R}

lemma hasPRDecomp_of_isPRDecomp {a b ι : Type*} [Fintype ι] {M : Matrix a b (MvPolynomial (Var n) F)}
    {S : ι → Finset (Fin d)} {u : ι → a → MvPolynomial (Var n) F}
    {v : ι → b → MvPolynomial (Var n) F} (h : IsPRDecomp M S u v) :
    HasPRDecomp M (Fintype.card ι) := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨S ∘ e.symm, u ∘ e.symm, v ∘ e.symm, fun t x => h.1 _ x, fun t y => h.2.1 _ y, ?_⟩
  rw [h.2.2]
  exact (Equiv.sum_comp e.symm (fun t => Matrix.vecMulVec (u t) (v t))).symm

lemma PR_le {a b : Type*} {M : Matrix a b (MvPolynomial (Var n) F)} {R : ℕ} (h : HasPRDecomp M R) :
    PR M ≤ R :=
  Nat.sInf_le h

lemma hasPRDecomp_zero {a b : Type*} : HasPRDecomp (0 : Matrix a b (MvPolynomial (Var n) F)) 0 :=
  ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun t => t.elim0, fun t => t.elim0, by simp⟩

lemma PR_zero {a b : Type*} : PR (0 : Matrix a b (MvPolynomial (Var n) F)) = 0 :=
  Nat.le_zero.mp (PR_le hasPRDecomp_zero)

lemma hasPRDecomp_add {a b : Type*} {A B : Matrix a b (MvPolynomial (Var n) F)} {R₁ R₂ : ℕ}
    (hA : HasPRDecomp A R₁) (hB : HasPRDecomp B R₂) : HasPRDecomp (A + B) (R₁ + R₂) := by
  obtain ⟨S₁, u₁, v₁, h₁⟩ := hA
  obtain ⟨S₂, u₂, v₂, h₂⟩ := hB
  have h : IsPRDecomp (A + B) (Sum.elim S₁ S₂) (Sum.elim u₁ u₂) (Sum.elim v₁ v₂) := by
    refine ⟨fun t x => ?_, fun t y => ?_, ?_⟩
    · rcases t with t | t
      · exact h₁.1 t x
      · exact h₂.1 t x
    · rcases t with t | t
      · exact h₁.2.1 t y
      · exact h₂.2.1 t y
    · rw [Fintype.sum_sum_type, h₁.2.2, h₂.2.2]
      rfl
  have := hasPRDecomp_of_isPRDecomp h
  rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this

/-- Every `𝓜_d`-matrix has a partition-rank decomposition (one term per entry and monomial), so `PR` is
the least length of an actual decomposition. -/
lemma exists_hasPRDecomp {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {M : Matrix a b (MvPolynomial (Var n) F)} (hM : IsMdMatrix M) : ∃ R, HasPRDecomp M R := by
  classical
  let ι := Σ xy : a × b, (M xy.1 xy.2).support
  have h : IsPRDecomp M (fun _ : ι => Finset.univ)
      (fun t => Pi.single t.1.1 (monomial (t.2 : Var n →₀ ℕ) ((M t.1.1 t.1.2).coeff t.2)))
      (fun t => Pi.single t.1.2 1) := by
    refine ⟨fun t x => ?_, fun t y => ?_, ?_⟩
    · by_cases hx : x = t.1.1
      · subst hx
        dsimp only
        rw [Pi.single_eq_same]
        intro i
        have hc := mem_support_iff.mp t.2.2
        have := hM t.1.1 t.1.2 i hc
        exact isWeightedHomogeneous_monomial _ _ _ this
      · dsimp only
        rw [Pi.single_eq_of_ne hx]
        exact isMultilinOn_zero _
    · rw [Finset.sdiff_self]
      by_cases hy : y = t.1.2
      · subst hy
        dsimp only
        rw [Pi.single_eq_same]
        exact isMultilinOn_one
      · dsimp only
        rw [Pi.single_eq_of_ne hy]
        exact isMultilinOn_zero _
    · refine Matrix.ext fun x y => ?_
      rw [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, mul_one]
          conv_lhs => rw [(M x y).as_sum]
          exact (Finset.sum_coe_sort _ (fun s => monomial s ((M x y).coeff s))).symm
        · intro y' _ hy'
          refine Finset.sum_eq_zero fun s _ => ?_
          simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne (Ne.symm hy')]
        · simp
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun s _ => ?_
        simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne (Ne.symm hx')]
      · simp
  exact ⟨_, hasPRDecomp_of_isPRDecomp h⟩

lemma hasPRDecomp_PR {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {M : Matrix a b (MvPolynomial (Var n) F)} (hM : IsMdMatrix M) : HasPRDecomp M (PR M) :=
  Nat.sInf_mem (exists_hasPRDecomp hM)

/-- Subadditivity of partition rank. -/
lemma PR_add_le {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {A B : Matrix a b (MvPolynomial (Var n) F)} (hA : IsMdMatrix A) (hB : IsMdMatrix B) :
    PR (A + B) ≤ PR A + PR B :=
  PR_le (hasPRDecomp_add (hasPRDecomp_PR hA) (hasPRDecomp_PR hB))

end PaperIV
