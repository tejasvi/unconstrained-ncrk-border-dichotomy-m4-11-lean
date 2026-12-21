/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.NcrkDefs
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Invariance of `crk`, `ncrk` under `L ↦ P L Q`, and the rank normal form (`main.tex` line 463)

* `transport P Q L = {P B Q : B ∈ L}` for `P`, `Q` with one- or two-sided inverses `P'`, `Q'` (possibly re-indexing);
  `crk_transport`, `ncrk_transport`: both ranks are unchanged.
* `exists_normal_form`: every `A ∈ Mat_{m × n}(K)` of rank `r` satisfies `P A Q = fromBlocks 1 0 0 0`
  for invertible `P : Mat_{(r ⊕ ·) × m}`, `Q : Mat_{n × (r ⊕ ·)}` ("choose bases with
  `A = diag(I_r, 0)`", `main.tex` line 463).
-/

open scoped BigOperators Matrix
open Module

namespace TensorRanksII

section Transport

variable {K : Type*} [Field K] {m n m₀ n₀ : Type*} [Fintype m] [Fintype n] [Fintype m₀]
  [Fintype n₀]

/-- The linear map `B ↦ P B Q`. -/
def transMap (P : Matrix m₀ m K) (Q : Matrix n n₀ K) : Matrix m n K →ₗ[K] Matrix m₀ n₀ K where
  toFun B := P * B * Q
  map_add' B C := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c B := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- The transported space `P L Q = {P B Q : B ∈ L}`. -/
def transport (P : Matrix m₀ m K) (Q : Matrix n n₀ K) (L : Submodule K (Matrix m n K)) :
    Submodule K (Matrix m₀ n₀ K) :=
  L.map (transMap P Q)

omit [Fintype m₀] [Fintype n₀] in
lemma mem_transport {P : Matrix m₀ m K} {Q : Matrix n n₀ K} {L : Submodule K (Matrix m n K)}
    {X : Matrix m₀ n₀ K} : X ∈ transport P Q L ↔ ∃ B ∈ L, P * B * Q = X := by
  rw [transport, Submodule.mem_map]; rfl

lemma rank_transMap_eq [DecidableEq m] [DecidableEq n] {P : Matrix m₀ m K} {P' : Matrix m m₀ K} {Q : Matrix n n₀ K}
    {Q' : Matrix n₀ n K} (hP : P' * P = 1) (hQ : Q * Q' = 1) (B : Matrix m n K) :
    (P * B * Q).rank = B.rank := by
  refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)) ?_
  have hB : B = P' * (P * B * Q) * Q' := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ, Matrix.mul_one, ← Matrix.mul_assoc, hP,
      Matrix.one_mul]
  calc B.rank = (P' * (P * B * Q) * Q').rank := by rw [← hB]
    _ ≤ (P * B * Q).rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- `crk(P L Q) = crk L` when `P' P = 1` and `Q Q' = 1`. -/
theorem crk_transport [DecidableEq m] [DecidableEq n] {P : Matrix m₀ m K} {P' : Matrix m m₀ K} {Q : Matrix n n₀ K}
    {Q' : Matrix n₀ n K} (hP : P' * P = 1) (hQ : Q * Q' = 1) (L : Submodule K (Matrix m n K)) :
    crk (transport P Q L) = crk L := by
  apply le_antisymm
  · obtain ⟨X, hX, hXr⟩ := exists_rank_eq_crk (transport P Q L)
    obtain ⟨B, hB, rfl⟩ := mem_transport.mp hX
    rw [← hXr, rank_transMap_eq hP hQ]
    exact rank_le_crk hB
  · obtain ⟨A, hA, hAr⟩ := exists_rank_eq_crk L
    rw [← hAr, ← rank_transMap_eq hP hQ A]
    exact rank_le_crk (mem_transport.mpr ⟨A, hA, rfl⟩)

omit [Fintype m₀] [Fintype m] [Fintype n] [Fintype n₀] in
lemma finrank_map_mulVecLin {m' m'' : Type*} [Fintype m'] [DecidableEq m'] {P : Matrix m'' m' K}
    {P' : Matrix m' m'' K} [Fintype m''] (hP : P' * P = 1) (Y : Submodule K (m' → K)) :
    finrank K (Y.map P.mulVecLin) = finrank K Y := by
  have hinj : Function.Injective P.mulVecLin := by
    intro u v huv
    have h1 : P' *ᵥ (P *ᵥ u) = P' *ᵥ (P *ᵥ v) := by
      simp only [Matrix.mulVecLin_apply] at huv; rw [huv]
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj Y)).symm

/-- `ncrk(P L Q) ≤ ncrk L` for `P' P = 1`, `Q Q' = 1` and `|n₀| = |n|`. -/
theorem ncrk_transport_le [DecidableEq m] [DecidableEq n] {P : Matrix m₀ m K} {P' : Matrix m m₀ K} {Q : Matrix n n₀ K}
    {Q' : Matrix n₀ n K} (hP : P' * P = 1) (hQ : Q * Q' = 1)
    (hcard : Fintype.card n₀ = Fintype.card n) (L : Submodule K (Matrix m n K)) :
    ncrk (transport P Q L) ≤ ncrk L := by
  obtain ⟨U, Y, hc, hsize⟩ := exists_compression_eq_ncrk L
  have hc' : IsCompression (transport P Q L) (U.map Q'.mulVecLin) (Y.map P.mulVecLin) := by
    intro X hX u' hu'
    obtain ⟨B, hB, rfl⟩ := mem_transport.mp hX
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hu'
    refine Submodule.mem_map.mpr ⟨B *ᵥ u, hc B hB u hu, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ, Matrix.mul_one]
  have hQ'inj : Q * Q' = 1 := hQ
  refine (ncrk_le_of_compression hc').trans (le_of_eq ?_)
  rw [finrank_map_mulVecLin hP, finrank_map_mulVecLin hQ'inj, hcard, hsize]

lemma transport_transport [DecidableEq m] [DecidableEq n] {P : Matrix m₀ m K} {P' : Matrix m m₀ K} {Q : Matrix n n₀ K}
    {Q' : Matrix n₀ n K} (hP : P' * P = 1) (hQ : Q * Q' = 1) (L : Submodule K (Matrix m n K)) :
    transport P' Q' (transport P Q L) = L := by
  ext B
  simp only [mem_transport]
  constructor
  · rintro ⟨X, ⟨C, hC, rfl⟩, rfl⟩
    rwa [show P' * (P * C * Q) * Q' = (P' * P) * C * (Q * Q') by simp only [Matrix.mul_assoc],
      hP, hQ, Matrix.one_mul, Matrix.mul_one]
  · intro hB
    refine ⟨P * B * Q, ⟨B, hB, rfl⟩, ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ, Matrix.mul_one, ← Matrix.mul_assoc, hP,
      Matrix.one_mul]

/-- `ncrk(P L Q) = ncrk L` for two-sided invertible `P`, `Q` (`hcard` is implied by `hQ`, `hQ2`, but kept for
simplicity). -/
theorem ncrk_transport [DecidableEq m] [DecidableEq n] [DecidableEq m₀] [DecidableEq n₀]
    {P : Matrix m₀ m K} {P' : Matrix m m₀ K} {Q : Matrix n n₀ K}
    {Q' : Matrix n₀ n K} (hP : P' * P = 1) (hP2 : P * P' = 1) (hQ : Q * Q' = 1)
    (hQ2 : Q' * Q = 1) (hcard : Fintype.card n₀ = Fintype.card n)
    (L : Submodule K (Matrix m n K)) : ncrk (transport P Q L) = ncrk L := by
  refine le_antisymm (ncrk_transport_le hP hQ hcard L) ?_
  have h := ncrk_transport_le hP2 hQ2 hcard.symm (transport P Q L)
  rwa [transport_transport hP hQ] at h

end Transport

section NormalForm

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- **Rank normal form** for rectangular matrices: `P A Q = fromBlocks 1 0 0 0` with `P`, `Q`
invertible. -/
theorem exists_normal_form (A : Matrix m n K) :
    ∃ (P : Matrix (Fin A.rank ⊕ Fin (Fintype.card m - A.rank)) m K)
      (P' : Matrix m (Fin A.rank ⊕ Fin (Fintype.card m - A.rank)) K)
      (Q : Matrix n (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) K)
      (Q' : Matrix (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) n K),
      P' * P = 1 ∧ P * P' = 1 ∧ Q * Q' = 1 ∧ Q' * Q = 1 ∧ P * A * Q = Matrix.fromBlocks 1 0 0 0 := by
  classical
  set f := Matrix.toLin' A with hf
  set r := A.rank with hr
  have hrank : finrank K (LinearMap.range f) = r := by
    rw [hr, Matrix.rank, hf, Matrix.toLin'_apply']
  have hrn : finrank K (LinearMap.range f) + finrank K (LinearMap.ker f) = Fintype.card n := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (LinearMap.range f)
  have hCdim : finrank K C = r := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  have hkdim : finrank K (LinearMap.ker f) = Fintype.card n - r := by omega
  have hDdim : finrank K D = Fintype.card m - r := by
    have := Submodule.finrank_add_eq_of_isCompl hD
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  let cb : Basis (Fin r) K C := Module.finBasisOfFinrankEq K C hCdim
  let kb : Basis (Fin (Fintype.card n - r)) K (LinearMap.ker f) :=
    Module.finBasisOfFinrankEq K _ hkdim
  let db : Basis (Fin (Fintype.card m - r)) K D := Module.finBasisOfFinrankEq K D hDdim
  let e1 : C ≃ₗ[K] LinearMap.range f :=
    (Submodule.quotientEquivOfIsCompl (LinearMap.ker f) C hC).symm.trans f.quotKerEquivRange
  have he1 : ∀ c : C, (e1 c : m → K) = f c := fun c => by
    simp [e1, Submodule.quotientEquivOfIsCompl, LinearMap.quotKerEquivRange_apply_mk]
  let rb : Basis (Fin r) K (LinearMap.range f) := cb.map e1
  let bV : Basis (Fin r ⊕ Fin (Fintype.card n - r)) K (n → K) :=
    (cb.prod kb).map (Submodule.prodEquivOfIsCompl C (LinearMap.ker f) hC.symm)
  let bW : Basis (Fin r ⊕ Fin (Fintype.card m - r)) K (m → K) :=
    (rb.prod db).map (Submodule.prodEquivOfIsCompl (LinearMap.range f) D hD)
  have hbV1 : ∀ i, bV (Sum.inl i) = (cb i : n → K) := fun i => by
    simp [bV, Basis.prod_apply]
  have hbV2 : ∀ j, bV (Sum.inr j) = (kb j : n → K) := fun j => by
    simp [bV, Basis.prod_apply]
  have hbW1 : ∀ i, bW (Sum.inl i) = f (cb i) := fun i => by
    simp [bW, Basis.prod_apply, rb, he1]
  have hfk : ∀ j, f (kb j) = 0 := fun j => (kb j).2
  have hmat : LinearMap.toMatrix bV bW f = Matrix.fromBlocks 1 0 0 0 := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rcases j with j | j
    · rw [hbV1, ← hbW1, Basis.repr_self]
      rcases i with i | i
      · simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
      · simp
    · rw [hbV2, hfk, map_zero]
      rcases i with i | i <;> simp
  let stdV := Pi.basisFun K n
  let stdW := Pi.basisFun K m
  refine ⟨bW.toMatrix stdW, stdW.toMatrix bW, stdV.toMatrix bV, bV.toMatrix stdV,
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _,
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _, ?_⟩
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bV stdV bW stdW f
  have h2 : LinearMap.toMatrix stdV stdW f = A := by
    show LinearMap.toMatrix (Pi.basisFun K n) (Pi.basisFun K m) (Matrix.toLin' A) = A
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.toLin'_apply]
  rw [h2] at h
  rw [h, hmat]

end NormalForm

end TensorRanksII
