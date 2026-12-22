/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.MasterPt

/-!
# The pencil step of Proposition 2.2

* `A_pencil_eq`: `A₀ + ε A₁ = D_ε (E + ε N)` with `D_ε = diag(1 on C_unc, ε⁻¹ elsewhere)`. This uses that `E`
  vanishes off the `C_unc` rows. So `rank(A₀ + ε A₁) = rank(E + ε N)`, which is the rank of a member of the space
  `Q₀,₁₂` (for `ε ≠ 0`).
* `pencil_step`: `rank A₀ + indRank(A₀, A₁) ≤ crk Q₀,₁₂` (`pencil_rank`, i.e. the pencil form of Lemma 2.1).
* `master_pt`: at every member `X ∈ Q₀`, `|C_unc| + rank Q_c(X) ≤ crk Q₀,₁₂` and
  `rank B̂'(X) + rank Q_Q(X) ≤ crk Q₀,₁₂ + rank Q_c,₂₁(X)`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVII

variable {K : Type*} [Field K]

section Pencil

variable {Cu C1 C2 Rc J1 J2 : Type*} [Fintype Cu] [Fintype C1] [Fintype C2] [Fintype Rc] [Fintype J1]
  [Fintype J2] [DecidableEq Cu] [DecidableEq C1] [DecidableEq C2] [DecidableEq Rc]

omit [Fintype Cu] [Fintype C1] [Fintype C2] [Fintype Rc] [Fintype J1] [Fintype J2] [DecidableEq C1]
  [DecidableEq C2] [DecidableEq Rc] in
lemma Emat_noncu {i : (Cu ⊕ (C1 ⊕ C2)) ⊕ Rc} (hi : isCuB i = false) (j : Cu ⊕ (J1 ⊕ J2)) :
    Emat (K := K) i j = 0 := by
  rcases i with (a | c) | r
  · simp [isCuB] at hi
  · cases j <;> rfl
  · cases j <;> rfl

omit [Fintype J1] [Fintype J2] in
lemma A_pencil_eq (N : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K) (ε : K) (hε : ε ≠ 0) :
    A0m N + ε • A1m N =
      Matrix.diagonal (fun i => if isCuB i then (1 : K) else ε⁻¹) * (Emat + ε • N) := by
  classical
  ext i j
  rw [Matrix.diagonal_mul]
  by_cases h : isCuB i
  · simp [A0m, A1m, h]
  · have h' : isCuB i = false := by simpa using h
    simp [A0m, A1m, h', Emat_noncu h', hε]

/-- **The pencil step**: `rank A₀ + indRank(A₀, A₁) ≤ crk L` whenever `E, N ∈ L`. -/
theorem pencil_step [Infinite K] (L : Submodule K (Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K))
    (hE : Emat ∈ L) {N : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K} (hN : N ∈ L) :
    (A0m N).rank + indRank (A0m N) (A1m N) ≤ crk L := by
  classical
  obtain ⟨ε, hε⟩ :=
    ((pencil_rank (A0m N) (A1m N)).union (Set.finite_singleton (0 : K))).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or,
    not_not] at hε
  obtain ⟨h1, h0⟩ := hε
  have hdet : IsUnit (Matrix.diagonal (fun i : (Cu ⊕ (C1 ⊕ C2)) ⊕ Rc =>
      if isCuB i then (1 : K) else ε⁻¹)).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    split_ifs <;> simp [h0]
  calc (A0m N).rank + indRank (A0m N) (A1m N) ≤ (A0m N + ε • A1m N).rank := h1
    _ = (Emat + ε • N).rank := by
        rw [A_pencil_eq N ε h0, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet]
    _ ≤ crk L := rank_le_crk (L.add_mem hE (L.smul_mem ε hN))

end Pencil

section Q0

variable {Cu C1 C2 Rc Ru J1 J2 : Type} [Fintype Cu] [Fintype C1] [Fintype C2] [Fintype Rc] [Fintype Ru]
  [Fintype J1] [Fintype J2] [DecidableEq Cu] [DecidableEq C1] [DecidableEq C2] [DecidableEq Rc]
  [DecidableEq Ru] [DecidableEq J1] [DecidableEq J2]

omit [Fintype Cu] [Fintype C1] [Fintype C2] [Fintype Rc] [Fintype Ru] [Fintype J1] [Fintype J2]
  [DecidableEq Rc] [DecidableEq Ru] [DecidableEq J1] [DecidableEq J2] in
lemma blkQ012_B0 :
    blkQ012 (Matrix.fromBlocks 1 0 0 0 :
      Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru)) ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) K) = Emat := by
  ext i j
  rcases i with (a | c) | r <;> rcases j with b | j <;> simp [Emat, Matrix.one_apply]

omit [Fintype Ru] [DecidableEq Ru] [DecidableEq J1] [DecidableEq J2] in
/-- **The pointwise consequences of the pencil step** at a member `X ∈ Q₀`. -/
theorem master_pt [Infinite K]
    {Q₀ : Submodule K (Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru)) ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) K)}
    (hB0 : Matrix.fromBlocks 1 0 0 0 ∈ Q₀) (hcrk : crk Q₀ ≤ Fintype.card (Cu ⊕ (C1 ⊕ C2)))
    (hQcz : ∀ X ∈ Q₀, ∀ (i : C2) (j : J2), X (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j)) = 0)
    {X : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru)) ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) K} (hX : X ∈ Q₀) :
    Fintype.card Cu + (blkQc X).rank ≤ crk (Q₀.map blkQ012) ∧
      (blkBhat X).rank + (blkQQ X).rank ≤ crk (Q₀.map blkQ012) + (blkQc21 X).rank := by
  have hE : Emat ∈ Q₀.map (blkQ012 (K := K) (Cu := Cu) (C1 := C1) (C2 := C2) (Rc := Rc) (Ru := Ru)
      (J1 := J1) (J2 := J2)) := by
    rw [← blkQ012_B0 (K := K) (Cu := Cu) (C1 := C1) (C2 := C2) (Rc := Rc) (Ru := Ru) (J1 := J1)
      (J2 := J2)]
    exact Submodule.mem_map_of_mem hB0
  have hN : blkQ012 X ∈ Q₀.map blkQ012 := Submodule.mem_map_of_mem hX
  have hS := (block_core_gen hB0 hcrk hX).1
  have hRJ : ∀ (r : Rc) (j : J1 ⊕ J2), blkQ012 X (Sum.inr r) (Sum.inr j) = 0 := fun r j => by
    have := congrFun (congrFun hS (Sum.inl r)) j
    simpa [Matrix.toBlocks₂₂] using this
  have hCJ : ∀ (c : C2) (j : J2),
      blkQ012 X (Sum.inl (Sum.inr (Sum.inr c))) (Sum.inr (Sum.inr j)) = 0 := fun c j => by
    simpa using hQcz X hX c j
  have h1 := pencil_step _ hE hN
  have h2 := rank_A0_ge (blkQ012 X)
  have h3 := bhat_core (blkQ012 X) hRJ hCJ
  have e1 : Qcm (blkQ012 X) = blkQc X := rfl
  have e2 : Bhm (blkQ012 X) = blkBhat X := by
    ext i j; rcases i with c | r <;> rcases j with a | j <;> rfl
  have e3 : QQm (blkQ012 X) = blkQQ X := rfl
  have e4 : Qc21m (blkQ012 X) = blkQc21 X := rfl
  rw [e1] at h2 h3
  rw [e2, e3, e4] at h3
  constructor <;> omega

end Q0

end PaperVII
