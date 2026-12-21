/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.M9

/-!
# `R(B) P(B) Q(B) = 0` ([Tom26c, Lemma 3.1(1)] at `k = 1`)

* `block_RPQ`: if `rank(diag(I_r, 0) + u [[P, Q], [R, S]]) ≤ r` for every `u` in an infinite field, then
  `R P Q = 0`. (`TensorRanksII.block_S_RQ` gives `S = 0` and `R Q = 0`.) For `u` off a finite set,
  the Schur complement gives `R (1 + uP)⁻¹ Q = 0`. Since `(1 + uP)⁻¹ = 1 − u P (1 + uP)⁻¹` and `R Q = 0`,
  also `R P (1 + uP)⁻¹ Q = 0`. Hence the polynomial entries of `R P adj(1 + uP) Q` vanish identically;
  `u = 0` gives `R P Q = 0`.
* `block_core_RPQ`: the version for a normalised matrix space.
-/

open scoped BigOperators Matrix
open Polynomial TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K] {r : ℕ} {m' n' : Type*} [Fintype m'] [Fintype n']

omit [Fintype m'] in
theorem block_RPQ [Infinite K] (P : Matrix (Fin r) (Fin r) K) (Q : Matrix (Fin r) n' K)
    (R : Matrix m' (Fin r) K) (S : Matrix m' n' K)
    (h : ∀ u : K, (Matrix.fromBlocks 1 0 0 0 + u • Matrix.fromBlocks P Q R S).rank ≤ r) :
    R * P * Q = 0 := by
  classical
  obtain ⟨hS, hRQ⟩ := block_S_RQ P Q R S h
  set χ : K[X] := (1 + (X : K[X]) • P.map C).det with hχdef
  have hχ0 : eval 0 χ = 1 := by
    rw [hχdef, eval_det_one_add_X_smul, zero_smul, add_zero, Matrix.det_one]
  have hχ : χ ≠ 0 := fun h => by rw [h, eval_zero] at hχ0; exact zero_ne_one hχ0
  set G : Set K := {u | u ≠ 0 ∧ eval u χ ≠ 0} with hGdef
  have hG : G.Infinite := by
    have hfin : ({0} ∪ {x | IsRoot χ x} : Set K).Finite :=
      (Set.finite_singleton 0).union (finite_setOfPred_isRoot hχ)
    refine (hfin.infinite_compl).mono fun u hu => ?_
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      not_or, IsRoot.def] at hu
    exact ⟨hu.1, hu.2⟩
  have hdetG : ∀ u ∈ G, (1 + u • P).det ≠ 0 := fun u hu => by
    rw [← eval_det_one_add_X_smul]; exact hu.2
  -- `R (1 + uP)⁻¹ Q = 0` on `G`
  have hkey : ∀ u ∈ G, R * (1 + u • P)⁻¹ * Q = 0 := fun u hu => by
    have hs := schur_of_rank_le (1 + u • P) (u • Q) (u • R) (u • S) (hdetG u hu)
      (by rw [← fromBlocks_one_add_smul]; exact h u)
    have e : u • R * (1 + u • P)⁻¹ * (u • Q) = u • (u • (R * (1 + u • P)⁻¹ * Q)) := by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
    rw [e, hS, smul_zero] at hs
    have h1 := hs.symm
    rw [smul_eq_zero, smul_eq_zero] at h1
    rcases h1 with h1 | h1 | h1
    · exact absurd h1 hu.1
    · exact absurd h1 hu.1
    · exact h1
  -- `R P (1 + uP)⁻¹ Q = 0` on `G`
  have hP : ∀ u ∈ G, R * P * (1 + u • P)⁻¹ * Q = 0 := fun u hu => by
    have hunit : IsUnit (1 + u • P).det := isUnit_iff_ne_zero.mpr (hdetG u hu)
    have e1 := Matrix.mul_nonsing_inv (1 + u • P) hunit
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at e1
    have e2 : (1 + u • P)⁻¹ = 1 - u • (P * (1 + u • P)⁻¹) := eq_sub_of_add_eq e1
    have h2 : R * (1 + u • P)⁻¹ * Q = R * Q - u • (R * P * (1 + u • P)⁻¹ * Q) := by
      conv_lhs => rw [e2]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
    rw [hkey u hu, hRQ, zero_sub] at h2
    have h3 := h2.symm
    rw [neg_eq_zero, smul_eq_zero] at h3
    rcases h3 with h3 | h3
    · exact absurd h3 hu.1
    · exact h3
  ext i j
  set φ : K[X] := ((R * P).map C * (1 + (X : K[X]) • P.map C).adjugate * Q.map C) i j with hφ
  have hroots : G ⊆ {x | IsRoot φ x} := by
    intro u hu
    show eval u φ = 0
    rw [hφ, eval_adj_entry]
    have hdet := hdetG u hu
    have hinv : R * P * (1 + u • P)⁻¹ * Q =
        ((1 + u • P).det)⁻¹ • (R * P * (1 + u • P).adjugate * Q) := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul]
    have h1 := congrFun (congrFun (hP u hu) i) j
    rw [hinv] at h1
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h1
    rcases mul_eq_zero.mp h1 with h3 | h3
    · exact absurd (inv_eq_zero.mp h3) hdet
    · exact h3
  have hφ0 : φ = 0 := eq_zero_of_infinite_isRoot φ (hG.mono hroots)
  have h2 := congrArg (eval 0) hφ0
  rw [hφ, eval_adj_entry, zero_smul, add_zero, Matrix.adjugate_one, Matrix.mul_one, eval_zero] at h2
  simpa using h2

omit [Fintype m'] in
/-- **`R(B) P(B) Q(B) = 0`** for a normalised matrix space ([Tom26c, Lemma 3.1(1)], `k = 1`). -/
theorem block_core_RPQ [Infinite K] {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)}
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hr : crk L ≤ r) {B : Matrix (Fin r ⊕ m') (Fin r ⊕ n') K}
    (hB : B ∈ L) : B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := by
  apply block_RPQ B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂
  intro u
  rw [Matrix.fromBlocks_toBlocks]
  exact (rank_le_crk (L.add_mem hA (L.smul_mem u hB))).trans hr

end PaperIV
