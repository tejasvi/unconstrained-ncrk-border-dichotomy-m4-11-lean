/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Digits.Defs

/-!
# Commutative and non-commutative rank of matrix spaces (`main.tex` lines 174, 176–187, 405)

For a field `K` and a linear subspace `L ⊆ Mat_{m × n}(K)`:

* `crk L = max_{A ∈ L} rank A`, the commutative rank (`main.tex` line 174, over `K = F̄`).
* `IsCompression L U Y`: subspaces `U ≤ K^n` and `Y ≤ K^m` with `A(U) ⊆ Y` for every `A ∈ L`. This
  is a `(p, q)`-compression in the sense of `main.tex` line 174 with `p = dim Y` and
  `q = codim U`: the paper's `W ⊆ (K^m)^∨` of codimension `p` with `W(A(U)) = 0` corresponds to
  `Y = W^⊥` of dimension `p`.
* `ncrk L` is *defined* as the minimal size `dim Y + codim U` of a compression of `L`. This is the
  quantity `main.tex` (line 174) calls `ncrk`; that it equals the non-commutative rank is
  Fortin–Reutenauer [FR04, Theorem 1], which is not formalized here.
* `popc r = s₂(r)` (binary digit sum) and `fpc r = r + fpc ⌊r/2⌋ = 2r - s₂(r)` (`main.tex` line 476).
-/

open scoped BigOperators Matrix
open Module

namespace TensorRanksII

section Ncrk

variable {K : Type*} [Field K] {m n : Type*} [Fintype n]

/-- The commutative rank `crk L = max_{A ∈ L} rank A`. -/
noncomputable def crk (L : Submodule K (Matrix m n K)) : ℕ :=
  sSup ((fun A : Matrix m n K => A.rank) '' (L : Set (Matrix m n K)))

/-- `U ≤ K^n`, `Y ≤ K^m` form a compression of `L`: `A(U) ⊆ Y` for every `A ∈ L` (a `(dim Y, codim U)`-
compression in the sense of `main.tex` line 174). -/
def IsCompression (L : Submodule K (Matrix m n K)) (U : Submodule K (n → K))
    (Y : Submodule K (m → K)) : Prop :=
  ∀ A ∈ L, ∀ u ∈ U, A *ᵥ u ∈ Y

/-- `ncrk L` is *defined* as the minimal size `dim Y + codim U` of a compression of `L` (the quantity
`main.tex` line 174 calls `ncrk`; its identification with the non-commutative rank is [FR04, Theorem 1],
not formalized). The definition is meant for finite row types `m`; every result about it assumes
`[Fintype m]`. -/
noncomputable def ncrk (L : Submodule K (Matrix m n K)) : ℕ :=
  sInf {k | ∃ U Y, IsCompression L U Y ∧ finrank K Y + (Fintype.card n - finrank K U) = k}

lemma crk_bddAbove (L : Submodule K (Matrix m n K)) :
    BddAbove ((fun A : Matrix m n K => A.rank) '' (L : Set (Matrix m n K))) :=
  ⟨Fintype.card n, by rintro _ ⟨A, -, rfl⟩; exact A.rank_le_card_width⟩

lemma rank_le_crk {L : Submodule K (Matrix m n K)} {A : Matrix m n K} (hA : A ∈ L) :
    A.rank ≤ crk L :=
  le_csSup (crk_bddAbove L) ⟨A, hA, rfl⟩

lemma exists_rank_eq_crk (L : Submodule K (Matrix m n K)) : ∃ A ∈ L, A.rank = crk L := by
  have h := Nat.sSup_mem (s := (fun A : Matrix m n K => A.rank) '' (L : Set (Matrix m n K)))
    ⟨0, 0, L.zero_mem, Matrix.rank_zero⟩ (crk_bddAbove L)
  obtain ⟨A, hA, hAr⟩ := h
  exact ⟨A, hA, hAr⟩

lemma ncrk_le_of_compression {L : Submodule K (Matrix m n K)} {U : Submodule K (n → K)}
    {Y : Submodule K (m → K)} (h : IsCompression L U Y) :
    ncrk L ≤ finrank K Y + (Fintype.card n - finrank K U) :=
  Nat.sInf_le ⟨U, Y, h, rfl⟩

lemma isCompression_bot_bot (L : Submodule K (Matrix m n K)) : IsCompression L ⊥ ⊥ := by
  intro A _ u hu
  rw [Submodule.mem_bot] at hu ⊢
  rw [hu, Matrix.mulVec_zero]

lemma exists_compression_eq_ncrk (L : Submodule K (Matrix m n K)) :
    ∃ U Y, IsCompression L U Y ∧ finrank K Y + (Fintype.card n - finrank K U) = ncrk L := by
  have hne : ({k | ∃ U Y, IsCompression L U Y ∧
      finrank K Y + (Fintype.card n - finrank K U) = k} : Set ℕ).Nonempty :=
    ⟨_, ⊥, ⊥, isCompression_bot_bot L, rfl⟩
  exact Nat.sInf_mem hne

lemma ncrk_le_card_width (L : Submodule K (Matrix m n K)) : ncrk L ≤ Fintype.card n := by
  have h := ncrk_le_of_compression (isCompression_bot_bot L)
  simpa using h

lemma eq_zero_of_rank_eq_zero {A : Matrix m n K} (h : A.rank = 0) : A = 0 := by
  classical
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext i j
  have h1 := congrArg (fun f : (n → K) →ₗ[K] (m → K) => f (Pi.single j 1) i) h
  simpa [Matrix.mulVec_single_one] using h1

lemma eq_zero_of_crk_eq_zero {L : Submodule K (Matrix m n K)} (hL : crk L = 0)
    {A : Matrix m n K} (hA : A ∈ L) : A = 0 :=
  eq_zero_of_rank_eq_zero (Nat.le_zero.mp (hL ▸ rank_le_crk hA))

lemma ncrk_eq_zero_of_crk_eq_zero {L : Submodule K (Matrix m n K)} (hL : crk L = 0) :
    ncrk L = 0 := by
  have hc : IsCompression L ⊤ ⊥ := by
    intro A hA u _
    rw [eq_zero_of_crk_eq_zero hL hA, Matrix.zero_mulVec]
    exact Submodule.zero_mem _
  have h := ncrk_le_of_compression hc
  rw [finrank_bot, finrank_top, Module.finrank_fintype_fun_eq_card, Nat.sub_self] at h
  omega

end Ncrk

section Popcount

/-- The binary digit sum `s₂(r)`. -/
def popc (r : ℕ) : ℕ := (Nat.digits 2 r).sum

/-- `f(0) = 0`, `f(r) = r + f(⌊r/2⌋)` (`main.tex` line 476). -/
def fpc : ℕ → ℕ
  | 0 => 0
  | (r + 1) => (r + 1) + fpc ((r + 1) / 2)
decreasing_by omega

lemma fpc_zero : fpc 0 = 0 := by rw [fpc]

lemma fpc_of_pos {r : ℕ} (hr : 0 < r) : fpc r = r + fpc (r / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [fpc]

lemma popc_zero : popc 0 = 0 := by simp [popc]

lemma popc_of_pos {r : ℕ} (hr : 0 < r) : popc r = r % 2 + popc (r / 2) := by
  rw [popc, Nat.digits_def' (by norm_num) hr, List.sum_cons, popc]

lemma popc_le (r : ℕ) : popc r ≤ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; rw [popc_zero]
    · rw [popc_of_pos h]
      have := ih (r / 2) (by omega)
      omega

lemma popc_succ_le (r : ℕ) : popc (r + 1) ≤ popc r + 1 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; rw [popc_zero, popc_of_pos (by norm_num)]; norm_num [popc_zero]
    · rw [popc_of_pos (by omega : 0 < r + 1), popc_of_pos h]
      rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h1 : (r + 1) / 2 = r / 2 := by omega
        rw [h1]; omega
      · have h1 : (r + 1) / 2 = r / 2 + 1 := by omega
        have h2 := ih (r / 2) (by omega)
        rw [h1]; omega

/-- `f(r) = 2r - s₂(r)` (`main.tex` line 476). -/
lemma fpc_eq (r : ℕ) : fpc r = 2 * r - popc r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; rw [fpc_zero, popc_zero]
    · rw [fpc_of_pos h, popc_of_pos h, ih (r / 2) (by omega)]
      have := popc_le (r / 2)
      omega

/-- `f` is monotone (`main.tex` lines 476–479). -/
lemma fpc_mono : Monotone fpc := by
  refine monotone_nat_of_le_succ fun r => ?_
  rw [fpc_eq, fpc_eq]
  have h1 := popc_succ_le r
  have h2 := popc_le r
  omega

end Popcount

end TensorRanksII
