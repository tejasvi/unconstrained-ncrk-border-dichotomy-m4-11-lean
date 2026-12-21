/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.NcrkRec
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Theorem 1.4(1): `ncrk(L) ≤ 2r − s₂(r)` in every characteristic

For a linear space `L` of `m × n` matrices over an infinite field `K` with `r = crk L`
(maximum rank), the minimal compression size satisfies `ncrk L ≤ f(r) = 2r − s₂(r)`, where
`f(0) = 0`, `f(r) = r + f(⌊r/2⌋)` (`ncrk_le_fpc`, `ncrk_le_two_mul_sub_popcount`).

For an arbitrary field `F`, `main.tex` defines `crk` and `ncrk` on `L ⊗_F F̄ ⊆ Mat(F̄)`; we model
`L ⊗_F F̄` as the `F̄`-span `scalarExt E L` of the image of `L` (for any field extension `E/F`), and
since `F̄ = AlgebraicClosure F` is infinite, `ncrk_scalarExt_algClosure_le` is Theorem 1.4(1)
verbatim (`main.tex` lines 174–179).

Proof (`main.tex` lines 460–480): normalise a rank-`r` element to `diag(I_r, 0)` (rank normal
form + transport), then `block_core`, `crk_blkQ_add_crk_blkR` and the two recursion bounds
give `ncrk L ≤ r + ncrk X` for `X ∈ {Q(L), R(L)}` with `crk X ≤ ⌊r/2⌋`; strong induction on `r`.
-/

open scoped BigOperators Matrix
open Module

namespace TensorRanksII

section Main

variable {K : Type*} [Field K]

/-- The induction, over index types in `Type`. -/
theorem ncrk_le_fpc_aux [Infinite K] : ∀ (k : ℕ) (m n : Type) [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)), crk L = k → ncrk L ≤ fpc k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m n _ _ L hk
  classical
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    rw [ncrk_eq_zero_of_crk_eq_zero hk, fpc_zero]
  obtain ⟨A, hAL, hAr⟩ := exists_rank_eq_crk L
  obtain ⟨P, P', Q, Q', hP, hP2, hQ, hQ2, hPAQ⟩ := exists_normal_form A
  have hcardn : Fintype.card (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) = Fintype.card n := by
    have := A.rank_le_card_width
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hncrk : ncrk (transport P Q L) = ncrk L := ncrk_transport hP hP2 hQ hQ2 hcardn L
  have hcrk : crk (transport P Q L) ≤ A.rank := ((crk_transport hP hQ L).trans hAr.symm).le
  have hA0 : Matrix.fromBlocks 1 0 0 0 ∈ transport P Q L := mem_transport.mpr ⟨A, hAL, hPAQ⟩
  have hS : ∀ B ∈ transport P Q L, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA0 hcrk hB).1
  have hsum := crk_blkQ_add_crk_blkR hA0 hcrk
  have hrk : A.rank = k := hAr.trans hk
  rw [← hncrk, fpc_of_pos hpos]
  rcases le_total (crk ((transport P Q L).map blkQ)) (crk ((transport P Q L).map blkR))
    with hle | hle
  · have h1 := ih _ (by omega) _ _ ((transport P Q L).map blkQ) rfl
    have h2 := ncrk_le_add_ncrk_blkQ hS
    have h3 : fpc (crk ((transport P Q L).map blkQ)) ≤ fpc (k / 2) := fpc_mono (by omega)
    omega
  · have h1 := ih _ (by omega) _ _ ((transport P Q L).map blkR) rfl
    have h2 := ncrk_le_add_ncrk_blkR hS
    have h3 : fpc (crk ((transport P Q L).map blkR)) ≤ fpc (k / 2) := fpc_mono (by omega)
    omega

/-- `ncrk L ≤ f(crk L)` with `f(0) = 0`, `f(r) = r + f(⌊r/2⌋)`, over an infinite field. -/
theorem ncrk_le_fpc [Infinite K] {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) : ncrk L ≤ fpc (crk L) := by
  classical
  obtain ⟨A, -, hAr⟩ := exists_rank_eq_crk L
  obtain ⟨P, P', Q, Q', hP, hP2, hQ, hQ2, -⟩ := exists_normal_form A
  have hcardn : Fintype.card (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) = Fintype.card n := by
    have := A.rank_le_card_width
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  rw [← ncrk_transport hP hP2 hQ hQ2 hcardn L, ← crk_transport hP hQ L]
  exact ncrk_le_fpc_aux _ _ _ _ rfl

/-- **`K`-rational variant of Theorem 1.4(1)** (`main.tex` line 179): for an infinite field `K`, with `crk`
and compressions taken over `K` itself, `ncrk(L) ≤ 2r − s₂(r)` with `r = crk L` and `s₂(r)` the binary
digit sum. For algebraically closed `K` this is Theorem 1.4(1) verbatim; for general infinite `K` it
implies Theorem 1.4(1) for `L ⊆ Mat(K)` via `crk_K = crk_{K̄}` and `ncrk_{K̄} ≤ ncrk_K` (not formalized).
The paper-faithful statement for an arbitrary field is `ncrk_scalarExt_algClosure_le`. -/
theorem ncrk_le_two_mul_sub_popcount [Infinite K] {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) :
    ncrk L ≤ 2 * crk L - (Nat.digits 2 (crk L)).sum := by
  have h := ncrk_le_fpc L
  rw [fpc_eq, popc] at h
  exact h

end Main

section ScalarExt

variable {F : Type*} [Field F] {m n : Type*}

/-- The image of `L ⊗_F E` in `Mat_{m × n}(E)`, i.e. the `E`-span of the entrywise image of `L`. -/
noncomputable def scalarExt (E : Type*) [Field E] [Algebra F E] (L : Submodule F (Matrix m n F)) :
    Submodule E (Matrix m n E) :=
  Submodule.span E ((fun A : Matrix m n F => A.map (algebraMap F E)) '' (L : Set (Matrix m n F)))

/-- **Theorem 1.4(1)** (`main.tex` lines 174–179), for an arbitrary field `F`: with
`L_{F̄} = L ⊗_F F̄` and `r = crk(L_{F̄})`, `ncrk(L_{F̄}) ≤ 2r − s₂(r)`. -/
theorem ncrk_scalarExt_algClosure_le [Fintype m] [Fintype n] (L : Submodule F (Matrix m n F)) :
    ncrk (scalarExt (AlgebraicClosure F) L) ≤
      2 * crk (scalarExt (AlgebraicClosure F) L) -
        (Nat.digits 2 (crk (scalarExt (AlgebraicClosure F) L))).sum :=
  ncrk_le_two_mul_sub_popcount _

/-- Theorem 1.4(1) for `L ⊗_F E` with an infinite extension field `E`: for algebraically closed
`E ⊇ F` this is Theorem 1.4(1) (independence of the choice of `F̄`); for general infinite `E` it is the
`E`-rational variant. -/
theorem ncrk_scalarExt_le (E : Type*) [Field E] [Algebra F E] [Infinite E] [Fintype m] [Fintype n]
    (L : Submodule F (Matrix m n F)) :
    ncrk (scalarExt E L) ≤ 2 * crk (scalarExt E L) - (Nat.digits 2 (crk (scalarExt E L))).sum :=
  ncrk_le_two_mul_sub_popcount _

end ScalarExt

end TensorRanksII
