/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.NcrkRank2Struct
import TensorRanksII.NcrkG

/-!
# Theorem 1.4(2): `ncrk(L) ≤ g(r)`, in particular `ncrk(L) ≤ 6` for `r = 4`

`main.tex` lines 180–183 and 482–484. The `r = 4` step (`r4_contra`): if `ncrk L = 7`, then
`Q(L)` and `R(L)` both have `crk = 2` and `ncrk = 3`, hence have the three properties of
the primitive `Alt₃` type recorded in `rank2_structure`. The common kernel vector `z ≠ 0` of `R(L) ⊆ Mat_{c' × 4}` lies in
`ker R(B) = im Q(B)` whenever `Q(B), R(B) ≠ 0` (ranks `2`, `R Q = 0`), so the functional
`B ↦ ψ(Q(B))(z)` vanishes off `ker Q ∪ ker R`, hence identically (a space over an infinite field is
not a union of three proper subspaces), forcing `z = 0`. This replaces the paper's Grassmannian
"sweep" argument by the annihilating functional `ψ` of the `Alt₃` type.

Then strong induction on `r` with `g(r) = r + g(⌊r/2⌋)` for `r ∉ {0, 4}` gives `ncrk L ≤ g(crk L)`
(`ncrk_le_gfun`), with the closed form `2r − s₂(r) − 1_{4·2^t ≤ r < 5·2^t}` (`ncrk_le_gfun_closed`).
As for Part (1), `ncrk_scalarExt_algClosure_le_gfun` is the statement for an arbitrary field
(`crk`, compressions over `F̄`), and the infinite-field statements are `K`-rational variants.
-/

open scoped BigOperators Matrix
open Module

namespace TensorRanksII

section R4

variable {K : Type*} [Field K]

/-- **The `r = 4` contradiction** (`main.tex` line 482): in a normalised space with `crk L ≤ 4`, it is
impossible that `Q(L)` and `R(L)` both have `crk ≤ 2 < ncrk`. -/
theorem r4_contra [Infinite K] {r : ℕ} (hr4 : r = 4) {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq m'] [DecidableEq n'] {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)}
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hr : crk L ≤ r)
    (hQc : crk (L.map blkQ) ≤ 2) (hRc : crk (L.map blkR) ≤ 2)
    (hQn : ¬ ncrk (L.map blkQ) ≤ 2) (hRn : ¬ ncrk (L.map blkR) ≤ 2) : False := by
  classical
  subst hr4
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => (block_core hA hr hB).2
  obtain ⟨hQ2, -, ψ, hψ1, hψ2⟩ := rank2_structure (L.map blkQ) hQc hQn
  obtain ⟨hR2, hz, -⟩ := rank2_structure (L.map blkR) hRc hRn
  obtain ⟨z, hz0, hRz⟩ := hz (by simp)
  have hQ0 : ∃ B ∈ L, blkQ B ≠ 0 := by
    by_contra h
    push Not at h
    exact hQn (by rw [ncrk_eq_zero_of_crk_eq_zero (crk_map_eq_zero_of_forall blkQ h)]; omega)
  have hR0 : ∃ B ∈ L, blkR B ≠ 0 := by
    by_contra h
    push Not at h
    exact hRn (by rw [ncrk_eq_zero_of_crk_eq_zero (crk_map_eq_zero_of_forall blkR h)]; omega)
  -- `z ∈ ker R(B) = im Q(B)` when `Q(B), R(B) ≠ 0`
  have hkey : ∀ B ∈ L, blkQ B ≠ 0 → blkR B ≠ 0 → z ∈ LinearMap.range (blkQ B).mulVecLin := by
    intro B hB hQB hRB
    have hQBm : blkQ B ∈ L.map blkQ := Submodule.mem_map_of_mem hB
    have hRBm : blkR B ∈ L.map blkR := Submodule.mem_map_of_mem hB
    have rQ : (blkQ B).rank = 2 := le_antisymm ((rank_le_crk hQBm).trans hQc) (hQ2 _ hQBm hQB)
    have rR : (blkR B).rank = 2 := le_antisymm ((rank_le_crk hRBm).trans hRc) (hR2 _ hRBm hRB)
    have hle : LinearMap.range (blkQ B).mulVecLin ≤ LinearMap.ker (blkR B).mulVecLin := by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        blkR_apply, blkQ_apply, hRQ B hB, Matrix.zero_mulVec]
    have hker := LinearMap.finrank_range_add_finrank_ker (blkR B).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hker
    have hrR : finrank K (LinearMap.range (blkR B).mulVecLin) = 2 := rR
    have hrQ : finrank K (LinearMap.range (blkQ B).mulVecLin) = 2 := rQ
    have heq : LinearMap.range (blkQ B).mulVecLin = LinearMap.ker (blkR B).mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    rw [heq, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hRz _ hRBm
  -- `B ↦ ψ(Q(B))(z)` vanishes on `L`
  have hφ0 : ∀ B ∈ L, (ψ.flip z ∘ₗ blkQ) B = 0 := by
    by_contra h
    push Not at h
    obtain ⟨B, hB, h1, h2, h3⟩ := exists_ne_zero_three L blkQ blkR (ψ.flip z ∘ₗ blkQ) hQ0 hR0 h
    obtain ⟨y, hy⟩ := hkey B hB h1 h2
    apply h3
    change ψ (blkQ B) z = 0
    rw [← hy, Matrix.mulVecLin_apply]
    exact hψ1 _ (Submodule.mem_map_of_mem hB) y
  obtain ⟨B₀, hB₀, h1, h2⟩ := exists_ne_zero_two L blkQ blkR hQ0 hR0
  obtain ⟨y, hy⟩ := hkey B₀ hB₀ h1 h2
  apply hz0
  refine hψ2 z ⟨blkQ B₀, Submodule.mem_map_of_mem hB₀, y, hy⟩ fun X hX => ?_
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hX
  exact hφ0 B hB

/-- The induction for `g`, over index types in `Type`. -/
theorem ncrk_le_gfun_aux [Infinite K] : ∀ (k : ℕ) (m n : Type) [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)), crk L = k → ncrk L ≤ gfun k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m n _ _ L hk
  classical
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    rw [ncrk_eq_zero_of_crk_eq_zero hk, gfun_zero]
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
  have hQb := ncrk_le_add_ncrk_blkQ hS
  have hRb := ncrk_le_add_ncrk_blkR hS
  rw [← hncrk]
  by_cases h4 : k = 4
  · -- `r = 4`: `ncrk L ≤ 6` (`main.tex` line 482)
    subst h4
    rw [gfun_four]
    by_cases hQ1 : crk ((transport P Q L).map blkQ) ≤ 1
    · have := ncrk_le_one_of_crk_le_one _ hQ1
      omega
    by_cases hR1 : crk ((transport P Q L).map blkR) ≤ 1
    · have := ncrk_le_one_of_crk_le_one _ hR1
      omega
    by_cases hQn : ncrk ((transport P Q L).map blkQ) ≤ 2
    · omega
    by_cases hRn : ncrk ((transport P Q L).map blkR) ≤ 2
    · omega
    exact (r4_contra hrk hA0 hcrk (by omega) (by omega) hQn hRn).elim
  · rw [gfun_of_ne (by omega) h4]
    rcases le_total (crk ((transport P Q L).map blkQ)) (crk ((transport P Q L).map blkR))
      with hle | hle
    · have h1 := ih _ (by omega) _ _ ((transport P Q L).map blkQ) rfl
      have h3 : gfun (crk ((transport P Q L).map blkQ)) ≤ gfun (k / 2) := gfun_mono (by omega)
      omega
    · have h1 := ih _ (by omega) _ _ ((transport P Q L).map blkR) rfl
      have h3 : gfun (crk ((transport P Q L).map blkR)) ≤ gfun (k / 2) := gfun_mono (by omega)
      omega

/-- **`K`-rational variant of Theorem 1.4(2)** (`main.tex` lines 180–183): for an infinite field `K`,
with `crk` and compressions over `K` itself, `ncrk L ≤ g(crk L)`. For algebraically closed `K` this is
Theorem 1.4(2) verbatim; for general infinite `K` it implies Theorem 1.4(2) for `L ⊆ Mat(K)` via
`crk_K = crk_{K̄}`, `ncrk_{K̄} ≤ ncrk_K` (not formalized). The paper-faithful statement is
`ncrk_scalarExt_algClosure_le_gfun`. -/
theorem ncrk_le_gfun [Infinite K] {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) : ncrk L ≤ gfun (crk L) := by
  classical
  obtain ⟨A, -, hAr⟩ := exists_rank_eq_crk L
  obtain ⟨P, P', Q, Q', hP, hP2, hQ, hQ2, -⟩ := exists_normal_form A
  have hcardn : Fintype.card (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) = Fintype.card n := by
    have := A.rank_le_card_width
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  rw [← ncrk_transport hP hP2 hQ hQ2 hcardn L, ← crk_transport hP hQ L]
  exact ncrk_le_gfun_aux _ _ _ _ rfl

open Classical in
/-- `K`-rational variant of Theorem 1.4(2) in closed form (`main.tex` line 182):
`ncrk L ≤ 2r − s₂(r) − 1_{∃ t ≥ 0, 4·2^t ≤ r < 5·2^t}`, `r = crk L`. -/
theorem ncrk_le_gfun_closed [Infinite K] {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) :
    ncrk L ≤ 2 * crk L - (Nat.digits 2 (crk L)).sum - (if InFourFive (crk L) then 1 else 0) := by
  rw [← gfun_eq]
  exact ncrk_le_gfun L

/-- `K`-rational variant of Theorem 1.4(2) for `r = 4` (`main.tex` line 180): `ncrk L ≤ 6`. -/
theorem ncrk_le_six_of_crk_eq_four [Infinite K] {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) (h : crk L = 4) : ncrk L ≤ 6 := by
  have := ncrk_le_gfun L
  rwa [h, gfun_four] at this

end R4

section ScalarExtG

variable {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]

/-- **Theorem 1.4(2)** (`main.tex` lines 180–183), for an arbitrary field `F`: with
`L_{F̄} = L ⊗_F F̄` and `r = crk(L_{F̄})`, `ncrk(L_{F̄}) ≤ g(r)`. -/
theorem ncrk_scalarExt_algClosure_le_gfun (L : Submodule F (Matrix m n F)) :
    ncrk (scalarExt (AlgebraicClosure F) L) ≤ gfun (crk (scalarExt (AlgebraicClosure F) L)) :=
  ncrk_le_gfun _

open Classical in
/-- **Theorem 1.4(2)** in closed form, for an arbitrary field `F` (`main.tex` line 182):
`ncrk(L_{F̄}) ≤ 2r − s₂(r) − 1_{∃ t ≥ 0, 4·2^t ≤ r < 5·2^t}`. -/
theorem ncrk_scalarExt_algClosure_le_gfun_closed (L : Submodule F (Matrix m n F)) :
    ncrk (scalarExt (AlgebraicClosure F) L) ≤
      2 * crk (scalarExt (AlgebraicClosure F) L) -
        (Nat.digits 2 (crk (scalarExt (AlgebraicClosure F) L))).sum -
          (if InFourFive (crk (scalarExt (AlgebraicClosure F) L)) then 1 else 0) :=
  ncrk_le_gfun_closed _

/-- **Theorem 1.4(2), `r = 4`** (`main.tex` line 180), for an arbitrary field `F`:
if `crk(L_{F̄}) = 4` then `ncrk(L_{F̄}) ≤ 6`. -/
theorem ncrk_scalarExt_algClosure_le_six (L : Submodule F (Matrix m n F))
    (h : crk (scalarExt (AlgebraicClosure F) L) = 4) :
    ncrk (scalarExt (AlgebraicClosure F) L) ≤ 6 :=
  ncrk_le_six_of_crk_eq_four _ h

/-- Theorem 1.4(2) for `L ⊗_F E` with an infinite extension field `E`: for algebraically closed
`E ⊇ F` this is Theorem 1.4(2) (independence of the choice of `F̄`); for general infinite `E` it is the
`E`-rational variant. -/
theorem ncrk_scalarExt_le_gfun (E : Type*) [Field E] [Algebra F E] [Infinite E]
    (L : Submodule F (Matrix m n F)) : ncrk (scalarExt E L) ≤ gfun (crk (scalarExt E L)) :=
  ncrk_le_gfun _

end ScalarExtG

end TensorRanksII
