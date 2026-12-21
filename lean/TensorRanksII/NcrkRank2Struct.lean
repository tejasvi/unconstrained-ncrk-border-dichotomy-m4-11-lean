/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.NcrkRank2Prim

/-!
# Structure of matrix spaces with `crk ≤ 2` and `ncrk ≥ 3`

`rank2_structure`: over an infinite field `K`, for a matrix space `M` with `crk M ≤ 2 < ncrk M` (both
`K`-rational), three consequences of case (4) (primitive `Alt₃`) of `main.tex` Lemma `lem:rank2-class`
(lines 409–448), namely exactly the properties used in the proof of Theorem 1.4(2) (`main.tex` line 482).
This is not the classification itself: the normal form `P M Q ⊆ Alt₃`, `dim M = 3`, and Types `(2, 0)`,
`(0, 2)`, `(1, 1)` are not formalized as such (the latter enter only through `ncrk ≤ 2`). For
non-algebraically-closed `K` (with `K`-rational `crk`, `ncrk`) the statement goes beyond the paper's lemma
over `k̄`. The three properties:

1. every nonzero element of `M` has rank `2`;
2. if `M` has at least `4` columns, all elements of `M` share a nonzero kernel vector;
3. there is a functional `ψ(X)` on the column space, linear in `X`, killing `im X`, such that every
   vector lying in `im X₀` for some `X₀ ∈ M` and killed by all `ψ(X)`, `X ∈ M`, is `0`.
-/

open scoped BigOperators Matrix
open Module

namespace TensorRanksII

section Struct

variable {K : Type*} [Field K]

lemma fpc_one : fpc 1 = 1 := by
  rw [fpc_of_pos (by norm_num), show (1 : ℕ) / 2 = 0 from rfl, fpc_zero]

lemma ncrk_le_one_of_crk_le_one [Infinite K] {p q : Type*} [Fintype p] [Fintype q]
    (M : Submodule K (Matrix p q K)) (h : crk M ≤ 1) : ncrk M ≤ 1 :=
  (ncrk_le_fpc M).trans ((fpc_mono h).trans fpc_one.le)

lemma one_le_crk_of_ne_zero {p q : Type*} [Fintype q] {M : Submodule K (Matrix p q K)}
    {X : Matrix p q K} (hX : X ∈ M) (h : X ≠ 0) : 1 ≤ crk M := by
  have h1 : X.rank ≠ 0 := fun h0 => h (eq_zero_of_rank_eq_zero h0)
  exact (Nat.one_le_iff_ne_zero.mpr h1).trans (rank_le_crk hX)

variable {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']

/-- Assembling `PrimFacts` from the primitive-case hypotheses (`main.tex` lines 435–447). -/
theorem primFacts_nonempty [Infinite K] {L : Submodule K (Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K)}
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hr : crk L ≤ 2)
    (U : Submodule K (n' → K)) (hUdim : Fintype.card n' ≤ finrank K U + 1)
    (hQU : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u = 0) (hQ0 : ∃ B ∈ L, B.toBlocks₁₂ ≠ 0)
    (hnot : ∀ x : Fin 2 → K, x ≠ 0 → ¬ ∀ B ∈ L, ∀ y, B.toBlocks₁₂ *ᵥ y ∈ K ∙ x)
    {v : m' → K} (hv : v ≠ 0) (hRv : ∀ B ∈ L, ∀ y, B.toBlocks₂₁ *ᵥ y ∈ K ∙ v)
    (hR0 : ∃ B ∈ L, B.toBlocks₂₁ ≠ 0) : Nonempty (PrimFacts L v) := by
  classical
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA hr hB).1
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => (block_core hA hr hB).2
  have hUtop : U ≠ ⊤ := by
    intro hU
    obtain ⟨B, hB, hQB⟩ := hQ0
    exact hQB (eq_zero_of_mulVec_eq_zero fun y => hQU B hB y (hU ▸ Submodule.mem_top))
  obtain ⟨w, e, hwe, hwU⟩ := exists_functional_of_hyperplane U hUdim hUtop
  have hQrep : ∀ B ∈ L, ∀ y, B.toBlocks₁₂ *ᵥ y = w y • (B.toBlocks₁₂ *ᵥ e) := by
    intro B hB y
    have := hQU B hB _ (hwU y)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at this
    exact this
  obtain ⟨c, hcv, hc⟩ := exists_coord hv
  have hRrep : ∀ B ∈ L, ∀ y, B.toBlocks₂₁ *ᵥ y = ((c ᵥ* B.toBlocks₂₁) ⬝ᵥ y) • v := by
    intro B hB y
    rw [← Matrix.dotProduct_mulVec]
    exact hc _ (hRv B hB y)
  set qL : Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K →ₗ[K] (Fin 2 → K) := mulVecRight e ∘ₗ blkQ with hqL
  set rL : Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K →ₗ[K] (Fin 2 → K) := vecMulLeft c ∘ₗ blkR with hrL
  have hrq : ∀ B ∈ L, rL B ⬝ᵥ qL B = 0 := by
    intro B hB
    have h1 : B.toBlocks₂₁ *ᵥ (B.toBlocks₁₂ *ᵥ e) = 0 := by
      rw [Matrix.mulVec_mulVec, hRQ B hB, Matrix.zero_mulVec]
    rw [hRrep B hB] at h1
    exact (smul_eq_zero.mp h1).resolve_right hv
  -- `q(L) = K²`
  have hW : L.map qL = ⊤ := by
    by_contra hW
    obtain ⟨x, hx, hWx⟩ := exists_line_of_ne_top hW
    refine hnot x hx fun B hB y => ?_
    rw [hQrep B hB y]
    exact Submodule.smul_mem _ _ (hWx (Submodule.mem_map_of_mem hB))
  obtain ⟨B₁, hB₁, hq₁⟩ := Submodule.mem_map.mp (hW ▸ Submodule.mem_top : ![(1 : K), 0] ∈ L.map qL)
  obtain ⟨B₂, hB₂, hq₂⟩ := Submodule.mem_map.mp (hW ▸ Submodule.mem_top : ![(0 : K), 1] ∈ L.map qL)
  have hrvf := rv_formula L qL rL hrq hB₁ hB₂ hq₁ hq₂
  set lam := rL B₁ 1 with hlamdef
  have hlam : lam ≠ 0 := by
    intro h0
    obtain ⟨B, hB, hRB⟩ := hR0
    apply hRB
    refine eq_zero_of_mulVec_eq_zero fun y => ?_
    have hr0 : c ᵥ* B.toBlocks₂₁ = 0 := by
      have := hrvf B hB
      rw [h0] at this
      change c ᵥ* B.toBlocks₂₁ = _ at this
      rw [this]
      funext i; fin_cases i <;> simp
    rw [hRrep B hB, hr0, zero_dotProduct, zero_smul]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hwj : ∃ j, w (Pi.single j 1) ≠ 0 := by
    by_contra h
    push Not at h
    have hw0 : w = 0 := (Pi.basisFun K n').ext fun j => by
      rw [Pi.basisFun_apply, h j, LinearMap.zero_apply]
    rw [hw0, LinearMap.zero_apply] at hwe
    exact zero_ne_one hwe
  obtain ⟨j₀, hj₀⟩ := hwj
  have hI := identity_I hr w e c lam i₀ j₀ hQrep hRrep hS (fun B hB => hrvf B hB) hlam hi₀ hj₀
  obtain ⟨μ, hμ⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have hμ0 : μ ≠ 0 := fun h => hμ (by simp [h])
  have hμ1 : μ ≠ 1 := fun h => hμ (by simp [h])
  have hF := P_structure L qL (entryL (Sum.inl 0) (Sum.inl 0)) (entryL (Sum.inl 0) (Sum.inl 1))
    (entryL (Sum.inl 1) (Sum.inl 0)) (entryL (Sum.inl 1) (Sum.inl 1)) hI hB₁ hB₂ hq₁ hq₂ hμ0 hμ1
  exact ⟨{
    w := w
    e := e
    c := c
    lam := lam
    al := B₁ (Sum.inl 0) (Sum.inl 0) - B₁ (Sum.inl 1) (Sum.inl 1)
    be := B₂ (Sum.inl 1) (Sum.inl 1) - B₂ (Sum.inl 0) (Sum.inl 0)
    B₁ := B₁
    B₂ := B₂
    i₀ := i₀
    j₀ := j₀
    hB₁ := hB₁
    hB₂ := hB₂
    hq₁ := hq₁
    hq₂ := hq₂
    hQrep := hQrep
    hRrep := hRrep
    hcv := hcv
    hS := hS
    hrv := fun B hB => hrvf B hB
    hlam := hlam
    hF := hF
    hvi := hi₀
    hwj := hj₀ }⟩

/-- **Structure of a normalised space with `crk ≤ 2 < ncrk`** (`main.tex` Lemma `lem:rank2-class`). -/
theorem rank2_structure_norm [Infinite K] {L : Submodule K (Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K)}
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hr : crk L ≤ 2) (hn : ¬ ncrk L ≤ 2) :
    (∀ X ∈ L, X ≠ 0 → 2 ≤ X.rank) ∧
    (2 ≤ Fintype.card n' → ∃ z : Fin 2 ⊕ n' → K, z ≠ 0 ∧ ∀ X ∈ L, X *ᵥ z = 0) ∧
    ∃ ψ : Matrix (Fin 2 ⊕ m') (Fin 2 ⊕ n') K →ₗ[K] (Fin 2 ⊕ m' → K) →ₗ[K] K,
      (∀ X ∈ L, ∀ x, ψ X (X *ᵥ x) = 0) ∧
      (∀ z, (∃ X₀ ∈ L, ∃ x, X₀ *ᵥ x = z) → (∀ X ∈ L, ψ X z = 0) → z = 0) := by
  classical
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA hr hB).1
  have hQ0 : ∃ B ∈ L, B.toBlocks₁₂ ≠ 0 := by
    by_contra h; push Not at h; exact hn (ncrk_le_of_blkQ_zero hS h)
  have hR0 : ∃ B ∈ L, B.toBlocks₂₁ ≠ 0 := by
    by_contra h; push Not at h; exact hn (ncrk_le_of_blkR_zero hS h)
  have hnot : ∀ x : Fin 2 → K, x ≠ 0 → ¬ ∀ B ∈ L, ∀ y, B.toBlocks₁₂ *ᵥ y ∈ K ∙ x :=
    fun x hx h => hn (ncrk_le_two_of_colLine hA hr hx h)
  have hsum := crk_blkQ_add_crk_blkR hA hr
  have hQ1 : 1 ≤ crk (L.map blkQ) := by
    obtain ⟨B, hB, hQB⟩ := hQ0
    exact one_le_crk_of_ne_zero (Submodule.mem_map_of_mem hB) hQB
  have hR1 : 1 ≤ crk (L.map blkR) := by
    obtain ⟨B, hB, hRB⟩ := hR0
    exact one_le_crk_of_ne_zero (Submodule.mem_map_of_mem hB) hRB
  have hQn := ncrk_le_one_of_crk_le_one (L.map blkQ) (by omega)
  have hRn := ncrk_le_one_of_crk_le_one (L.map blkR) (by omega)
  -- `Q(L)` kills a hyperplane
  obtain ⟨U, hUdim, hQU⟩ : ∃ U : Submodule K (n' → K), Fintype.card n' ≤ finrank K U + 1 ∧
      ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u = 0 := by
    obtain ⟨UQ, YQ, hcQ, hsQ⟩ := exists_compression_eq_ncrk (L.map blkQ)
    by_cases hY : finrank K YQ = 0
    · rw [Submodule.finrank_eq_zero] at hY
      refine ⟨UQ, by omega, fun B hB u hu => ?_⟩
      have := hcQ _ (Submodule.mem_map_of_mem hB) u hu
      rw [hY, Submodule.mem_bot] at this
      exact this
    · exfalso
      have hUQ : UQ = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have := Submodule.finrank_le UQ
        rw [Module.finrank_fintype_fun_eq_card] at this ⊢
        omega
      obtain ⟨x, hx, hYx⟩ := exists_eq_span_of_finrank_eq_one (Y := YQ) (by omega)
      refine hnot x hx fun B hB y => ?_
      rw [← hYx]
      exact hcQ _ (Submodule.mem_map_of_mem hB) y (hUQ ▸ Submodule.mem_top)
  -- the columns of `R(L)` lie on a line
  obtain ⟨v, hv, hRv⟩ : ∃ v : m' → K, v ≠ 0 ∧ ∀ B ∈ L, ∀ y, B.toBlocks₂₁ *ᵥ y ∈ K ∙ v := by
    obtain ⟨UR, YR, hcR, hsR⟩ := exists_compression_eq_ncrk (L.map blkR)
    rw [Fintype.card_fin] at hsR
    by_cases hY : finrank K YR = 0
    · exfalso
      rw [Submodule.finrank_eq_zero] at hY
      have hUR0 : UR ≠ ⊥ := by
        intro h; rw [h, finrank_bot] at hsR; omega
      obtain ⟨x, hxU, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUR0
      have hker : ∀ B ∈ L, B.toBlocks₂₁ *ᵥ x = 0 := by
        intro B hB
        have := hcR _ (Submodule.mem_map_of_mem hB) x hxU
        rw [hY, Submodule.mem_bot] at this
        exact this
      exact hnot x hx (colLine_of_kerLine hA hr hR0 hx hker)
    · have hUR : UR = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have := Submodule.finrank_le UR
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this ⊢
        omega
      obtain ⟨v, hv, hYv⟩ := exists_eq_span_of_finrank_eq_one (Y := YR) (by omega)
      refine ⟨v, hv, fun B hB y => ?_⟩
      rw [← hYv]
      exact hcR _ (Submodule.mem_map_of_mem hB) y (hUR ▸ Submodule.mem_top)
  obtain ⟨F⟩ := primFacts_nonempty hA hr U hUdim hQU hQ0 hnot hv hRv hR0
  exact ⟨F.two_le_rank, fun hn' => kernel_vector_of_hyperplane hS U hUdim hQU hn', F.exists_psi hA⟩

omit [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n'] in
/-- `rank2_structure_norm` with `Fin r`, `r = 2`. -/
theorem rank2_structure_norm' [Infinite K] {r : ℕ} (hr2 : r = 2) {m' n' : Type*} [Fintype m']
    [Fintype n'] [DecidableEq m'] [DecidableEq n']
    {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)}
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hr : crk L ≤ 2) (hn : ¬ ncrk L ≤ 2) :
    (∀ X ∈ L, X ≠ 0 → 2 ≤ X.rank) ∧
    (2 ≤ Fintype.card n' → ∃ z : Fin r ⊕ n' → K, z ≠ 0 ∧ ∀ X ∈ L, X *ᵥ z = 0) ∧
    ∃ ψ : Matrix (Fin r ⊕ m') (Fin r ⊕ n') K →ₗ[K] (Fin r ⊕ m' → K) →ₗ[K] K,
      (∀ X ∈ L, ∀ x, ψ X (X *ᵥ x) = 0) ∧
      (∀ z, (∃ X₀ ∈ L, ∃ x, X₀ *ᵥ x = z) → (∀ X ∈ L, ψ X z = 0) → z = 0) := by
  subst hr2
  exact rank2_structure_norm hA hr hn

end Struct

section General

variable {K : Type*} [Field K]

/-- **Structure of a matrix space with `crk ≤ 2 < ncrk`** (three consequences of case (4) of `main.tex`
Lemma `lem:rank2-class`, as used at line 482; not the classification itself): (1) nonzero elements have rank `≥ 2`; (2) with `≥ 4` columns there
is a common nonzero kernel vector; (3) the annihilating functional `ψ`. -/
theorem rank2_structure [Infinite K] {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (M : Submodule K (Matrix p q K)) (hcrk : crk M ≤ 2) (hn : ¬ ncrk M ≤ 2) :
    (∀ X ∈ M, X ≠ 0 → 2 ≤ X.rank) ∧
    (4 ≤ Fintype.card q → ∃ z : q → K, z ≠ 0 ∧ ∀ X ∈ M, X *ᵥ z = 0) ∧
    ∃ ψ : Matrix p q K →ₗ[K] (p → K) →ₗ[K] K,
      (∀ X ∈ M, ∀ x, ψ X (X *ᵥ x) = 0) ∧
      (∀ z, (∃ X₀ ∈ M, ∃ x, X₀ *ᵥ x = z) → (∀ X ∈ M, ψ X z = 0) → z = 0) := by
  have hc2 : crk M = 2 := by
    by_contra h
    exact hn ((ncrk_le_one_of_crk_le_one M (by omega)).trans (by norm_num))
  obtain ⟨A, hAM, hAr⟩ := exists_rank_eq_crk M
  obtain ⟨P, P', Q, Q', hP, hP2, hQ, hQ2, hPAQ⟩ := exists_normal_form A
  have hcardq : Fintype.card (Fin A.rank ⊕ Fin (Fintype.card q - A.rank)) = Fintype.card q := by
    have := A.rank_le_card_width
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hA0 : Matrix.fromBlocks 1 0 0 0 ∈ transport P Q M := mem_transport.mpr ⟨A, hAM, hPAQ⟩
  have hcrk' : crk (transport P Q M) ≤ 2 := (crk_transport hP hQ M).trans_le hcrk
  have hn' : ¬ ncrk (transport P Q M) ≤ 2 := by rwa [ncrk_transport hP hP2 hQ hQ2 hcardq]
  obtain ⟨h1, h2, ψ', hψ1, hψ2⟩ := rank2_structure_norm' (hAr.trans hc2) hA0 hcrk' hn'
  have hback : ∀ X : Matrix p q K, P' * (P * X * Q) * Q' = X := fun X => by
    rw [show P' * (P * X * Q) * Q' = (P' * P) * X * (Q * Q') by simp only [Matrix.mul_assoc],
      hP, hQ, Matrix.one_mul, Matrix.mul_one]
  refine ⟨fun X hX hX0 => ?_, fun hq4 => ?_, ?_⟩
  · have hmem : P * X * Q ∈ transport P Q M := mem_transport.mpr ⟨X, hX, rfl⟩
    have hne : P * X * Q ≠ 0 := by
      intro h; apply hX0; rw [← hback X, h, Matrix.mul_zero, Matrix.zero_mul]
    rw [← rank_transMap_eq hP hQ X]
    exact h1 _ hmem hne
  · have hn2 : 2 ≤ Fintype.card (Fin (Fintype.card q - A.rank)) := by
      rw [Fintype.card_fin, hAr, hc2]; omega
    obtain ⟨z', hz', hz'0⟩ := h2 hn2
    refine ⟨Q *ᵥ z', fun h => hz' ?_, fun X hX => ?_⟩
    · rw [← Matrix.one_mulVec z', ← hQ2, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    · have := hz'0 _ (mem_transport.mpr ⟨X, hX, rfl⟩)
      calc X *ᵥ (Q *ᵥ z') = (P' * P) *ᵥ (X *ᵥ (Q *ᵥ z')) := by rw [hP, Matrix.one_mulVec]
        _ = P' *ᵥ ((P * X * Q) *ᵥ z') := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [this, Matrix.mulVec_zero]
  · refine ⟨(ψ'.compl₂ P.mulVecLin) ∘ₗ transMap P Q, fun X hX x => ?_, fun z hz hψz => ?_⟩
    · have hmem : P * X * Q ∈ transport P Q M := mem_transport.mpr ⟨X, hX, rfl⟩
      change ψ' (P * X * Q) (P *ᵥ (X *ᵥ x)) = 0
      have : P *ᵥ (X *ᵥ x) = (P * X * Q) *ᵥ (Q' *ᵥ x) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one]
      rw [this]
      exact hψ1 _ hmem _
    · obtain ⟨X₀, hX₀, x, rfl⟩ := hz
      have hPz : P *ᵥ (X₀ *ᵥ x) = 0 := by
        refine hψ2 _ ⟨P * X₀ * Q, mem_transport.mpr ⟨X₀, hX₀, rfl⟩, Q' *ᵥ x, ?_⟩ fun X' hX' => ?_
        · simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one]
        · obtain ⟨X, hX, rfl⟩ := mem_transport.mp hX'
          exact hψz X hX
      rw [← Matrix.one_mulVec (X₀ *ᵥ x), ← hP, ← Matrix.mulVec_mulVec, hPz, Matrix.mulVec_zero]

end General

end TensorRanksII
