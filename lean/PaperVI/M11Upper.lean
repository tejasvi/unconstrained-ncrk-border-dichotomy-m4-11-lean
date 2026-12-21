/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.M11QFacts

/-!
# Theorem 1.1(2): `M(11) ≤ 17` from `M(5) ≤ 7`, and `M(r) ≤ H*_13(r)`

Paper VI, Theorem 1.1(2) and the bound `H*_13` (the paragraph after Theorem 1.2), over every infinite field `K`:
* `subB` (Subcase B, note line 84): with `r_Q = r_R = 5`, `ncrk Q = ncrk R = 7`, `d_Q = 9`, `d_R ≥ 9` and no
  `(6, 1)` or `(3, 4)`-compression of `Rᵀ`: `R̄ = R|_{V_Q}` has `crk ≤ 4` and `ncrk ∈ {5, 6}`. For `6`, rank-4
  rigidity gives a common kernel `K₃`, and `Q mod K₃` has `crk ≤ 2`, so `ncrk Q ≤ 3 + 3`. For `5`, a minimal
  compression of `R̄` lifts to a size-7 compression of `R` with `q ≥ 2`, excluded by `SpanShapes` for `Rᵀ`.
* `m11_core`, `m11_normal`: the normalised case analysis (note lines 60–84), using `M(5) ≤ 7` (`Base5 K`), the
  facts `m11_qfacts` for `Q` and (by transposition) for `Rᵀ`, and Theorem 1.1(1) (`span_dichotomy`).
* `ncrk_le_17` (**Theorem 1.1(2), upper bound**): `Base5 K ⇒ crk L = 11 ⇒ ncrk L ≤ 17`;
  `ncrkLe17_of_base5 : Base5 K → NcrkLe17 K`; `Mmax_eleven_le` for Paper III's `M(11)`.
* `H13Base'`, `ncrk_le_H13s'` (**the bound `H*_13`**): `M(r) ≤ H*_13(r)` from the base cases `M(5) ≤ 7`,
  `M(8) ≤ 13`, `M(10) ≤ 16`, `M(12) ≤ 21` (`r = 4`, `9`, `11` proved); `Mmax_le_H13s'` for Paper III's
  `M(r)`.

Not formalized: the base cases above, the slice-rank corollary and the transfer to finite fields (see
`PaperVI.Statements`). The lower bound `M(11) ≥ 17` and `M(11) = 17` (given `M(5) ≤ 7`) are in `PaperVI.Lower`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

variable {K : Type*} [Field K]

section Fam

variable [Infinite K] {P : Type*} [AddCommGroup P] [Module K P] {ι m' n' : Type} [Fintype ι]
  [Fintype m'] [Fintype n'] [DecidableEq ι] [DecidableEq m'] [DecidableEq n']

/-- **Subcase B** of the proof of `M(11) ≤ 17` (note line 84), for abstract block families. -/
theorem subB (qf : P →ₗ[K] Matrix ι n' K) (rf : P →ₗ[K] Matrix m' ι K) (hι : Fintype.card ι = 11)
    (hRQ : ∀ X, rf X * qf X = 0) (hQc : crk (LinearMap.range qf) = 5)
    (hRc : crk (LinearMap.range rf) = 5) (hQn : ncrk (LinearMap.range qf) = 7)
    (hRn : ncrk (LinearMap.range rf) = 7) (hdQ : dQ (LinearMap.range qf) = 9)
    (hdR : 9 ≤ dQrow (LinearMap.range rf)) (h61 : ¬ HasComp (trSp (LinearMap.range rf)) 6 1)
    (h34 : ¬ HasComp (trSp (LinearMap.range rf)) 3 4) : False := by
  classical
  set V := imgSpan (LinearMap.range qf) with hV
  have hV9 : finrank K V = 9 := hdQ
  obtain ⟨EV, hEVr, hEVk⟩ := exists_basisMat V
  obtain ⟨LV, hLV⟩ := exists_leftInv_mat hEVk
  have hfac : ∀ X, EV * (LV * qf X) = qf X := by
    intro X
    have hr : LinearMap.range (qf X).mulVecLin ≤ LinearMap.range EV.mulVecLin := by
      rw [hEVr]
      rintro _ ⟨y, rfl⟩
      exact mulVec_mem_imgSpan (L := LinearMap.range qf) (A := qf X) ⟨X, rfl⟩ y
    obtain ⟨M', hM'⟩ := exists_mul_eq_of_range_le hr
    rw [← hM', ← Matrix.mul_assoc LV EV M', hLV, Matrix.one_mul]
  set q' : P →ₗ[K] Matrix (Fin (finrank K V)) n' K := mulLeftLin LV ∘ₗ qf with hq'
  set rbar : P →ₗ[K] Matrix m' (Fin (finrank K V)) K := mulRightLin EV ∘ₗ rf with hrbar
  have hRQ' : ∀ X, rbar X * q' X = 0 := fun X => by
    show rf X * EV * (LV * qf X) = 0
    rw [Matrix.mul_assoc, hfac X, hRQ X]
  obtain ⟨Q0, ⟨X₂, rfl⟩, hX₂⟩ := exists_rank_eq_crk (LinearMap.range qf)
  have hX₂' : 5 ≤ (q' X₂).rank := by
    have h1 : (qf X₂).rank ≤ (q' X₂).rank := by
      rw [← hfac X₂]
      exact Matrix.rank_mul_le_right _ _
    omega
  -- `crk R̄ ≤ 9 − 5`
  have hrc : crk (LinearMap.range rbar) ≤ 4 := by
    have hb : ∀ X, (rbar X).rank ≤ 4 := by
      intro X
      refine rank_le_of_generic rbar q' X₂ hX₂' (fun X hX => ?_) X
      have := rank_add_rank_le_of_mul_eq_zero (hRQ' X)
      rw [Fintype.card_fin] at this
      omega
    exact crk_le_of_forall (by rintro _ ⟨X, rfl⟩; exact hb X)
  have hrn5 : 5 ≤ ncrk (LinearMap.range rbar) := by
    have : ncrk (LinearMap.range rf) ≤ (Fintype.card ι - finrank K V) +
        ncrk (LinearMap.range rbar) := ncrk_le_colRestrict rf EV hEVk
    omega
  have hrn6 : ncrk (LinearMap.range rbar) ≤ 6 := ncrk_le_six_of_crk_le_four _ hrc
  rcases (by omega : ncrk (LinearMap.range rbar) = 6 ∨ ncrk (LinearMap.range rbar) = 5) with h6 | h5
  · -- `ncrk R̄ = 6`: rank-4 rigidity
    have hrc4 : crk (LinearMap.range rbar) = 4 :=
      le_antisymm hrc ((crk_ge_of_ncrk _).2.2.2 (by omega))
    have hdr := (rank4_rigidity (LinearMap.range rbar) hrc4 h6).2
    obtain ⟨K3, hK3, hK3k⟩ := exists_common_kernel rbar
    rw [hdr, Fintype.card_fin] at hK3
    obtain ⟨cK, GK, PmK, hcK, hGKk, -, hGKN, hPmK⟩ := exists_compl_mat (le_top : K3 ≤ ⊤)
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hcK
    have hPmK' : ∀ v, v - GK *ᵥ (PmK *ᵥ v) ∈ K3 := fun v => hPmK v Submodule.mem_top
    have hrfac : ∀ X, rbar X = rbar X * GK * PmK := fun X => eq_mul_mul_of_ker hPmK' (hK3k X)
    set qt : P →ₗ[K] Matrix (Fin cK) n' K := mulLeftLin PmK ∘ₗ q' with hqt
    obtain ⟨R5, ⟨X₅, rfl⟩, hX₅⟩ := exists_rank_eq_crk (LinearMap.range rbar)
    have hqtc : crk (LinearMap.range qt) ≤ 2 := by
      have hb : ∀ X, (qt X).rank ≤ 2 := by
        intro X
        refine rank_le_of_generic qt rbar X₅ hX₅.ge (fun X hX => ?_) X
        have h0 : (rbar X * GK) * (PmK * q' X) = 0 := by
          rw [← Matrix.mul_assoc, ← hrfac X, hRQ' X]
        have h1 := rank_add_rank_le_of_mul_eq_zero h0
        rw [Fintype.card_fin] at h1
        have h2 : (rbar X).rank ≤ (rbar X * GK).rank := by
          conv_lhs => rw [hrfac X]
          exact Matrix.rank_mul_le_left _ _
        show (PmK * q' X).rank ≤ 2
        omega
      exact crk_le_of_forall (by rintro _ ⟨X, rfl⟩; exact hb X)
    have hqt3 : ncrk (LinearMap.range qt) ≤ 3 := by
      have h1 := ncrk_le_fpc (LinearMap.range qt)
      have h2 : fpc (crk (LinearMap.range qt)) ≤ fpc 2 := fpc_mono hqtc
      rw [fpc_two] at h2
      omega
    have hq'n : ncrk (LinearMap.range q') ≤ finrank K K3 + ncrk (LinearMap.range qt) :=
      rowQuot_ncrk q' K3 GK PmK hPmK'
    have hqq' : ncrk (LinearMap.range qf) ≤ ncrk (LinearMap.range q') := by
      have h := ncrk_mulLeft_le q' EV
      have heq : mulLeftLin EV ∘ₗ q' = qf := LinearMap.ext fun X => hfac X
      rwa [heq] at h
    omega
  · -- `ncrk R̄ = 5`: a size-7 compression of `R` with `q ≥ 2`
    obtain ⟨U', Y', hc', hs'⟩ := exists_compression_eq_ncrk (LinearMap.range rbar)
    rw [Fintype.card_fin] at hs'
    have hcR : IsCompression (LinearMap.range rf) (U'.map EV.mulVecLin) Y' := by
      rintro _ ⟨X, rfl⟩ u hu
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hu
      have := hc' _ ⟨X, rfl⟩ u' hu'
      rw [LinearMap.comp_apply, mulRightLin_apply, ← Matrix.mulVec_mulVec] at this
      rw [Matrix.mulVecLin_apply]
      exact this
    have hfU : finrank K ↥(U'.map EV.mulVecLin) = finrank K U' :=
      ((Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hEVk) U').finrank_eq).symm
    have hU'le : finrank K U' ≤ finrank K V := (Submodule.finrank_le U').trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    have hcT := isCompression_trSp hcR
    have h1 := finrank_perp (U'.map EV.mulVecLin)
    have h2 := finrank_perp Y'
    have hsize := ncrk_le_of_compression hcR
    have hdR' : dQrow (LinearMap.range rf) = dQ (trSp (LinearMap.range rf)) := rfl
    have hsh := spanShapes_holds (K := K) ι m' (trSp (LinearMap.range rf))
      (by rw [crk_trSp]; exact hRc) (by rw [ncrk_trSp]; exact hRn)
      (finrank K (perp (U'.map EV.mulVecLin))) (Fintype.card m' - finrank K (perp Y')) (by omega)
      ⟨perp Y', perp (U'.map EV.mulVecLin), hcT, rfl, rfl⟩
    rcases hsh with ⟨hp0, -⟩ | ⟨hp6, hq1⟩ | ⟨hp3, hq4⟩ | hd7
    · omega
    · exact h61 ⟨_, _, hcT, hp6, hq1⟩
    · exact h34 ⟨_, _, hcT, hp3, hq4⟩
    · omega

end Fam

section Normal

variable [Infinite K] {r : ℕ} {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m']
  [DecidableEq n']

/-- The normalised case `crk Q = 5` of the proof of `M(11) ≤ 17` (note lines 60–84). -/
theorem m11_core (h5 : Base5 K) (hr : r = 11)
    {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)} (hA : Matrix.fromBlocks 1 0 0 0 ∈ L)
    (hcrk : crk L ≤ r) (hn : 18 ≤ ncrk L) (hQc : crk (L.map blkQ) = 5) : False := by
  classical
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA hcrk hB).1
  have hQn7 : 7 ≤ ncrk (L.map blkQ) := by
    have := ncrk_le_add_ncrk_blkQ hS
    omega
  have hRn7 : 7 ≤ ncrk (L.map blkR) := by
    have := ncrk_le_add_ncrk_blkR hS
    omega
  have hsum := crk_blkQ_add_crk_blkR hA hcrk
  have hQn : ncrk (L.map blkQ) = 7 := le_antisymm (h5 (Fin r) n' (L.map blkQ) hQc) hQn7
  -- the facts about `Q`, and Theorem 1.1(1)
  obtain ⟨hiQ, h61Q, h34Q⟩ := m11_qfacts hr hA hcrk hn hQc hQn
  have hdQ9 : dQ (L.map blkQ) ≤ 9 := by
    rcases span_dichotomy (L.map blkQ) hQc hQn with h | h | h
    · exact h
    · exact absurd h h61Q
    · exact absurd h h34Q
  have hR5 := five_le_crk_of_ncrk _ hRn7
  have hRc : crk (L.map blkR) = 5 := by omega
  have hRn : ncrk (L.map blkR) = 7 := le_antisymm (h5 m' (Fin r) (L.map blkR) hRc) hRn7
  -- the facts about `Rᵀ`
  have hA' : Matrix.fromBlocks 1 0 0 0 ∈ trSp L := by
    rw [mem_trSp, fromBlocks_one_transpose]
    exact hA
  have hcrk' : crk (trSp L) ≤ r := by rw [crk_trSp]; exact hcrk
  have hn' : 18 ≤ ncrk (trSp L) := by rw [ncrk_trSp]; exact hn
  obtain ⟨hiR, h61R, h34R⟩ := m11_qfacts hr hA' hcrk' hn'
    (by rw [trSp_map_blkQ, crk_trSp]; exact hRc) (by rw [trSp_map_blkQ, ncrk_trSp]; exact hRn)
  rw [trSp_map_blkQ, trSp_map_blkR, crk_trSp] at hiR
  rw [trSp_map_blkQ] at h61R h34R
  -- Subcase B
  refine subB (blkQ ∘ₗ L.subtype) (blkR ∘ₗ L.subtype) (by rw [Fintype.card_fin, hr])
    (fun X => (block_core hA hcrk X.2).2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [range_blk_comp]; exact hQc
  · rw [range_blk_comp]; exact hRc
  · rw [range_blk_comp]; exact hQn
  · rw [range_blk_comp]; exact hRn
  · rw [range_blk_comp]; omega
  · rw [range_blk_comp]
    show 9 ≤ dQ (trSp (L.map blkR))
    omega
  · rw [range_blk_comp]; exact h61R
  · rw [range_blk_comp]; exact h34R

/-- A normalised space with `r = 11` and `ncrk ≥ 18` does not exist (given `M(5) ≤ 7`). -/
theorem m11_normal (h5 : Base5 K) (hr : r = 11)
    {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)} (hA : Matrix.fromBlocks 1 0 0 0 ∈ L)
    (hcrk : crk L ≤ r) (hn : 18 ≤ ncrk L) : False := by
  classical
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA hcrk hB).1
  have hQ5 : 5 ≤ crk (L.map blkQ) :=
    five_le_crk_of_ncrk _ (by have := ncrk_le_add_ncrk_blkQ hS; omega)
  have hR5 : 5 ≤ crk (L.map blkR) :=
    five_le_crk_of_ncrk _ (by have := ncrk_le_add_ncrk_blkR hS; omega)
  have hsum := crk_blkQ_add_crk_blkR hA hcrk
  rcases (by omega : crk (L.map blkQ) = 5 ∨ crk (L.map blkR) = 5) with hQc | hRc
  · exact m11_core h5 hr hA hcrk hn hQc
  · have hA' : Matrix.fromBlocks 1 0 0 0 ∈ trSp L := by
      rw [mem_trSp, fromBlocks_one_transpose]
      exact hA
    have hcrk' : crk (trSp L) ≤ r := by rw [crk_trSp]; exact hcrk
    have hn' : 18 ≤ ncrk (trSp L) := by rw [ncrk_trSp]; exact hn
    exact m11_core h5 hr hA' hcrk' hn' (by rw [trSp_map_blkQ, crk_trSp]; exact hRc)

end Normal

/-- **Theorem 1.1(2), upper bound** (Paper VI source note, line 60), over every infinite field `K`, given
`M(5) ≤ 7` over `K`: every matrix space with `crk L = 11` has `ncrk L ≤ 17`. -/
theorem ncrk_le_17 [Infinite K] (h5 : Base5 K) {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) (h11 : crk L = 11) : ncrk L ≤ 17 := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨A, hAL, hAr⟩ := exists_rank_eq_crk L
  obtain ⟨P, P', Q, Q', hP, hP2, hQ, hQ2, hPAQ⟩ := exists_normal_form A
  have hcardn : Fintype.card (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) = Fintype.card n := by
    have := A.rank_le_card_width
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hncrk : ncrk (transport P Q L) = ncrk L := ncrk_transport hP hP2 hQ hQ2 hcardn L
  have hcrkT : crk (transport P Q L) ≤ A.rank := ((crk_transport hP hQ L).trans hAr.symm).le
  have hA0 : Matrix.fromBlocks 1 0 0 0 ∈ transport P Q L := mem_transport.mpr ⟨A, hAL, hPAQ⟩
  exact m11_normal h5 (hAr.trans h11) hA0 hcrkT (by omega)

/-- `Base5 K → NcrkLe17 K` (Theorem 1.1(2), upper bound, as stated in `PaperVI.Statements`). -/
theorem ncrkLe17_of_base5 [Infinite K] (h5 : Base5 K) : NcrkLe17 K :=
  fun _ _ _ _ L hL => ncrk_le_17 h5 L hL

/-- `M(11) ≤ 17` for Paper III's `M(r)` (`Mmax`), given `M(5) ≤ 7` over every algebraically closed field
`K : Type`. -/
theorem Mmax_eleven_le (h5 : ∀ (K : Type) [Field K] [IsAlgClosed K], Base5 K) : Mmax 11 ≤ 17 := by
  refine csSup_le' fun s hs => ?_
  obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
  exact ncrk_le_17 (h5 K) L hc

/-- The base cases of `M(r) ≤ H*_13(r)` taken as a named hypothesis: `M(5) ≤ 7`, `M(8) ≤ 13`, `M(10) ≤ 16`,
`M(12) ≤ 21` (`M(11) ≤ 17` is not among them: it is `ncrk_le_17`). The first three are cited and not proved in this
development; `M(12) ≤ 21` also follows from `M(5) ≤ 7` by `ncrk_le_20_of_base5` (module `PaperVI.Core9`). -/
def H13Base' (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)),
    (crk L = 5 → ncrk L ≤ 7) ∧ (crk L = 8 → ncrk L ≤ 13) ∧ (crk L = 10 → ncrk L ≤ 16) ∧
      (crk L = 12 → ncrk L ≤ 21)

/-- **The bound `M(r) ≤ H*_13(r)`** over every infinite field, from `H13Base' K`; the base cases
`r = 4` (Tensor-Rank Paper II), `r = 9` (Paper IV) and `r = 11` (`ncrk_le_17`) are proved. -/
theorem ncrk_le_H13s' [Infinite K] (hB : H13Base' K) {m n : Type*} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) : ncrk L ≤ H13s (crk L) := by
  have h5 : Base5 K := fun m n _ _ L hL => (hB m n L).1 hL
  refine ncrk_le_H13s (fun m n _ _ L => ?_) L
  obtain ⟨b5, b8, b10, b12⟩ := hB m n L
  exact ⟨b5, b8, b10, fun h => ncrk_le_17 h5 L h, b12⟩

/-- `M(r) ≤ H*_13(r)` for Paper III's `M(r)` (`Mmax`), given the remaining base cases over every
algebraically closed field `K : Type`. -/
theorem Mmax_le_H13s' (hB : ∀ (K : Type) [Field K] [IsAlgClosed K], H13Base' K) (r : ℕ) :
    Mmax r ≤ H13s r := by
  refine csSup_le' fun s hs => ?_
  obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
  rw [← hc]
  exact ncrk_le_H13s' (hB K) L

end PaperVI
