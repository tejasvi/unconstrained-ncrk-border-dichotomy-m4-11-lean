/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.Step1

/-!
# The master step (Steps 1–3 of the proof of Theorem 1.1)

`master_step`: let `L` satisfy `crk L = r`, `ncrk L ≥ r + N`, and let `r_min` be such that every space with
`ncrk ≥ N` has `crk ≥ r_min`. Then the data of the paper's Steps 1–3 exist (`StepConcl`):
* the blocks `Q`, `R` of the rank normal form, with `r_Q ≤ r_R` after transposing if necessary;
* a minimal compression `(p*, q*)` of `Q` with maximal `p*`, giving `Q₁₂` (`crk c₁₂`, `ncrk p*`) and `Q₂₁`
  (`crk k`, `ncrk q*`);
* `r_min + 2c₁₂ + r_R ≤ r + p*`, which is Paper VI Lemma 3.1(1) (`univ_comp`);
* if `1 ≤ k < q*`: the data of Proposition 2.2 for `Q₂₁` (`master_abstract`, whose uniqueness hypothesis comes from
  the maximality of `p*`), together with the lifted inequality
  `r_min + 2(c₁₂ + (k − b) + σ) + r_R ≤ r + p* + k + a`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

variable {K : Type*} [Field K]

/-- The data of Steps 1–3 of the proof of Theorem 1.1. -/
def StepConcl (K : Type*) [Field K] (r N rmin : ℕ) : Prop :=
  ∃ (rQ rR nQ nR p c12 k qs : ℕ),
    rQ + rR ≤ r ∧ rQ ≤ rR ∧ Realized K rQ nQ ∧ Realized K rR nR ∧ N ≤ nQ ∧ N ≤ nR ∧
    p + qs = nQ ∧ c12 + k ≤ rQ ∧ Realized K c12 p ∧ Realized K k qs ∧
    rmin + 2 * c12 + rR ≤ r + p ∧
    (1 ≤ k → k < qs →
      ∃ (rQQ a b σ c12' c21' pc qc cR cB nB : ℕ),
        Realized K rQQ (qs - k) ∧ 1 ≤ rQQ ∧ Realized K cR (a + b) ∧ cR + rQQ ≤ k ∧ qs - k < a + b ∧
        b ≤ k ∧ σ ≤ rQQ ∧ Realized K c12' pc ∧ Realized K c21' qc ∧ c12' + c21' ≤ σ ∧ c12' + c21' ≤ b ∧
        qs - k ≤ (k - b) + pc + qc ∧ Realized K cB nB ∧ cB + rQQ ≤ (k - b) + σ + c21' ∧
        (0 < (k - b) + pc → qs < k + pc + nB) ∧
        rmin + 2 * (c12 + ((k - b) + σ)) + rR ≤ r + (p + (k + a)))

/-- **The master step for a normalised space** with `r_Q ≤ r_R`. -/
theorem core_normalized [Infinite K] {r : ℕ} {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m']
    [DecidableEq n'] (L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K))
    (hB : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L ≤ r) {N rmin : ℕ} (hN : r + N ≤ ncrk L)
    (hmin : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)), N ≤ ncrk M → rmin ≤ crk M)
    (hQR : crk (L.map blkQ) ≤ crk (L.map blkR)) : StepConcl K r N rmin := by
  classical
  have hS : ∀ X ∈ L, X.toBlocks₂₂ = 0 := fun X hX => (block_core hB hcrk hX).1
  set Q := L.map (blkQ (K := K) (r := r) (m' := m') (n' := n')) with hQ
  set R := L.map (blkR (K := K) (r := r) (m' := m') (n' := n')) with hR
  have hnQ : ncrk L ≤ r + ncrk Q := ncrk_le_add_ncrk_blkQ hS
  have hnR : ncrk L ≤ r + ncrk R := ncrk_le_add_ncrk_blkR hS
  have hrQR : crk Q + crk R ≤ r := crk_blkQ_add_crk_blkR hB hcrk
  set pf : L →ₗ[K] Matrix (Fin r) (Fin r) K := PaperIV.blkP ∘ₗ L.subtype with hpf
  set qf : L →ₗ[K] Matrix (Fin r) n' K := blkQ ∘ₗ L.subtype with hqf
  set rf : L →ₗ[K] Matrix m' (Fin r) K := blkR ∘ₗ L.subtype with hrf
  have hRQ : ∀ X, rf X * qf X = 0 := fun X => (block_core hB hcrk X.2).2
  have hRPQ : ∀ X, rf X * pf X * qf X = 0 := fun X => block_core_RPQ hB hcrk X.2
  have hNfam : ∀ (U : Submodule K (Fin r ⊕ n' → K)) (Y : Submodule K (Fin r ⊕ m' → K)),
      (∀ X, ∀ u ∈ U, Matrix.fromBlocks (pf X) (qf X) (rf X) 0 *ᵥ u ∈ Y) →
        r + N ≤ finrank K Y + (Fintype.card (Fin r ⊕ n') - finrank K U) := by
    intro U Y h
    have hc : IsCompression L U Y := by
      intro X hX u hu
      have := h ⟨X, hX⟩ u hu
      have e : Matrix.fromBlocks (pf ⟨X, hX⟩) (qf ⟨X, hX⟩) (rf ⟨X, hX⟩) 0 = X := by
        rw [← hS X hX]
        exact Matrix.fromBlocks_toBlocks X
      rwa [e] at this
    exact hN.trans (ncrk_le_of_compression hc)
  have hrq : LinearMap.range qf = Q := by rw [hqf, LinearMap.range_comp, Submodule.range_subtype]
  have hrr : LinearMap.range rf = R := by rw [hrf, LinearMap.range_comp, Submodule.range_subtype]
  have hι : Fintype.card (Fin r) = r := Fintype.card_fin r
  -- a minimal compression of `Q` with maximal `p*`
  set S : Set ℕ := {p | ∃ (U : Submodule K (n' → K)) (Y : Submodule K (Fin r → K)), IsCompression Q U Y ∧
    finrank K Y + (Fintype.card n' - finrank K U) = ncrk Q ∧ finrank K Y = p} with hSdef
  have hSne : S.Nonempty := by
    obtain ⟨U, Y, hc, hs⟩ := exists_compression_eq_ncrk Q
    exact ⟨_, U, Y, hc, hs, rfl⟩
  have hSbdd : BddAbove S := ⟨r, by
    rintro p ⟨U, Y, -, -, rfl⟩
    have := Submodule.finrank_le Y
    simpa using this⟩
  obtain ⟨U1, Y1, hc1, hs1, hp1⟩ := Nat.sSup_mem hSne hSbdd
  have hmax : ∀ (U : Submodule K (n' → K)) (Y : Submodule K (Fin r → K)), IsCompression Q U Y →
      finrank K Y + (Fintype.card n' - finrank K U) = ncrk Q → finrank K Y ≤ finrank K Y1 := by
    intro U Y hc hs
    rw [hp1]
    exact le_csSup hSbdd ⟨U, Y, hc, hs, rfl⟩
  -- the blocks `Q₁₂` and `Q₂₁`
  obtain ⟨c, cY', q12, -, hcU, hn12, -, -, -, hq12r⟩ := comp_blocks Q U1 Y1 hc1
  obtain ⟨c', cY, q21, hc', hlift, hn21, hpt⟩ := quot_block Q U1 Y1 hc1
  have hn12le : ncrk (LinearMap.range q12) ≤ finrank K Y1 := by
    have := ncrk_le_card_height (LinearMap.range q12)
    rwa [Fintype.card_fin] at this
  have hn21le : ncrk (LinearMap.range q21) ≤ c' := by
    have := ncrk_le_card_width (LinearMap.range q21)
    rwa [Fintype.card_fin] at this
  have hU1le : finrank K U1 ≤ Fintype.card n' := by
    have := Submodule.finrank_le U1
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have hp12 : ncrk (LinearMap.range q12) = finrank K Y1 := by omega
  have hqs : ncrk (LinearMap.range q21) = c' := by omega
  -- generic points
  obtain ⟨A₁, hA₁, hA₁r⟩ := exists_rank_eq_crk (LinearMap.range q12)
  obtain ⟨X₁, rfl⟩ := hA₁
  obtain ⟨A₂, hA₂, hA₂r⟩ := exists_rank_eq_crk (LinearMap.range q21)
  obtain ⟨X₂, rfl⟩ := hA₂
  have hck : crk (LinearMap.range q12) + crk (LinearMap.range q21) ≤ crk Q := by
    obtain ⟨X, h1, h2⟩ := exists_common_generic q12 q21 X₁ X₂ hA₁r.ge hA₂r.ge
    have h3 := hpt X
    have h4 := rank_le_crk X.2
    rw [← hq12r X] at h3
    omega
  -- `univ_comp` at `(U₁, Y₁)`
  have hUY1 : ∀ X, ∀ u ∈ U1, qf X *ᵥ u ∈ Y1 := fun X u hu =>
    hc1 _ (by rw [← hrq]; exact LinearMap.mem_range_self qf X) u hu
  have hX₁Q : (X₁ : Matrix (Fin r) n' K) ∈ LinearMap.range qf := by rw [hrq]; exact X₁.2
  obtain ⟨X₀, hX₀⟩ := hX₁Q
  have huc := univ_comp pf qf rf hι hRQ hRPQ hNfam hmin U1 Y1 hUY1 X₀
  rw [hrr, hX₀, ← hq12r X₁, hA₁r] at huc
  -- uniqueness of `(0, q*)` for `Q₂₁`
  have huniq21 : ∀ (U2 : Submodule K (Fin c' → K)) (Y2 : Submodule K (Fin cY → K)),
      IsCompression (LinearMap.range q21) U2 Y2 → 1 ≤ finrank K Y2 →
        ncrk (LinearMap.range q21) < finrank K Y2 + (Fintype.card (Fin c') - finrank K U2) := by
    intro U2 Y2 hc2 hY2
    by_contra hcon
    obtain ⟨U', Y', hc'', hY', hU', -⟩ := hlift U2 Y2 hc2
    have h1 := ncrk_le_of_compression hc''
    have hU2 : finrank K U2 ≤ c' := by
      have := Submodule.finrank_le U2
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    simp only [Fintype.card_fin] at hcon
    have h2 := hmax U' Y' hc'' (by omega)
    omega
  refine ⟨crk Q, crk R, ncrk Q, ncrk R, finrank K Y1, crk (LinearMap.range q12), crk (LinearMap.range q21),
    ncrk (LinearMap.range q21), hrQR, hQR, realized Q, realized R, by omega, by omega, by omega, hck,
    realized_eq _ hp12, realized _, huc, ?_⟩
  intro hk1 hkq
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, U2, Y2, hc2, hY2, hU2, Z, hZ, hZd⟩ := master_abstract (LinearMap.range q21) hk1 hkq
      (by rw [Fintype.card_fin]; omega) huniq21
  refine ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, ?_⟩
  -- the lifted `univ_comp`
  obtain ⟨U', Y', hc'', hY', hU', hdim⟩ := hlift U2 Y2 hc2
  obtain ⟨XZ, rfl⟩ := hZ
  obtain ⟨EU2, hEU2r, -⟩ := exists_basisMat U2
  have hZr : (crk (LinearMap.range q21) - b) + σ ≤ ((mulRightLin EU2 ∘ₗ q21) XZ).rank := by
    rw [LinearMap.comp_apply, mulRightLin_apply, ← finrank_map_eq_rank _ _ hEU2r]
    exact hZd
  obtain ⟨X, hX1, hX2⟩ := exists_common_generic q12 (mulRightLin EU2 ∘ₗ q21) X₁ XZ hA₁r.ge hZr
  rw [LinearMap.comp_apply, mulRightLin_apply, ← finrank_map_eq_rank _ _ hEU2r] at hX2
  rw [hq12r X] at hX1
  have hd := hdim X
  have hUY' : ∀ X', ∀ u ∈ U', qf X' *ᵥ u ∈ Y' := fun X' u hu =>
    hc'' _ (by rw [← hrq]; exact LinearMap.mem_range_self qf X') u hu
  have hXQ : (X : Matrix (Fin r) n' K) ∈ LinearMap.range qf := by rw [hrq]; exact X.2
  obtain ⟨X0', hX0'⟩ := hXQ
  have huc' := univ_comp pf qf rf hι hRQ hRPQ hNfam hmin U' Y' hUY' X0'
  rw [hrr, hX0'] at huc'
  omega

/-- **The master step** (Steps 1–3 of the proof of Theorem 1.1) for an arbitrary space. -/
theorem master_step [Infinite K] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (L : Submodule K (Matrix m n K)) {N rmin : ℕ} (hN : crk L + N ≤ ncrk L)
    (hmin : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)), N ≤ ncrk M → rmin ≤ crk M) :
    StepConcl K (crk L) N rmin := by
  classical
  obtain ⟨A, hA, hAr⟩ := exists_rank_eq_crk L
  obtain ⟨P, P', R, R', hP, hP2, hR, hR2, hPAR⟩ := exists_normal_form A
  have hkn : A.rank ≤ Fintype.card n := A.rank_le_card_width
  have hcn : Fintype.card (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) = Fintype.card n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  set L' := transport P R L with hL'
  have hB' : Matrix.fromBlocks 1 0 0 0 ∈ L' := mem_transport.mpr ⟨A, hA, hPAR⟩
  have hcrk' : crk L' = crk L := crk_transport hP hR L
  have hncrk' : ncrk L' = ncrk L := ncrk_transport hP hP2 hR hR2 hcn L
  rw [← hAr]
  by_cases hQR : crk (L'.map blkQ) ≤ crk (L'.map blkR)
  · exact core_normalized L' hB' (by omega) (by omega) hmin hQR
  · have hBt : Matrix.fromBlocks 1 0 0 0 ∈ trSp L' := by
      rw [mem_trSp, fromBlocks_one_transpose]
      exact hB'
    have hcrkt : crk (trSp L') = crk L' := crk_trSp L'
    have hncrkt : ncrk (trSp L') = ncrk L' := ncrk_trSp L'
    have hQRt : crk ((trSp L').map blkQ) ≤ crk ((trSp L').map blkR) := by
      rw [trSp_map_blkQ, trSp_map_blkR, crk_trSp, crk_trSp]
      omega
    exact core_normalized (trSp L') hBt (by omega) (by omega) hmin hQRt

end PaperVII
