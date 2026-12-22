/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.MasterAbs1

/-!
# Proposition 2.2, basis-free form

`master_abstract`: for a space `Q₀ ⊆ Mat_{m×n}` over an infinite field with `n = ncrk Q₀ > crk Q₀ = k ≥ 1`,
where `(0, ncrk Q₀)` is the unique minimal compression, the conclusions of Proposition 2.2 hold for suitable
choices. They are stated through the spaces realizing the relevant `(crk, ncrk)` pairs. The proof moves `Q₀` into
the adapted bases of `MasterSchur` by three changes of basis:
* the rank normal form;
* bases adapted to a minimal compression `(a, b)` of `R_Q`;
* bases adapted to a minimal compression `(p_c, q_c)` of `Q_c`.

It then applies `master_schur` and pulls the `(k + a, b)`-compression back to `Q₀`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

variable {K : Type*} [Field K]

lemma single_inl_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (j : α) :
    (Pi.single (Sum.inl j) (1 : K) : α ⊕ β → K) = Sum.elim (Pi.single j 1) 0 := by
  funext x
  rcases x with x | x <;> simp [Pi.single_apply]

lemma mul3_entry {α β γ δ : Type*} [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq δ]
    (A : Matrix α β K) (B : Matrix β γ K) (C : Matrix γ δ K) (i : α) (j : δ) :
    (A * B * C) i j = (A *ᵥ (B *ᵥ (C *ᵥ Pi.single j 1))) i := by
  rw [entry_eq_mulVec_single (A * B * C) i j, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- **Change of basis to the adapted coordinates of `MasterSchur`.** -/
theorem adapt_exists [Infinite K] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Q0 : Submodule K (Matrix m n K)) :
    ∃ (a pc b2 a' bY d2 d1 : ℕ) (Q3 : Submodule K (Matrix ((Fin a ⊕ (Fin pc ⊕ Fin b2)) ⊕ (Fin a' ⊕ Fin bY))
        ((Fin a ⊕ (Fin pc ⊕ Fin b2)) ⊕ (Fin d2 ⊕ Fin d1)) K)),
      Matrix.fromBlocks 1 0 0 0 ∈ Q3 ∧ crk Q3 = crk Q0 ∧ ncrk Q3 = ncrk Q0 ∧
      a + (pc + b2) = crk Q0 ∧ a + (pc + b2) + (d2 + d1) = Fintype.card n ∧ Pulls Q3 Q0 ∧
      (∀ X ∈ Q3, ∀ (i : Fin bY) (j : Fin a), X (Sum.inr (Sum.inr i)) (Sum.inl (Sum.inl j)) = 0) ∧
      a' + (pc + b2) = ncrk (Q3.map blkRQ) ∧
      (∀ X ∈ Q3, ∀ (i : Fin b2) (j : Fin d1), X (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j)) = 0) ∧
      pc + d2 = ncrk (Q3.map blkQc) := by
  classical
  -- Step A: the rank normal form
  obtain ⟨A, hA, hAr⟩ := exists_rank_eq_crk Q0
  obtain ⟨P, P', R, R', hP, hP2, hR, hR2, hPAR⟩ := exists_normal_form A
  have hkn : A.rank ≤ Fintype.card n := A.rank_le_card_width
  have hcn1 : Fintype.card (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) = Fintype.card n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  set Q1 := transport P R Q0 with hQ1
  have hB1 : Matrix.fromBlocks 1 0 0 0 ∈ Q1 := mem_transport.mpr ⟨A, hA, hPAR⟩
  have hcrk1 : crk Q1 = crk Q0 := crk_transport hP hR Q0
  have hncrk1 : ncrk Q1 = ncrk Q0 := ncrk_transport hP hP2 hR hR2 hcn1 Q0
  have hpull1 : Pulls Q1 Q0 := pulls_transport hP hP2 hR hR2 Q0
  -- Step B: bases adapted to a minimal compression of `R_Q`
  set RQ1 := Q1.map (subLin (K := K) (Sum.inr : Fin (Fintype.card m - A.rank) → _)
    (Sum.inl : Fin A.rank → Fin A.rank ⊕ Fin (Fintype.card n - A.rank))) with hRQ1
  obtain ⟨UR, YR, hcR, hsR⟩ := exists_compression_eq_ncrk RQ1
  obtain ⟨bU, GU, GU', hGU1, hGU2, hGUc, hGUin, -⟩ := exists_adapted UR
  obtain ⟨bY, GY, GY', hGY1, hGY2, hGYc, -, hGYout⟩ := exists_adapted YR
  simp only [Fintype.card_fin] at hGUc hGYc
  set D1 := Matrix.fromBlocks GU' 0 0 GY' with hD1def
  set D1' := Matrix.fromBlocks GU 0 0 GY with hD1'def
  set E1 := Matrix.fromBlocks GU 0 0 (1 : Matrix (Fin (Fintype.card n - A.rank))
    (Fin (Fintype.card n - A.rank)) K) with hE1def
  set E1' := Matrix.fromBlocks GU' 0 0 (1 : Matrix (Fin (Fintype.card n - A.rank))
    (Fin (Fintype.card n - A.rank)) K) with hE1'def
  have hD1 : D1' * D1 = 1 := by simp [hD1def, hD1'def, Matrix.fromBlocks_multiply, hGU1, hGY1]
  have hD1' : D1 * D1' = 1 := by simp [hD1def, hD1'def, Matrix.fromBlocks_multiply, hGU2, hGY2]
  have hE1 : E1 * E1' = 1 := by simp [hE1def, hE1'def, Matrix.fromBlocks_multiply, hGU1]
  have hE1' : E1' * E1 = 1 := by simp [hE1def, hE1'def, Matrix.fromBlocks_multiply, hGU2]
  have hcn2 : Fintype.card ((Fin (finrank K UR) ⊕ Fin bU) ⊕ Fin (Fintype.card n - A.rank)) =
      Fintype.card (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  set Q2 := transport D1 E1 Q1 with hQ2
  have hB2 : Matrix.fromBlocks 1 0 0 0 ∈ Q2 := by
    refine mem_transport.mpr ⟨_, hB1, ?_⟩
    rw [hD1def, hE1def, diag_mul_mul]
    simp [hGU2]
  have hcrk2 : crk Q2 = crk Q1 := crk_transport hD1 hE1 Q1
  have hncrk2 : ncrk Q2 = ncrk Q1 := ncrk_transport hD1 hD1' hE1 hE1' hcn2 Q1
  have hpull2 : Pulls Q2 Q1 := pulls_transport hD1 hD1' hE1 hE1' Q1
  have hR2map : Q2.map (subLin Sum.inr Sum.inl) = transport GY' GU RQ1 := by
    rw [hQ2, hD1def, hE1def, map_sub21_transport]
  have hRz2 : ∀ X ∈ Q2, ∀ (i : Fin bY) (j : Fin (finrank K UR)),
      X (Sum.inr (Sum.inr i)) (Sum.inl (Sum.inl j)) = 0 := by
    intro X hX i j
    have hmem : subLin Sum.inr Sum.inl X ∈ transport GY' GU RQ1 := by
      rw [← hR2map]; exact Submodule.mem_map_of_mem hX
    obtain ⟨Z, hZ, hZe⟩ := mem_transport.mp hmem
    have e : X (Sum.inr (Sum.inr i)) (Sum.inl (Sum.inl j)) = (GY' * Z * GU) (Sum.inr i) (Sum.inl j) := by
      rw [hZe]; rfl
    rw [e, mul3_entry, single_inl_eq]
    exact hGYout _ (hcR Z hZ _ (hGUin _)) i
  -- Step C: bases adapted to a minimal compression of `Q_c`
  set Qc2 := Q2.map (subLin (K := K)
    (fun c : Fin bU => (Sum.inl (Sum.inr c) : (Fin (finrank K UR) ⊕ Fin bU) ⊕ (Fin (finrank K YR) ⊕ Fin bY)))
    (Sum.inr : Fin (Fintype.card n - A.rank) → (Fin (finrank K UR) ⊕ Fin bU) ⊕
      Fin (Fintype.card n - A.rank))) with hQc2
  obtain ⟨Uc, Yc, hcC, hsC⟩ := exists_compression_eq_ncrk Qc2
  obtain ⟨b2, GC, GC', hGC1, hGC2, hGCc, -, hGCout⟩ := exists_adapted Yc
  obtain ⟨d2, GJ, GJ', hGJ1, hGJ2, hGJc, hGJin, -⟩ := exists_adapted Uc
  simp only [Fintype.card_fin] at hGCc hGJc
  set ee := Equiv.sumComm (Fin d2) (Fin (finrank K Uc)) with hee
  set GJs := GJ.submatrix (Equiv.refl _) ee with hGJs
  set GJs' := GJ'.submatrix ee (Equiv.refl _) with hGJs'
  have hGJs1 : GJs * GJs' = 1 := by
    rw [hGJs, hGJs', Matrix.submatrix_mul_equiv, hGJ1, Matrix.submatrix_one_equiv]
  have hGJs2 : GJs' * GJs = 1 := by
    rw [hGJs, hGJs', Matrix.submatrix_mul_equiv, hGJ2, Matrix.submatrix_one_equiv]
  have hGJcol : ∀ j, GJs *ᵥ Pi.single (Sum.inr j) 1 = GJ *ᵥ Sum.elim (Pi.single j 1) 0 := by
    intro j
    rw [← single_inl_eq, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    ext i
    simp [hGJs, hee]
  set D2 := Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix (Fin (finrank K UR)) (Fin (finrank K UR)) K) 0 0
    GC') 0 0 (1 : Matrix (Fin (finrank K YR) ⊕ Fin bY) (Fin (finrank K YR) ⊕ Fin bY) K) with hD2def
  set D2' := Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix (Fin (finrank K UR)) (Fin (finrank K UR)) K) 0 0
    GC) 0 0 (1 : Matrix (Fin (finrank K YR) ⊕ Fin bY) (Fin (finrank K YR) ⊕ Fin bY) K) with hD2'def
  set E2 := Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix (Fin (finrank K UR)) (Fin (finrank K UR)) K) 0 0
    GC) 0 0 GJs with hE2def
  set E2' := Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix (Fin (finrank K UR)) (Fin (finrank K UR)) K) 0 0
    GC') 0 0 GJs' with hE2'def
  have hD2 : D2' * D2 = 1 := by simp [hD2def, hD2'def, Matrix.fromBlocks_multiply, hGC1]
  have hD2' : D2 * D2' = 1 := by simp [hD2def, hD2'def, Matrix.fromBlocks_multiply, hGC2]
  have hE2 : E2 * E2' = 1 := by simp [hE2def, hE2'def, Matrix.fromBlocks_multiply, hGC1, hGJs1]
  have hE2' : E2' * E2 = 1 := by simp [hE2def, hE2'def, Matrix.fromBlocks_multiply, hGC2, hGJs2]
  have hcn3 : Fintype.card ((Fin (finrank K UR) ⊕ (Fin (finrank K Yc) ⊕ Fin b2)) ⊕
      (Fin d2 ⊕ Fin (finrank K Uc))) =
      Fintype.card ((Fin (finrank K UR) ⊕ Fin bU) ⊕ Fin (Fintype.card n - A.rank)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  set Q3 := transport D2 E2 Q2 with hQ3
  have hB3 : Matrix.fromBlocks 1 0 0 0 ∈ Q3 := by
    refine mem_transport.mpr ⟨_, hB2, ?_⟩
    rw [hD2def, hE2def, diag_mul_mul]
    simp [Matrix.fromBlocks_multiply, hGC2]
  have hcrk3 : crk Q3 = crk Q2 := crk_transport hD2 hE2 Q2
  have hncrk3 : ncrk Q3 = ncrk Q2 := ncrk_transport hD2 hD2' hE2 hE2' hcn3 Q2
  have hpull : Pulls Q3 Q0 := (pulls_transport hD2 hD2' hE2 hE2' Q2).trans (hpull2.trans hpull1)
  have hcardn3 : Fintype.card ((Fin (finrank K UR) ⊕ (Fin (finrank K Yc) ⊕ Fin b2)) ⊕
      (Fin d2 ⊕ Fin (finrank K Uc))) = Fintype.card n := by omega
  have hk : crk Q0 = A.rank := hAr.symm
  -- the hypotheses of `MasterSchur` for `Q3`
  have hRz3 : ∀ X ∈ Q3, ∀ (i : Fin bY) (j : Fin (finrank K UR)),
      X (Sum.inr (Sum.inr i)) (Sum.inl (Sum.inl j)) = 0 := by
    intro X hX i j
    obtain ⟨X2, hX2, rfl⟩ := mem_transport.mp hX
    rw [hD2def, hE2def, diag_mul_mul]
    have := hRz2 X2 hX2 i j
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁] using this
  have hQc3map : Q3.map (blkQc (K := K) (Cu := Fin (finrank K UR)) (C1 := Fin (finrank K Yc)) (C2 := Fin b2)
      (Rc := Fin (finrank K YR)) (Ru := Fin bY) (J1 := Fin d2) (J2 := Fin (finrank K Uc))) =
      transport GC' GJs Qc2 := by
    rw [hQ3, hD2def, hE2def, hQc2]
    exact map_sub12r_transport _ _ _ _ Q2
  have hQcz3 : ∀ X ∈ Q3, ∀ (i : Fin b2) (j : Fin (finrank K Uc)),
      X (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j)) = 0 := by
    intro X hX i j
    have hmem : blkQc X ∈ transport GC' GJs Qc2 := by
      rw [← hQc3map]; exact Submodule.mem_map_of_mem hX
    obtain ⟨Z, hZ, hZe⟩ := mem_transport.mp hmem
    have e : X (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j)) = (GC' * Z * GJs) (Sum.inr i) (Sum.inr j) := by
      rw [hZe]; rfl
    rw [e, mul3_entry, hGJcol]
    exact hGCout _ (hcC Z hZ _ (hGJin _)) i
  have hRQ3map : Q3.map (blkRQ (K := K) (Cu := Fin (finrank K UR)) (C1 := Fin (finrank K Yc)) (C2 := Fin b2)
      (Rc := Fin (finrank K YR)) (Ru := Fin bY) (J1 := Fin d2) (J2 := Fin (finrank K Uc))) =
      transport 1 (Matrix.fromBlocks 1 0 0 GC) (transport GY' GU RQ1) := by
    rw [← hR2map, hQ3, hD2def, hE2def]
    exact map_sub21_transport _ _ _ _ Q2
  have hab3 : Fintype.card (Fin (finrank K YR)) + (Fintype.card (Fin (finrank K Yc)) + Fintype.card (Fin b2)) =
      ncrk (Q3.map (blkRQ (K := K) (Cu := Fin (finrank K UR)) (C1 := Fin (finrank K Yc)) (C2 := Fin b2)
      (Rc := Fin (finrank K YR)) (Ru := Fin bY) (J1 := Fin d2) (J2 := Fin (finrank K Uc)))) := by
    rw [hRQ3map]
    have h1 : Matrix.fromBlocks (1 : Matrix (Fin (finrank K UR)) (Fin (finrank K UR)) K) 0 0 GC *
        Matrix.fromBlocks (1 : Matrix (Fin (finrank K UR)) (Fin (finrank K UR)) K) 0 0 GC' = 1 := by
      simp [Matrix.fromBlocks_multiply, hGC1]
    have h2 : Matrix.fromBlocks (1 : Matrix (Fin (finrank K UR)) (Fin (finrank K UR)) K) 0 0 GC' *
        Matrix.fromBlocks (1 : Matrix (Fin (finrank K UR)) (Fin (finrank K UR)) K) 0 0 GC = 1 := by
      simp [Matrix.fromBlocks_multiply, hGC2]
    rw [ncrk_transport (Matrix.one_mul (1 : Matrix (Fin (finrank K YR) ⊕ Fin bY) (Fin (finrank K YR) ⊕ Fin bY) K))
      (Matrix.one_mul (1 : Matrix (Fin (finrank K YR) ⊕ Fin bY) (Fin (finrank K YR) ⊕ Fin bY) K)) h1 h2
      (by simp [Fintype.card_sum]; omega),
      ncrk_transport hGY1 hGY2 hGU1 hGU2 (by simp [Fintype.card_sum]; omega)]
    simp only [Fintype.card_fin] at hsR ⊢
    omega
  have hpq3 : Fintype.card (Fin (finrank K Yc)) + Fintype.card (Fin d2) =
      ncrk (Q3.map (blkQc (K := K) (Cu := Fin (finrank K UR)) (C1 := Fin (finrank K Yc)) (C2 := Fin b2)
      (Rc := Fin (finrank K YR)) (Ru := Fin bY) (J1 := Fin d2) (J2 := Fin (finrank K Uc)))) := by
    rw [hQc3map, ncrk_transport hGC1 hGC2 hGJs1 hGJs2 (by simp [Fintype.card_sum]; omega)]
    simp only [Fintype.card_fin] at hsC ⊢
    omega
  simp only [Fintype.card_fin, Fintype.card_sum] at hab3 hpq3 hcardn3
  exact ⟨finrank K UR, finrank K Yc, b2, finrank K YR, bY, d2, finrank K Uc, Q3, hB3,
    hcrk3.trans (hcrk2.trans hcrk1), hncrk3.trans (hncrk2.trans hncrk1), by omega, by omega, hpull, hRz3,
    hab3, hQcz3, hpq3⟩

lemma realized_eq {p q : Type} [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)) {s : ℕ}
    (h : ncrk M = s) : Realized K (crk M) s := ⟨p, q, inferInstance, inferInstance, M, rfl, h⟩

/-- **Proposition 2.2, basis-free form.** -/
theorem master_abstract [Infinite K] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Q0 : Submodule K (Matrix m n K)) (hk1 : 1 ≤ crk Q0) (hq : crk Q0 < ncrk Q0)
    (hn : Fintype.card n = ncrk Q0)
    (huniq : ∀ (U : Submodule K (n → K)) (Y : Submodule K (m → K)), IsCompression Q0 U Y →
      1 ≤ finrank K Y → ncrk Q0 < finrank K Y + (Fintype.card n - finrank K U)) :
    ∃ (rQQ a b σ c12' c21' pc qc cR cB nB : ℕ),
      Realized K rQQ (ncrk Q0 - crk Q0) ∧ 1 ≤ rQQ ∧
      Realized K cR (a + b) ∧ cR + rQQ ≤ crk Q0 ∧ ncrk Q0 - crk Q0 < a + b ∧ b ≤ crk Q0 ∧
      σ ≤ rQQ ∧ Realized K c12' pc ∧ Realized K c21' qc ∧ c12' + c21' ≤ σ ∧ c12' + c21' ≤ b ∧
      ncrk Q0 - crk Q0 ≤ (crk Q0 - b) + pc + qc ∧
      Realized K cB nB ∧ cB + rQQ ≤ (crk Q0 - b) + σ + c21' ∧
      (0 < (crk Q0 - b) + pc → ncrk Q0 < crk Q0 + pc + nB) ∧
      ∃ (U : Submodule K (n → K)) (Y : Submodule K (m → K)), IsCompression Q0 U Y ∧
        finrank K Y = crk Q0 + a ∧ Fintype.card n - finrank K U = b ∧
        ∃ X ∈ Q0, (crk Q0 - b) + σ ≤ finrank K (U.map X.mulVecLin) := by
  classical
  obtain ⟨a, pc, b2, a', bY, d2, d1, Q3, hB3, hcrk3, hncrk3, hka, hcn, hpull, hRz3, hab3, hQcz3, hpq3⟩ :=
    adapt_exists Q0
  have huniq3 : ∀ (U : Submodule K ((Fin a ⊕ (Fin pc ⊕ Fin b2)) ⊕ (Fin d2 ⊕ Fin d1) → K))
      (Y : Submodule K ((Fin a ⊕ (Fin pc ⊕ Fin b2)) ⊕ (Fin a' ⊕ Fin bY) → K)),
      IsCompression Q3 U Y → 1 ≤ finrank K Y →
      Fintype.card (Fin a) + (Fintype.card (Fin pc) + Fintype.card (Fin b2)) +
        (Fintype.card (Fin d2) + Fintype.card (Fin d1)) <
        finrank K Y + (Fintype.card ((Fin a ⊕ (Fin pc ⊕ Fin b2)) ⊕ (Fin d2 ⊕ Fin d1)) - finrank K U) := by
    intro U Y hc hY
    obtain ⟨U'', Y'', hc'', hU'', hY'', -⟩ := hpull U Y hc
    have := huniq U'' Y'' hc'' (by omega)
    simp only [Fintype.card_fin, Fintype.card_sum]
    omega
  have hMS := master_schur (K := K) (Fin a) (Fin pc) (Fin b2) (Fin a') (Fin bY) (Fin d2) (Fin d1) Q3
    (by simp only [Fintype.card_fin]; omega) (by simp only [Fintype.card_fin]; omega) hB3
    (by simp only [Fintype.card_fin]; omega) (by simp only [Fintype.card_fin]; omega) huniq3 hRz3
    (by simpa using hab3) hQcz3 (by simpa using hpq3)
  obtain ⟨⟨-, hQQn, hrQQ1, hRQQ⟩, ⟨hab', hCu, hσ, hQc12_21, hQcσ, hQcb, hn12, hn21⟩,
    ⟨hBh, harg, hcomp⟩⟩ := hMS
  have hcov := cover_QQ Q3 hQcz3
  obtain ⟨U3, Y3, hc3, hY3, hU3, X3, hX3, hX3d⟩ := comp_kab hB3
    (by simp only [Fintype.card_fin, Fintype.card_sum]; omega) hRz3
  obtain ⟨U0, Y0, hc0, hU0, hY0, hXd⟩ := hpull U3 Y3 hc3
  obtain ⟨X0, hX0, hX0d⟩ := hXd X3 hX3
  simp only [Fintype.card_fin] at hQQn hRQQ hab' hCu hQcb hn12 hn21 hBh harg hσ hQcσ
  simp only [Fintype.card_fin, Fintype.card_sum] at hcomp hcov hY3 hU3
  have f1 : ncrk (Q3.map blkQQ) = ncrk Q0 - crk Q0 := by omega
  have f2 : ncrk (Q3.map blkRQ) = a' + (pc + b2) := by omega
  have f3 : crk (Q3.map blkRQ) + crk (Q3.map blkQQ) ≤ crk Q0 := by omega
  have f4 : ncrk Q0 - crk Q0 < a' + (pc + b2) := by omega
  have f5 : pc + b2 ≤ crk Q0 := by omega
  have f6 : crk (Q3.map blkQc12) + crk (Q3.map blkQc21) ≤ crk (Q3.map blkQ012) - a := by omega
  have f7 : crk (Q3.map blkQc12) + crk (Q3.map blkQc21) ≤ pc + b2 := by omega
  have f8 : ncrk Q0 - crk Q0 ≤ (crk Q0 - (pc + b2)) + pc + d2 := by omega
  have f9 : crk (Q3.map blkBhat) + crk (Q3.map blkQQ) ≤
      (crk Q0 - (pc + b2)) + (crk (Q3.map blkQ012) - a) + crk (Q3.map blkQc21) := by omega
  have f10 : finrank K Y0 = crk Q0 + a' := by
    clear * - hY0 hY3 hka
    omega
  have f11 : Fintype.card n - finrank K U0 = pc + b2 := by
    clear * - hU0 hU3 hcn
    omega
  have f12 : (crk Q0 - (pc + b2)) + (crk (Q3.map blkQ012) - a) ≤ finrank K (U0.map X0.mulVecLin) := by
    calc (crk Q0 - (pc + b2)) + (crk (Q3.map blkQ012) - a) = crk (Q3.map blkQ012) := by
          clear * - hka hCu
          omega
      _ ≤ finrank K (U3.map X3.mulVecLin) := hX3d
      _ = finrank K (U0.map X0.mulVecLin) := hX0d
  have f13 : 0 < (crk Q0 - (pc + b2)) + pc → ncrk Q0 < crk Q0 + pc + ncrk (Q3.map blkBhat) := by
    intro hpos
    have := (hcomp (by clear * - hpos hka; omega)).2
    clear * - this hka hcn hn
    omega
  exact ⟨crk (Q3.map blkQQ), a', pc + b2, crk (Q3.map blkQ012) - a, crk (Q3.map blkQc12),
    crk (Q3.map blkQc21), pc, d2, crk (Q3.map blkRQ), crk (Q3.map blkBhat), ncrk (Q3.map blkBhat),
    realized_eq _ f1, hrQQ1, realized_eq _ f2, f3, f4, f5, hσ,
    realized_eq _ hn12, realized_eq _ hn21, f6, f7, f8,
    realized _, f9, f13, U0, Y0, hc0, f10, f11, X0, hX0, f12⟩

end PaperVII
