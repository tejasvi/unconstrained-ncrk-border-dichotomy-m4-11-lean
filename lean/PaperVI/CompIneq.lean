/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.M11Upper

/-!
# Paper VI: Lemma 3.1(1) and the first step of the proof of Theorem 1.2(1)

* `univ_comp` (**Lemma 3.1(1)**, universal compression inequality). For block families `P, Q, R` with
  `R Q = 0`, `R P Q = 0` and `card ι = r`, all of whose compressions have size `≥ r + N`, let every space with `ncrk ≥ N` have
  `crk ≥ r_min`. Then for every compression `(U, Y)` of `Q` and every `X`:
  `r_min + 2 dim Q(X)U + r_R ≤ r + dim Y`, i.e. `p ≥ 2 crk(Q₁₂) − Δ_Q`. `univ_comp_codim`: `p + 2q ≥ 2 r_Q − Δ_Q`.
* `comp_blocks`: the blocks `Q₁₂`, `Q₂₁` of a compression (as in `PaperIV.rig_col`).
* `uniq_min` (uniqueness of `(0, q)` in the proof of Theorem 1.2(1); `q ≠ 10` is `core_q10`): if `r ≤ 13`, all compressions have size `≥ r + 9`, `r_Q = 6`, `r_R ≥ 6` and `M(5) ≤ 7`,
  then every compression of `Q` with `p ≥ 1` has size `> ncrk Q`: `(0, ncrk Q)` is the unique minimal compression.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

variable {K : Type*} [Field K]

lemma fpc_six : fpc 6 = 10 := by
  rw [fpc_of_pos (by norm_num), show 6 / 2 = 3 from rfl, fpc_three]

/-- `M(0..6) = 0, 1, 3, 4, 6, 7, 10` as bounds `ncrk ≤ M(crk)` (`M(4) ≤ 6`: Tensor-Rank Paper II; `M(5) ≤ 7`:
`Base5`). -/
lemma ncrk_bounds [Infinite K] (h5 : Base5 K) {p q : Type} [Fintype p] [Fintype q]
    (M : Submodule K (Matrix p q K)) :
    (crk M = 0 → ncrk M = 0) ∧ (crk M ≤ 1 → ncrk M ≤ 1) ∧ (crk M ≤ 2 → ncrk M ≤ 3) ∧
      (crk M ≤ 3 → ncrk M ≤ 4) ∧ (crk M ≤ 4 → ncrk M ≤ 6) ∧ (crk M ≤ 5 → ncrk M ≤ 7) ∧
      (crk M ≤ 6 → ncrk M ≤ 10) := by
  have hf := ncrk_le_fpc M
  refine ⟨ncrk_eq_zero_of_crk_eq_zero, ncrk_le_one_of_crk_le_one M, fun h => ?_, fun h => ?_,
    ncrk_le_six_of_crk_le_four M, fun h => ?_, fun h => ?_⟩
  · have := fpc_mono h
    rw [fpc_two] at this
    omega
  · have := fpc_mono h
    rw [fpc_three] at this
    omega
  · rcases Nat.lt_or_ge (crk M) 5 with h4 | h5'
    · have := ncrk_le_six_of_crk_le_four M (by omega)
      omega
    · exact h5 p q M (by omega)
  · have := fpc_mono h
    rw [fpc_six] at this
    omega

/-- With `M(5) ≤ 7`: every space with `ncrk ≥ 9` has `crk ≥ 6`. -/
lemma six_le_crk_of_ncrk [Infinite K] (h5 : Base5 K) {p q : Type} [Fintype p] [Fintype q]
    (M : Submodule K (Matrix p q K)) (h : 9 ≤ ncrk M) : 6 ≤ crk M := by
  by_contra hc
  have := (ncrk_bounds h5 M).2.2.2.2.2.1 (by omega)
  omega

section Fam

variable [Infinite K] {P : Type*} [AddCommGroup P] [Module K P] {ι m' n' : Type} [Fintype ι]
  [Fintype m'] [Fintype n'] [DecidableEq ι] [DecidableEq m'] [DecidableEq n']

/-- **Lemma 3.1(1)** (universal compression inequality), in pointwise form: for every compression `(U, Y)` of `Q`
and every `X₀`, `r_min + 2 dim Q(X₀)U + r_R ≤ r + dim Y`. -/
theorem univ_comp (pf : P →ₗ[K] Matrix ι ι K) (qf : P →ₗ[K] Matrix ι n' K)
    (rf : P →ₗ[K] Matrix m' ι K) {r N rmin : ℕ} (hι : Fintype.card ι = r)
    (hRQ : ∀ X, rf X * qf X = 0) (hRPQ : ∀ X, rf X * pf X * qf X = 0)
    (hN : ∀ (U : Submodule K (ι ⊕ n' → K)) (Y : Submodule K (ι ⊕ m' → K)),
      (∀ X, ∀ u ∈ U, Matrix.fromBlocks (pf X) (qf X) (rf X) 0 *ᵥ u ∈ Y) →
        r + N ≤ finrank K Y + (Fintype.card (ι ⊕ n') - finrank K U))
    (hmin : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)),
      N ≤ ncrk M → rmin ≤ crk M)
    (U : Submodule K (n' → K)) (Y : Submodule K (ι → K)) (hUY : ∀ X, ∀ u ∈ U, qf X *ᵥ u ∈ Y) (X₀ : P) :
    rmin + 2 * finrank K (U.map (qf X₀).mulVecLin) + crk (LinearMap.range rf) ≤ r + finrank K Y := by
  classical
  obtain ⟨a, b, Mf, hlift, hpt⟩ := residual pf qf rf hι hRQ hRPQ U Y hUY
  have hM : rmin ≤ crk (LinearMap.range Mf) := by
    refine hmin _ _ _ ?_
    obtain ⟨U', Y', hc', hs'⟩ := exists_compression_eq_ncrk (LinearMap.range Mf)
    obtain ⟨U'', Y'', hc'', hs''⟩ := hlift U' Y' hc'
    have := hN U'' Y'' hc''
    omega
  have hkill : ∀ X, finrank K (Y.map (rf X).mulVecLin) + finrank K (U.map (qf X).mulVecLin) ≤
      finrank K Y := by
    intro X
    refine finrank_map_add_le_of_kill (rf X).mulVecLin ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact hUY X u hu
    · rintro _ ⟨u, hu, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hRQ X,
        Matrix.zero_mulVec]
  obtain ⟨EU, hEUr, hEUk⟩ := exists_basisMat U
  obtain ⟨EY, hEYr, hEYk⟩ := exists_basisMat Y
  set q12 : P →ₗ[K] Matrix ι (Fin (finrank K U)) K := mulRightLin EU ∘ₗ qf with hq12
  set r1 : P →ₗ[K] Matrix m' (Fin (finrank K Y)) K := mulRightLin EY ∘ₗ rf with hr1
  have hq12r : ∀ X, (q12 X).rank = finrank K (U.map (qf X).mulVecLin) := fun X =>
    (finrank_map_eq_rank (qf X) EU hEUr).symm
  have hr1r : ∀ X, (r1 X).rank = finrank K (Y.map (rf X).mulVecLin) := fun X =>
    (finrank_map_eq_rank (rf X) EY hEYr).symm
  obtain ⟨Q3, ⟨X₃, rfl⟩, hX₃⟩ := exists_rank_eq_crk (LinearMap.range q12)
  obtain ⟨R0, ⟨X₁, rfl⟩, hX₁⟩ := exists_rank_eq_crk (LinearMap.range rf)
  -- `crk R₁ + crk Q₁₂ ≤ p`
  have hr1c : crk (LinearMap.range r1) + crk (LinearMap.range q12) ≤ finrank K Y := by
    have hb : ∀ X, (r1 X).rank ≤ finrank K Y - crk (LinearMap.range q12) := by
      intro X
      refine rank_le_of_generic r1 q12 X₃ hX₃.ge (fun X hX => ?_) X
      have e := hkill X
      rw [← hr1r X, ← hq12r X] at e
      omega
    have h1 := crk_le_of_forall (L := LinearMap.range r1) (by rintro _ ⟨X, rfl⟩; exact hb X)
    have h2 : crk (LinearMap.range q12) ≤ finrank K Y := by
      rw [← hX₃, hq12r X₃]
      exact Submodule.finrank_mono (by rintro _ ⟨u, hu, rfl⟩; exact hUY X₃ u hu)
    omega
  -- `crk 𝓜 ≤ r − r_R + crk R₁ − crk Q₁₂`
  obtain ⟨X0, h01, h02⟩ := exists_common_generic rf q12 X₁ X₃ hX₁.ge hX₃.ge
  have hb : ∀ X, (Mf X).rank ≤ r + crk (LinearMap.range r1) - crk (LinearMap.range rf) -
      crk (LinearMap.range q12) := by
    intro X
    refine rank_le_of_generic₂ Mf rf q12 X0 h01 h02 (fun X h1 h2 => ?_) X
    have e1 := hpt X
    rw [← hr1r X, ← hq12r X] at e1
    have e2 : (r1 X).rank ≤ crk (LinearMap.range r1) := rank_le_crk ⟨X, rfl⟩
    omega
  have hMc := crk_le_of_forall (L := LinearMap.range Mf) (by rintro _ ⟨X, rfl⟩; exact hb X)
  have hgen : crk (LinearMap.range rf) + crk (LinearMap.range q12) ≤ r + crk (LinearMap.range r1) := by
    have e1 := hpt X0
    rw [← hr1r X0, ← hq12r X0] at e1
    have e2 : (r1 X0).rank ≤ crk (LinearMap.range r1) := rank_le_crk ⟨X0, rfl⟩
    omega
  have h0 : finrank K (U.map (qf X₀).mulVecLin) ≤ crk (LinearMap.range q12) := by
    rw [← hq12r X₀]
    exact rank_le_crk ⟨X₀, rfl⟩
  omega

/-- **Lemma 3.1(1)**, second inequality: `r_min + 2 r_Q + r_R ≤ r + p + 2q`. -/
theorem univ_comp_codim (pf : P →ₗ[K] Matrix ι ι K) (qf : P →ₗ[K] Matrix ι n' K)
    (rf : P →ₗ[K] Matrix m' ι K) {r N rmin : ℕ} (hι : Fintype.card ι = r)
    (hRQ : ∀ X, rf X * qf X = 0) (hRPQ : ∀ X, rf X * pf X * qf X = 0)
    (hN : ∀ (U : Submodule K (ι ⊕ n' → K)) (Y : Submodule K (ι ⊕ m' → K)),
      (∀ X, ∀ u ∈ U, Matrix.fromBlocks (pf X) (qf X) (rf X) 0 *ᵥ u ∈ Y) →
        r + N ≤ finrank K Y + (Fintype.card (ι ⊕ n') - finrank K U))
    (hmin : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)),
      N ≤ ncrk M → rmin ≤ crk M)
    (U : Submodule K (n' → K)) (Y : Submodule K (ι → K)) (hUY : ∀ X, ∀ u ∈ U, qf X *ᵥ u ∈ Y) :
    rmin + 2 * crk (LinearMap.range qf) + crk (LinearMap.range rf) ≤
      r + finrank K Y + 2 * (Fintype.card n' - finrank K U) := by
  obtain ⟨Q0, ⟨X₀, rfl⟩, hX₀⟩ := exists_rank_eq_crk (LinearMap.range qf)
  have h1 := univ_comp pf qf rf hι hRQ hRPQ hN hmin U Y hUY X₀
  have h2 : (qf X₀).rank ≤ finrank K (U.map (qf X₀).mulVecLin) + (Fintype.card n' - finrank K U) := by
    have := finrank_range_le_map_add (qf X₀).mulVecLin U
    rwa [Module.finrank_fintype_fun_eq_card] at this
  omega

end Fam

/-- The blocks of a compression `(U, Y)` of `Q` (the preamble of `PaperIV.rig_col`): `Q₁₂ = Q|_U` in
`Y`-coordinates and `Q₂₁ = Q mod Y` on a complement of `U`. -/
theorem comp_blocks [Infinite K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Q : Submodule K (Matrix m n K)) (U : Submodule K (n → K)) (Y : Submodule K (m → K))
    (hcomp : IsCompression Q U Y) :
    ∃ (c cY : ℕ) (q12 : Q →ₗ[K] Matrix (Fin (finrank K Y)) (Fin (finrank K U)) K)
      (q21 : Q →ₗ[K] Matrix (Fin cY) (Fin c) K),
      c = Fintype.card n - finrank K U ∧
      ncrk Q ≤ ncrk (LinearMap.range q12) + c ∧
      ncrk Q ≤ finrank K Y + ncrk (LinearMap.range q21) ∧
      crk (LinearMap.range q12) + crk (LinearMap.range q21) ≤ crk Q ∧
      dQ Q ≤ finrank K Y + dQ (LinearMap.range q21) ∧
      (∀ X : Q, (q12 X).rank = finrank K (U.map (X : Matrix m n K).mulVecLin)) := by
  classical
  obtain ⟨c, GC, PmC, hcN, hGCk, -, hGCN, hPmC⟩ := exists_compl_mat (le_top : U ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hcN
  have hPmC' : ∀ v, v - GC *ᵥ (PmC *ᵥ v) ∈ U := fun v => hPmC v Submodule.mem_top
  obtain ⟨cY, GY, PmY, -, hGYk, -, hGYN, hPmY⟩ := exists_compl_mat (le_top : Y ≤ ⊤)
  have hPmY' : ∀ w, w - GY *ᵥ (PmY *ᵥ w) ∈ Y := fun w => hPmY w Submodule.mem_top
  have hYkill := pm_kill hGYk hGYN hPmY'
  obtain ⟨EU, hEUr, hEUk⟩ := exists_basisMat U
  obtain ⟨EY, hEYr, hEYk⟩ := exists_basisMat Y
  obtain ⟨LY, hLY⟩ := exists_leftInv_mat hEYk
  have hXU : ∀ X ∈ Q, ∀ c', (X * EU) *ᵥ c' ∈ Y := fun X hX c' => by
    rw [← Matrix.mulVec_mulVec]; exact hcomp X hX _ (hEUr.le ⟨c', rfl⟩)
  have hfacY : ∀ X ∈ Q, EY * (LY * (X * EU)) = X * EU := by
    intro X hX
    have hr : LinearMap.range (X * EU).mulVecLin ≤ LinearMap.range EY.mulVecLin := by
      rw [hEYr]; rintro _ ⟨y, rfl⟩; exact hXU X hX y
    obtain ⟨M', hM'⟩ := exists_mul_eq_of_range_le hr
    rw [← hM', ← Matrix.mul_assoc LY EY M', hLY, Matrix.one_mul]
  set q12 : Q →ₗ[K] Matrix (Fin (finrank K Y)) (Fin (finrank K U)) K :=
    mulLeftLin LY ∘ₗ mulRightLin EU ∘ₗ Q.subtype with hq12
  set q21 : Q →ₗ[K] Matrix (Fin cY) (Fin c) K := mulLeftLin PmY ∘ₗ mulRightLin GC ∘ₗ Q.subtype
    with hq21
  have hq12_apply : ∀ X : Q, q12 X = LY * ((X : Matrix m n K) * EU) := fun X => rfl
  have hq21_apply : ∀ X : Q, q21 X = PmY * ((X : Matrix m n K) * GC) := fun X => rfl
  refine ⟨c, cY, q12, q21, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ncrk Q ≤ ncrk Q₁₂ + q`
    obtain ⟨U', Y', hc', hs'⟩ := exists_compression_eq_ncrk (LinearMap.range q12)
    have hcQ : IsCompression Q (U'.map EU.mulVecLin) (Y'.map EY.mulVecLin) := by
      intro X hX u hu
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hu
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hfacY X hX, ← Matrix.mulVec_mulVec]
      exact Submodule.mem_map_of_mem (hc' _ ⟨⟨X, hX⟩, rfl⟩ u' hu')
    have h1 := ncrk_le_of_compression hcQ
    have h2 := Submodule.finrank_map_le EY.mulVecLin Y'
    have h3 : finrank K ↥(U'.map EU.mulVecLin) = finrank K U' :=
      (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hEUk) U').finrank_eq.symm
    have h4 : finrank K U' ≤ finrank K U := (Submodule.finrank_le U').trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    rw [Fintype.card_fin] at hs'
    omega
  · -- `ncrk Q ≤ p + ncrk Q₂₁`
    obtain ⟨U'', Y'', hc'', hs''⟩ := exists_compression_eq_ncrk (LinearMap.range q21)
    have hcQ : IsCompression Q (U ⊔ U''.map GC.mulVecLin) (Y''.map GY.mulVecLin ⊔ Y) := by
      intro X hX v hv
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨u'', hu'', rfl⟩ := Submodule.mem_map.mp hy
      rw [Matrix.mulVecLin_apply]
      set w := X *ᵥ (GC *ᵥ u'') with hw
      have hPw : PmY *ᵥ w ∈ Y'' := by
        have := hc'' _ ⟨⟨X, hX⟩, rfl⟩ u'' hu''
        rwa [hq21_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
      rw [Matrix.mulVec_add]
      refine Submodule.mem_sup.mpr ⟨GY *ᵥ (PmY *ᵥ w), Submodule.mem_map_of_mem hPw,
        X *ᵥ u + (w - GY *ᵥ (PmY *ᵥ w)), Y.add_mem (hcomp X hX u hu) (hPmY' w), by abel⟩
    have h1 := ncrk_le_of_compression hcQ
    have hinf : U ⊓ U''.map GC.mulVecLin = ⊥ := by
      rw [inf_comm]
      exact eq_bot_iff.mpr (le_trans (inf_le_inf_right U LinearMap.map_le_range) hGCN.le)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq U (U''.map GC.mulVecLin)
    rw [hinf, finrank_bot, add_zero,
      ← (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hGCk) U'').finrank_eq] at h2
    have h3 := Submodule.finrank_add_le_finrank_add_finrank (Y''.map GY.mulVecLin) Y
    have h4 := Submodule.finrank_map_le GY.mulVecLin Y''
    have h5 : finrank K U'' ≤ c := (Submodule.finrank_le U'').trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    rw [Fintype.card_fin] at hs''
    omega
  · -- `crk Q₁₂ + crk Q₂₁ ≤ crk Q`
    obtain ⟨A1, ⟨X1, rfl⟩, hX1⟩ := exists_rank_eq_crk (LinearMap.range q12)
    obtain ⟨A2, ⟨X2, rfl⟩, hX2⟩ := exists_rank_eq_crk (LinearMap.range q21)
    obtain ⟨X0, h01, h02⟩ := exists_common_generic q12 q21 X1 X2 le_rfl le_rfl
    have hblock : (q12 X0).rank + (q21 X0).rank ≤ (X0 : Matrix m n K).rank := by
      have hzero : PmY * ((X0 : Matrix m n K) * EU) = 0 := eq_zero_of_mulVec_eq_zero fun c' => by
        rw [← Matrix.mulVec_mulVec]; exact hYkill _ (hXU _ X0.2 c')
      have hM : Matrix.fromRows LY PmY * (X0 : Matrix m n K) * Matrix.fromCols EU GC =
          Matrix.fromBlocks (q12 X0) (LY * ((X0 : Matrix m n K) * GC)) 0 (q21 X0) := by
        rw [Matrix.mul_assoc, Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols, hq12_apply,
          hq21_apply, hzero]
      have h1 := rank_add_rank_le_block (q12 X0) (LY * ((X0 : Matrix m n K) * GC)) (q21 X0)
      rw [← hM] at h1
      exact h1.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
    have h3 := rank_le_crk X0.2
    omega
  · -- `d_Q ≤ p + d_{Q₂₁}`
    have hle : imgSpan Q ≤ Y ⊔ (imgSpan (LinearMap.range q21)).map GY.mulVecLin := by
      show (⨆ A ∈ Q, LinearMap.range A.mulVecLin) ≤ _
      refine iSup₂_le fun X hX => ?_
      rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply]
      set w := X *ᵥ (GC *ᵥ (PmC *ᵥ x)) with hw
      have hPw : PmY *ᵥ w ∈ imgSpan (LinearMap.range q21) := by
        have := mulVec_mem_imgSpan (L := LinearMap.range q21) (A := q21 ⟨X, hX⟩) ⟨⟨X, hX⟩, rfl⟩
          (PmC *ᵥ x)
        rwa [hq21_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
      have hx : X *ᵥ x = (X *ᵥ (x - GC *ᵥ (PmC *ᵥ x)) + (w - GY *ᵥ (PmY *ᵥ w))) +
          GY *ᵥ (PmY *ᵥ w) := by
        rw [hw, Matrix.mulVec_sub]; abel
      rw [hx]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Y.add_mem (hcomp X hX _ (hPmC' x))
        (hPmY' w))) (Submodule.mem_sup_right (Submodule.mem_map_of_mem hPw))
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_le_finrank_add_finrank Y
      ((imgSpan (LinearMap.range q21)).map GY.mulVecLin)
    have h3 := Submodule.finrank_map_le GY.mulVecLin (imgSpan (LinearMap.range q21))
    unfold dQ
    omega
  · -- `rank Q₁₂(X) = dim X(U)`
    intro X
    rw [hq12_apply, finrank_map_eq_rank (X : Matrix m n K) EU hEUr]
    apply le_antisymm
    · exact Matrix.rank_mul_le_right _ _
    · conv_lhs => rw [← hfacY X X.2]
      exact Matrix.rank_mul_le_right _ _

section Fam2

variable [Infinite K] {P : Type*} [AddCommGroup P] [Module K P] {ι m' n' : Type} [Fintype ι]
  [Fintype m'] [Fintype n'] [DecidableEq ι] [DecidableEq m'] [DecidableEq n']

/-- **Uniqueness of `(0, q)` in the proof of Theorem 1.2(1)**: with `r ≤ 13`, all compressions of size `≥ r + 9`, `ncrk Q ≥ 9`,
`r_Q = 6`, `r_R ≥ 6` and `M(5) ≤ 7`, every compression of `Q` with `p ≥ 1` has size
`> ncrk Q`. -/
theorem uniq_min (pf : P →ₗ[K] Matrix ι ι K) (qf : P →ₗ[K] Matrix ι n' K)
    (rf : P →ₗ[K] Matrix m' ι K) {r : ℕ} (hι : Fintype.card ι = r) (hr : r ≤ 13)
    (hRQ : ∀ X, rf X * qf X = 0) (hRPQ : ∀ X, rf X * pf X * qf X = 0)
    (hN : ∀ (U : Submodule K (ι ⊕ n' → K)) (Y : Submodule K (ι ⊕ m' → K)),
      (∀ X, ∀ u ∈ U, Matrix.fromBlocks (pf X) (qf X) (rf X) 0 *ᵥ u ∈ Y) →
        r + 9 ≤ finrank K Y + (Fintype.card (ι ⊕ n') - finrank K U))
    (h5 : Base5 K) (hQn : 9 ≤ ncrk (LinearMap.range qf)) (hQc : crk (LinearMap.range qf) = 6)
    (hRc : 6 ≤ crk (LinearMap.range rf)) (U : Submodule K (n' → K)) (Y : Submodule K (ι → K)) (hc : IsCompression (LinearMap.range qf) U Y)
    (hp : 1 ≤ finrank K Y) :
    ncrk (LinearMap.range qf) + 1 ≤ finrank K Y + (Fintype.card n' - finrank K U) := by
  classical
  by_contra hlt
  have hge := ncrk_le_of_compression hc
  have hmin : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)),
      9 ≤ ncrk M → 6 ≤ crk M := fun p q _ _ M h => six_le_crk_of_ncrk h5 M h
  have hUY : ∀ X, ∀ u ∈ U, qf X *ᵥ u ∈ Y := fun X u hu => hc _ ⟨X, rfl⟩ u hu
  obtain ⟨c, cY, q12, q21, hcq, h12, h21, hcsum, hdQ, hrk⟩ := comp_blocks (LinearMap.range qf) U Y hc
  -- `s = crk Q₁₂` is attained at some `qf Z`
  obtain ⟨A0, ⟨X0, rfl⟩, hX0⟩ := exists_rank_eq_crk (LinearMap.range q12)
  obtain ⟨Z, hZ⟩ := X0.2
  have hs : finrank K (U.map (qf Z).mulVecLin) = crk (LinearMap.range q12) := by
    rw [← hX0, hrk X0, ← hZ]
  have hu := univ_comp pf qf rf hι hRQ hRPQ hN hmin U Y hUY Z
  rw [hs] at hu
  -- `ncrk Q₁₂ = p`
  have hq12le : ncrk (LinearMap.range q12) ≤ finrank K Y := by
    have := ncrk_le_of_compression (L := LinearMap.range q12) (U := ⊤) (Y := ⊤)
      (fun _ _ _ _ => Submodule.mem_top)
    simpa [finrank_top, Module.finrank_fintype_fun_eq_card] using this
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := ncrk_bounds h5 (LinearMap.range q12)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := ncrk_bounds h5 (LinearMap.range q21)
  obtain ⟨-, -, -, a5⟩ := crk_ge_of_ncrk (LinearMap.range q21)
  -- `d_Q ≥ 11` when `Δ = 1`
  have hdQge : 6 + 2 * 6 + crk (LinearMap.range rf) ≤ r + dQ (LinearMap.range qf) := by
    obtain ⟨Q1, ⟨X1, rfl⟩, hX1⟩ := exists_rank_eq_crk (LinearMap.range qf)
    have h := univ_comp pf qf rf hι hRQ hRPQ hN hmin ⊤ (imgSpan (LinearMap.range qf))
      (fun X u _ => mulVec_mem_imgSpan (L := LinearMap.range qf) (A := qf X) ⟨X, rfl⟩ u) X1
    have e : finrank K ((⊤ : Submodule K (n' → K)).map (qf X1).mulVecLin) = 6 := by
      rw [Submodule.map_top, ← hQc, ← hX1]
      rfl
    rw [e] at h
    exact h
  have hcrk12 : crk (LinearMap.range q12) ≤ 6 := by omega
  rcases (by omega : crk (LinearMap.range q12) = 0 ∨ crk (LinearMap.range q12) = 1 ∨
      crk (LinearMap.range q12) = 2 ∨ 3 ≤ crk (LinearMap.range q12)) with s0 | s1 | s2 | s3
  · have := b0 s0
    omega
  · have := b1 s1.le
    have := c5 (by omega)
    omega
  · have hp3 := b2 s2.le
    have hq21c : crk (LinearMap.range q21) ≤ 4 := by omega
    have hq21n := c4 hq21c
    have hn6 : ncrk (LinearMap.range q21) = 6 := by omega
    have hc4 : crk (LinearMap.range q21) = 4 := le_antisymm hq21c (a5 (by omega))
    have hd6 := (rank4_rigidity (LinearMap.range q21) hc4 hn6).1
    omega
  · rcases (by omega : crk (LinearMap.range q12) = 3 ∨ crk (LinearMap.range q12) = 4 ∨
        crk (LinearMap.range q12) = 5 ∨ crk (LinearMap.range q12) = 6) with t | t | t | t
    · have := b3 t.le
      omega
    · have := b4 t.le
      omega
    · have := b5 t.le
      omega
    · have := b6 t.le
      omega

end Fam2

end PaperVI
