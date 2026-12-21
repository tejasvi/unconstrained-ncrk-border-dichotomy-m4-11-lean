/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.Residual

/-!
# Theorem 1.1(2): the facts about `Q` (Paper VI source note, lines 60–80)

Setting: a normalised space with identity block of size `11`, all compressions of size `≥ 18`, `crk Q = 5`,
`ncrk Q = 7` (from `M(5) ≤ 7`) and `ncrk R ≥ 7`. Then (`qfacts`):
* (i) `d_Q ≥ r_R + 4` (the residual inequality at `(d_Q, 0)`, note line 66);
* (ii) `Q` has no `(6, 1)`-compression (note line 67);
* (iii) `Q` has no `(3, 4)`-compression. The residual inequality (note line 68) forces `r_R = 5`, `crk Q₁₂ = 2` and
  `crk R₁ = 1` (note lines 68, 72, 75). Then a minimal compression of `R₁` has size `1`:
  - `(0, 1)`: `R` kills a plane `Y₂ ⊆ Y`; generically `ker R₁(X)` is exactly that plane, so `Q(X)U ⊆ Y₂`, a
    compression of `Q` of size `6 < 7`;
  - `(1, 0)`: `R(X) Y ⊆ ℓ` for a line `ℓ`. `R̄ = R mod ℓ` has `ncrk ≥ 6` and `crk ≤ 4`, so rank-4 rigidity gives
    `d^row(R̄) = 6`: `R̄` kills a 5-dimensional `K₅`. Then `Q̃ = Q mod K₅` has `crk ≤ 2` and `ncrk ∈ {2, 3}`. If
    `ncrk Q̃ = 3`, `dQ_le_three` gives `d_Q ≤ 8 < 9`. If `ncrk Q̃ = 2`, its minimal compression lifts to a
    size-7 compression of `Q` with `p ≥ 5`, which `SpanShapes` and (i), (ii) exclude.
  This replaces the source's use of the `Alt₃` normal form and Paper III Lemma 3.2 (note lines 75, 77) and its
  case analysis at note line 78–80.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

variable {K : Type*} [Field K]

section Fam

variable [Infinite K] {P : Type*} [AddCommGroup P] [Module K P] {ι m' n' : Type} [Fintype ι]
  [Fintype m'] [Fintype n'] [DecidableEq ι] [DecidableEq m'] [DecidableEq n']

/-- **The facts about `Q`** in the proof of `M(11) ≤ 17` (note lines 62–80), for abstract block families. -/
theorem qfacts (pf : P →ₗ[K] Matrix ι ι K) (qf : P →ₗ[K] Matrix ι n' K)
    (rf : P →ₗ[K] Matrix m' ι K) (hι : Fintype.card ι = 11)
    (hRQ : ∀ X, rf X * qf X = 0) (hRPQ : ∀ X, rf X * pf X * qf X = 0)
    (hN : ∀ (U : Submodule K (ι ⊕ n' → K)) (Y : Submodule K (ι ⊕ m' → K)),
      (∀ X, ∀ u ∈ U, Matrix.fromBlocks (pf X) (qf X) (rf X) 0 *ᵥ u ∈ Y) →
        18 ≤ finrank K Y + (Fintype.card (ι ⊕ n') - finrank K U))
    (hQc : crk (LinearMap.range qf) = 5) (hQn : ncrk (LinearMap.range qf) = 7)
    (hRn : 7 ≤ ncrk (LinearMap.range rf)) :
    crk (LinearMap.range rf) + 4 ≤ dQ (LinearMap.range qf) ∧ ¬ HasComp (LinearMap.range qf) 6 1 ∧
      ¬ HasComp (LinearMap.range qf) 3 4 := by
  classical
  have hR5 : 5 ≤ crk (LinearMap.range rf) := five_le_crk_of_ncrk _ hRn
  -- the residual family has `crk ≥ 5`
  have key : ∀ (U : Submodule K (n' → K)) (Y : Submodule K (ι → K)), (∀ X, ∀ u ∈ U, qf X *ᵥ u ∈ Y) →
      ∃ (a b : ℕ) (Mf : P →ₗ[K] Matrix (Fin a ⊕ m') (Fin (finrank K Y) ⊕ Fin b) K),
        5 ≤ crk (LinearMap.range Mf) ∧
        ∀ X, (Mf X).rank + (rf X).rank + finrank K (U.map (qf X).mulVecLin) ≤
          11 + finrank K (Y.map (rf X).mulVecLin) := by
    intro U Y hUY
    obtain ⟨a, b, Mf, hlift, hpt⟩ := residual pf qf rf hι hRQ hRPQ U Y hUY
    refine ⟨a, b, Mf, five_le_crk_of_ncrk _ ?_, hpt⟩
    obtain ⟨U', Y', hc', hs'⟩ := exists_compression_eq_ncrk (LinearMap.range Mf)
    obtain ⟨U'', Y'', hc'', hs''⟩ := hlift U' Y' hc'
    have := hN U'' Y'' hc''
    omega
  -- `R` kills `Q(X) U ⊆ Y`
  have hkill : ∀ (U : Submodule K (n' → K)) (Y : Submodule K (ι → K)), (∀ X, ∀ u ∈ U, qf X *ᵥ u ∈ Y) →
      ∀ X, finrank K (Y.map (rf X).mulVecLin) + finrank K (U.map (qf X).mulVecLin) ≤
        finrank K Y := by
    intro U Y hUY X
    refine finrank_map_add_le_of_kill (rf X).mulVecLin ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact hUY X u hu
    · rintro _ ⟨u, hu, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hRQ X,
        Matrix.zero_mulVec]
  have hcodim : ∀ (U : Submodule K (n' → K)) X,
      (qf X).rank ≤ finrank K (U.map (qf X).mulVecLin) + (Fintype.card n' - finrank K U) := by
    intro U X
    have := finrank_range_le_map_add (qf X).mulVecLin U
    rwa [Module.finrank_fintype_fun_eq_card] at this
  obtain ⟨Q0, ⟨X₂, rfl⟩, hX₂⟩ := exists_rank_eq_crk (LinearMap.range qf)
  obtain ⟨R0, ⟨X₁, rfl⟩, hX₁⟩ := exists_rank_eq_crk (LinearMap.range rf)
  -- the generic bound `r_R + 4 ≤ p + 2 q`
  have gen : ∀ (U : Submodule K (n' → K)) (Y : Submodule K (ι → K)), (∀ X, ∀ u ∈ U, qf X *ᵥ u ∈ Y) →
      crk (LinearMap.range rf) + 4 ≤ finrank K Y + 2 * (Fintype.card n' - finrank K U) := by
    intro U Y hUY
    obtain ⟨a, b, Mf, hM5, hpt⟩ := key U Y hUY
    obtain ⟨X0, h01, h02⟩ := exists_common_generic rf qf X₁ X₂ hX₁.ge hX₂.ge
    have hb : ∀ X, (Mf X).rank ≤ 11 + finrank K Y + 2 * (Fintype.card n' - finrank K U) -
        crk (LinearMap.range rf) - 10 := by
      intro X
      refine rank_le_of_generic₂ Mf rf qf X0 h01 h02 (fun X h1 h2 => ?_) X
      have e1 := hpt X
      have e2 := hkill U Y hUY X
      have e3 := hcodim U X
      omega
    have := crk_le_of_forall (L := LinearMap.range Mf) (by rintro _ ⟨X, rfl⟩; exact hb X)
    omega
  -- (i) `d_Q ≥ r_R + 4`
  have hi : crk (LinearMap.range rf) + 4 ≤ dQ (LinearMap.range qf) := by
    have := gen ⊤ (imgSpan (LinearMap.range qf)) (fun X u _ => mulVec_mem_imgSpan (L := LinearMap.range qf) (A := qf X) ⟨X, rfl⟩ u)
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Nat.sub_self, mul_zero, add_zero] at this
    exact this
  -- (ii) no `(6, 1)`-compression
  have hii : ¬ HasComp (LinearMap.range qf) 6 1 := by
    rintro ⟨U, Y, hc, hp, hq⟩
    have := gen U Y (fun X u hu => hc _ ⟨X, rfl⟩ u hu)
    omega
  refine ⟨hi, hii, ?_⟩
  -- (iii) no `(3, 4)`-compression
  rintro ⟨U, Y, hc, hp, hq⟩
  have hUY : ∀ X, ∀ u ∈ U, qf X *ᵥ u ∈ Y := fun X u hu => hc _ ⟨X, rfl⟩ u hu
  obtain ⟨EU, hEUr, hEUk⟩ := exists_basisMat U
  obtain ⟨EY, hEYr, hEYk⟩ := exists_basisMat Y
  set q12 : P →ₗ[K] Matrix ι (Fin (finrank K U)) K := mulRightLin EU ∘ₗ qf with hq12
  set r1 : P →ₗ[K] Matrix m' (Fin (finrank K Y)) K := mulRightLin EY ∘ₗ rf with hr1
  have hq12r : ∀ X, (q12 X).rank = finrank K (U.map (qf X).mulVecLin) := fun X =>
    (finrank_map_eq_rank (qf X) EU hEUr).symm
  have hr1r : ∀ X, (r1 X).rank = finrank K (Y.map (rf X).mulVecLin) := fun X =>
    (finrank_map_eq_rank (rf X) EY hEYr).symm
  -- `ncrk Q₁₂ ≥ 3`, so `s = crk Q₁₂ ∈ {2, 3}`
  have hq12n : 3 ≤ ncrk (LinearMap.range q12) := by
    have : ncrk (LinearMap.range qf) ≤ (Fintype.card n' - finrank K U) +
        ncrk (LinearMap.range q12) := ncrk_le_colRestrict qf EU hEUk
    omega
  have hs2 : 2 ≤ crk (LinearMap.range q12) := (crk_ge_of_ncrk _).2.1 (by omega)
  obtain ⟨Q3, ⟨X₃, rfl⟩, hX₃⟩ := exists_rank_eq_crk (LinearMap.range q12)
  -- `crk R₁ + s ≤ 3`
  have hr1c : crk (LinearMap.range r1) + crk (LinearMap.range q12) ≤ 3 := by
    have hb : ∀ X, (r1 X).rank ≤ 3 - crk (LinearMap.range q12) := by
      intro X
      refine rank_le_of_generic r1 q12 X₃ hX₃.ge (fun X hX => ?_) X
      have e := hkill U Y hUY X
      rw [← hr1r X, ← hq12r X] at e
      omega
    have h1 := crk_le_of_forall (L := LinearMap.range r1) (by rintro _ ⟨X, rfl⟩; exact hb X)
    have h2 : crk (LinearMap.range q12) ≤ 3 := by
      rw [← hX₃, hq12r X₃, ← hp]
      exact Submodule.finrank_mono (by rintro _ ⟨u, hu, rfl⟩; exact hUY X₃ u hu)
    omega
  -- the residual inequality: `5 ≤ 11 − r_R + crk R₁ − s`
  obtain ⟨a, b, Mf, hM5, hpt⟩ := key U Y hUY
  obtain ⟨X0, h01, h02⟩ := exists_common_generic rf q12 X₁ X₃ hX₁.ge hX₃.ge
  have hb : ∀ X, (Mf X).rank ≤ 11 + crk (LinearMap.range r1) - crk (LinearMap.range rf) -
      crk (LinearMap.range q12) := by
    intro X
    refine rank_le_of_generic₂ Mf rf q12 X0 h01 h02 (fun X h1 h2 => ?_) X
    have e1 := hpt X
    rw [← hr1r X, ← hq12r X] at e1
    have e2 : (r1 X).rank ≤ crk (LinearMap.range r1) := rank_le_crk ⟨X, rfl⟩
    omega
  have hMc := crk_le_of_forall (L := LinearMap.range Mf) (by rintro _ ⟨X, rfl⟩; exact hb X)
  have hc1 : crk (LinearMap.range r1) = 1 := by omega
  have hRc5 : crk (LinearMap.range rf) = 5 := by omega
  -- a minimal compression of `R₁` has size `1`
  have hr1n : ncrk (LinearMap.range r1) ≤ 1 := ncrk_le_one_of_crk_le_one _ hc1.le
  obtain ⟨U1, Y1, hcr1, hs1⟩ := exists_compression_eq_ncrk (LinearMap.range r1)
  rw [Fintype.card_fin] at hs1
  obtain ⟨R4, ⟨X₄, rfl⟩, hX₄⟩ := exists_rank_eq_crk (LinearMap.range r1)
  have hX₄' : 1 ≤ (r1 X₄).rank := by rw [hX₄, hc1]
  rcases Nat.eq_zero_or_pos (finrank K Y1) with hY0 | hYpos
  · -- `(0, 1)`: `R` kills a plane `Y₂ ⊆ Y`
    have hY1 : Y1 = ⊥ := Submodule.finrank_eq_zero.mp hY0
    have hk1 : ∀ X, ∀ z ∈ U1, r1 X *ᵥ z = 0 := fun X z hz => by
      have := hcr1 _ ⟨X, rfl⟩ z hz
      rwa [hY1, Submodule.mem_bot] at this
    have hU1ge : 2 ≤ finrank K U1 := by omega
    -- generically `ker R₁(X) = U₁`
    have hker : ∀ X, 1 ≤ (r1 X).rank → ∀ a, r1 X *ᵥ a = 0 → a ∈ U1 := by
      intro X hX a ha
      have hle : U1 ≤ LinearMap.ker (r1 X).mulVecLin := fun z hz =>
        LinearMap.mem_ker.mpr (hk1 X z hz)
      have h1 := LinearMap.finrank_range_add_finrank_ker (r1 X).mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
      have h2 : (r1 X).rank = finrank K (LinearMap.range (r1 X).mulVecLin) := rfl
      have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
      have hmem : a ∈ LinearMap.ker (r1 X).mulVecLin := LinearMap.mem_ker.mpr ha
      rwa [← heq] at hmem
    set Y2 := U1.map EY.mulVecLin with hY2
    have hY2le : finrank K Y2 ≤ 2 := by
      have hfY2 : finrank K Y2 = finrank K U1 :=
        ((Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hEYk) U1).finrank_eq).symm
      have hle : U1 ≤ LinearMap.ker (r1 X₄).mulVecLin := fun z hz =>
        LinearMap.mem_ker.mpr (hk1 X₄ z hz)
      have h1 := LinearMap.finrank_range_add_finrank_ker (r1 X₄).mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
      have h2 : (r1 X₄).rank = finrank K (LinearMap.range (r1 X₄).mulVecLin) := rfl
      have h3 := Submodule.finrank_mono hle
      omega
    obtain ⟨c2, G2, Pm2, -, hG2k, -, hG2N, hPm2⟩ := exists_compl_mat (le_top : Y2 ≤ ⊤)
    have hPm2' : ∀ v, v - G2 *ᵥ (Pm2 *ᵥ v) ∈ Y2 := fun v => hPm2 v Submodule.mem_top
    have hY2kill := pm_kill hG2k hG2N hPm2'
    -- `Q(X) U ⊆ Y₂` generically, hence always
    have hPQ : ∀ X, Pm2 * (qf X * EU) = 0 := by
      intro X
      have hr : ((mulLeftLin Pm2 ∘ₗ q12) X).rank ≤ 0 := by
        refine rank_le_of_generic (mulLeftLin Pm2 ∘ₗ q12) r1 X₄ hX₄' (fun X hX => ?_) X
        have h0 : Pm2 * (qf X * EU) = 0 := by
          refine eq_zero_of_mulVec_eq_zero fun e => ?_
          rw [← Matrix.mulVec_mulVec]
          apply hY2kill
          have hv : (qf X * EU) *ᵥ e ∈ Y := by
            rw [← Matrix.mulVec_mulVec]
            exact hUY X _ (hEUr.le ⟨e, rfl⟩)
          obtain ⟨a, ha⟩ := hEYr.ge hv
          rw [Matrix.mulVecLin_apply] at ha
          rw [← ha]
          refine Submodule.mem_map_of_mem (hker X hX a ?_)
          show (rf X * EY) *ᵥ a = 0
          rw [← Matrix.mulVec_mulVec, ha, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRQ X,
            Matrix.zero_mul, Matrix.zero_mulVec]
        show (Pm2 * (qf X * EU)).rank ≤ 0
        rw [h0, Matrix.rank_zero]
      exact eq_zero_of_rank_eq_zero (Nat.le_zero.mp hr)
    have hcQ : IsCompression (LinearMap.range qf) U Y2 := by
      rintro _ ⟨X, rfl⟩ u hu
      obtain ⟨e, rfl⟩ := hEUr.ge hu
      have hP0 : Pm2 *ᵥ (qf X *ᵥ (EU *ᵥ e)) = 0 := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hPQ X, Matrix.zero_mulVec]
      have h1 := hPm2' (qf X *ᵥ (EU *ᵥ e))
      rw [hP0, Matrix.mulVec_zero, sub_zero] at h1
      exact h1
    have := ncrk_le_of_compression hcQ
    omega
  · -- `(1, 0)`: `R(X) Y` lies in a line `ℓ = Y₁`
    have hU1 : U1 = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have := Submodule.finrank_le U1
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
      omega)
    have hY1one : finrank K Y1 = 1 := by omega
    have hRY : ∀ X, ∀ y ∈ Y, rf X *ᵥ y ∈ Y1 := by
      intro X y hy
      obtain ⟨a, rfl⟩ := hEYr.ge hy
      have := hcr1 _ ⟨X, rfl⟩ a (by rw [hU1]; exact Submodule.mem_top)
      rw [show r1 X = rf X * EY from rfl, ← Matrix.mulVec_mulVec] at this
      exact this
    obtain ⟨cL, Gl, PmL, -, hGlk, -, hGlN, hPmL⟩ := exists_compl_mat (le_top : Y1 ≤ ⊤)
    have hPmL' : ∀ w, w - Gl *ᵥ (PmL *ᵥ w) ∈ Y1 := fun w => hPmL w Submodule.mem_top
    have hLkill := pm_kill hGlk hGlN hPmL'
    set rb : P →ₗ[K] Matrix (Fin cL) ι K := mulLeftLin PmL ∘ₗ rf with hrb
    have hrbn : 6 ≤ ncrk (LinearMap.range rb) := by
      have : ncrk (LinearMap.range rf) ≤ finrank K Y1 + ncrk (LinearMap.range rb) :=
        rowQuot_ncrk rf Y1 Gl PmL hPmL'
      omega
    -- `crk R̄ ≤ 4`: generically `R̄(X)` kills a vector `R(X)` does not
    have hrbc : crk (LinearMap.range rb) ≤ 4 := by
      have hb : ∀ X, (rb X).rank ≤ 4 := by
        intro X
        refine rank_le_of_generic rb r1 X₄ hX₄' (fun X hX => ?_) X
        obtain ⟨a, ha⟩ : ∃ a, r1 X *ᵥ a ≠ 0 := by
          by_contra h
          push Not at h
          have h0 : r1 X = 0 := eq_zero_of_mulVec_eq_zero h
          rw [h0, Matrix.rank_zero] at hX
          omega
        have hy : rf X *ᵥ (EY *ᵥ a) ≠ 0 := by
          rw [Matrix.mulVec_mulVec]
          exact ha
        have hlt : LinearMap.ker (rf X).mulVecLin < LinearMap.ker (rb X).mulVecLin := by
          refine lt_of_le_of_ne (fun v hv => ?_) (fun heq => hy ?_)
          · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
            rw [show rb X = PmL * rf X from rfl, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
          · have hmem : EY *ᵥ a ∈ LinearMap.ker (rb X).mulVecLin := by
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, show rb X = PmL * rf X from rfl,
                ← Matrix.mulVec_mulVec]
              exact hLkill _ (hRY X _ (hEYr.le ⟨a, rfl⟩))
            rw [← heq, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
            exact hmem
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := LinearMap.finrank_range_add_finrank_ker (rf X).mulVecLin
        have h3 := LinearMap.finrank_range_add_finrank_ker (rb X).mulVecLin
        have h4 : (rf X).rank ≤ crk (LinearMap.range rf) := rank_le_crk ⟨X, rfl⟩
        have h5 : (rf X).rank = finrank K (LinearMap.range (rf X).mulVecLin) := rfl
        have h6 : (rb X).rank = finrank K (LinearMap.range (rb X).mulVecLin) := rfl
        omega
      exact crk_le_of_forall (by rintro _ ⟨X, rfl⟩; exact hb X)
    have hrbn6 : ncrk (LinearMap.range rb) = 6 :=
      le_antisymm (ncrk_le_six_of_crk_le_four _ hrbc) hrbn
    have hrbc4 : crk (LinearMap.range rb) = 4 :=
      le_antisymm hrbc ((crk_ge_of_ncrk _).2.2.2 (by omega))
    -- rank-4 rigidity: `R̄` kills a 5-dimensional `K₅`
    have hdr := (rank4_rigidity (LinearMap.range rb) hrbc4 hrbn6).2
    obtain ⟨K5, hK5, hK5k⟩ := exists_common_kernel rb
    rw [hdr, hι] at hK5
    obtain ⟨cK, GK, PmK, hcK, hGKk, -, hGKN, hPmK⟩ := exists_compl_mat (le_top : K5 ≤ ⊤)
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, hι] at hcK
    have hPmK' : ∀ v, v - GK *ᵥ (PmK *ᵥ v) ∈ K5 := fun v => hPmK v Submodule.mem_top
    have hrbfac : ∀ X, rb X = rb X * GK * PmK := fun X => eq_mul_mul_of_ker hPmK' (hK5k X)
    set qt : P →ₗ[K] Matrix (Fin cK) n' K := mulLeftLin PmK ∘ₗ qf with hqt
    obtain ⟨R5, ⟨X₅, rfl⟩, hX₅⟩ := exists_rank_eq_crk (LinearMap.range rb)
    -- `Q̃ = Q mod K₅` has `crk ≤ 2`
    have hqtc : crk (LinearMap.range qt) ≤ 2 := by
      have hb : ∀ X, (qt X).rank ≤ 2 := by
        intro X
        refine rank_le_of_generic qt rb X₅ hX₅.ge (fun X hX => ?_) X
        have h0 : (rb X * GK) * (PmK * qf X) = 0 := by
          rw [← Matrix.mul_assoc, ← hrbfac X, show rb X = PmL * rf X from rfl, Matrix.mul_assoc,
            hRQ X, Matrix.mul_zero]
        have h1 := rank_add_rank_le_of_mul_eq_zero h0
        rw [Fintype.card_fin] at h1
        have h2 : (rb X).rank ≤ (rb X * GK).rank := by
          conv_lhs => rw [hrbfac X]
          exact Matrix.rank_mul_le_left _ _
        show (PmK * qf X).rank ≤ 2
        omega
      exact crk_le_of_forall (by rintro _ ⟨X, rfl⟩; exact hb X)
    have hqtn : 2 ≤ ncrk (LinearMap.range qt) := by
      have : ncrk (LinearMap.range qf) ≤ finrank K K5 + ncrk (LinearMap.range qt) :=
        rowQuot_ncrk qf K5 GK PmK hPmK'
      omega
    have hqt3 : ncrk (LinearMap.range qt) ≤ 3 := by
      have h1 := ncrk_le_fpc (LinearMap.range qt)
      have h2 : fpc (crk (LinearMap.range qt)) ≤ fpc 2 := fpc_mono hqtc
      rw [fpc_two] at h2
      omega
    rcases (by omega : ncrk (LinearMap.range qt) = 2 ∨ 3 ≤ ncrk (LinearMap.range qt)) with h2 | h3
    · -- a size-7 compression of `Q` with `p ≥ 5`
      obtain ⟨U', Y', hc', hs'⟩ := exists_compression_eq_ncrk (LinearMap.range qt)
      obtain ⟨hcomp, hle1, hle2⟩ := rowQuot_comp qf K5 GK PmK hPmK' U' Y' hc'
      have hge := ncrk_le_of_compression hcomp
      have hsh := spanShapes_holds (K := K) ι n' (LinearMap.range qf) hQc hQn
        (finrank K ↥(Y'.map GK.mulVecLin ⊔ K5)) (Fintype.card n' - finrank K U') (by omega)
        ⟨U', _, hcomp, rfl, rfl⟩
      rcases hsh with ⟨hp0, -⟩ | ⟨hp6, hq1⟩ | ⟨hp3, -⟩ | hd7
      · omega
      · exact hii ⟨U', _, hcomp, hp6, hq1⟩
      · omega
      · omega
    · -- `d_Q ≤ 5 + 3 = 8`
      have hd3 := dQ_le_three (LinearMap.range qt) hqtc h3
      have hdq : dQ (LinearMap.range qf) ≤ finrank K K5 + dQ (LinearMap.range qt) :=
        rowQuot_dQ qf K5 GK PmK hPmK'
      omega

end Fam

section Normal

variable [Infinite K] {r : ℕ} {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m']
  [DecidableEq n']

omit [Infinite K] [Fintype m'] [DecidableEq m'] [DecidableEq n'] in
/-- Compressions of the block form of a normalised space are compressions of the space. -/
lemma isCompression_of_blocks {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)}
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) (U : Submodule K (Fin r ⊕ n' → K))
    (Y : Submodule K (Fin r ⊕ m' → K))
    (hUY : ∀ X : L, ∀ u ∈ U, Matrix.fromBlocks ((PaperIV.blkP ∘ₗ L.subtype) X) ((blkQ ∘ₗ L.subtype) X)
      ((blkR ∘ₗ L.subtype) X) 0 *ᵥ u ∈ Y) : IsCompression L U Y := by
  intro B hB u hu
  have := hUY ⟨B, hB⟩ u hu
  have hB' : Matrix.fromBlocks (PaperIV.blkP B) (blkQ B) (blkR B) 0 = B := by
    rw [← hS B hB]; exact Matrix.fromBlocks_toBlocks B
  simpa [hB'] using this

/-- **The facts about `Q`**, for a normalised space (`r = 11`, `ncrk ≥ 18`, `crk Q = 5`, `ncrk Q = 7`). -/
theorem m11_qfacts (hr : r = 11) {L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)}
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L ≤ r) (hn : 18 ≤ ncrk L)
    (hQc : crk (L.map blkQ) = 5) (hQn : ncrk (L.map blkQ) = 7) :
    crk (L.map blkR) + 4 ≤ dQ (L.map blkQ) ∧ ¬ HasComp (L.map blkQ) 6 1 ∧
      ¬ HasComp (L.map blkQ) 3 4 := by
  classical
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (block_core hA hcrk hB).1
  have hRn : 7 ≤ ncrk (L.map blkR) := by
    have := ncrk_le_add_ncrk_blkR hS
    omega
  have key := qfacts (PaperIV.blkP ∘ₗ L.subtype) (blkQ ∘ₗ L.subtype) (blkR ∘ₗ L.subtype)
    (by rw [Fintype.card_fin, hr]) (fun X => (block_core hA hcrk X.2).2)
    (fun X => block_core_RPQ hA hcrk X.2)
    (fun U Y hUY => hn.trans (ncrk_le_of_compression (isCompression_of_blocks hS U Y hUY)))
    (by rw [range_blk_comp]; exact hQc) (by rw [range_blk_comp]; exact hQn)
    (by rw [range_blk_comp]; exact hRn)
  simp only [range_blk_comp] at key
  exact key

end Normal

end PaperVI
