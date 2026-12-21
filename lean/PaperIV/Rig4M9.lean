/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4M9a

/-!
# The core of `M(9) ≤ 14` (Paper IV `main.tex` line 436)

`m9_core` is the contradiction at the heart of the proof of `M(9) ≤ 14`. Take a normalised space with
blocks `Q(X)` (`9 × ·`) and `R(X)` (`· × 9`), `R(X) Q(X) = 0`, where `crk Q = 4`, `ncrk Q > 4`,
`ncrk R ≥ 6`, and `d_Q = 6` (rank-4 rigidity). This is impossible.

The proof follows `main.tex` line 436, but replaces "`R̄` is full `Alt₃` on 3 coordinates of `V_Q`" and
[Tom26c, Lemma 3.2] by rank arguments:
* `V = span{im Q(X)}` has dimension 6, and `R(X)` restricted to `V` has rank `≤ 2` (generically
  `im Q(X) ⊆ ker R(X) ∩ V` has dimension 4; then `rank_le_of_generic`);
* `N = {v ∈ V : R(X) v = 0 ∀ X}` has dimension exactly 3. It is `≤ 3` because `ncrk R ≥ 6`. It is
  `≥ 3` because otherwise `rank2_structure` produces a common kernel vector outside `N`;
* on a complement `C ≅ K³` of `N` in `V`, `T(X) = R(X)|_C` has `crk 2`, so the `C`-component `Q₃(X)` of
  `Q(X)` has rank `≤ 1` (generically `im Q₃(X) ⊆ ker T(X)`, a line). Hence `ncrk Q₃ ≤ 1`
  (`ncrk_le_one_of_crk_le_one`) and `ncrk Q ≤ dim N + 1 = 4`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K]

theorem m9_core [Infinite K] {P : Type*} [AddCommGroup P] [Module K P] {ι m' n' : Type}
    [Fintype ι] [Fintype m'] [Fintype n'] [DecidableEq ι] [DecidableEq m'] [DecidableEq n']
    (hι : Fintype.card ι = 9) (qf : P →ₗ[K] Matrix ι n' K) (rf : P →ₗ[K] Matrix m' ι K)
    (hRQ : ∀ X, rf X * qf X = 0) (hQc : crk (LinearMap.range qf) = 4)
    (hQn : 4 < ncrk (LinearMap.range qf)) (hRn : 6 ≤ ncrk (LinearMap.range rf))
    (hV : dQ (LinearMap.range qf) = 6) : False := by
  classical
  set V := imgSpan (LinearMap.range qf) with hVdef
  have hV6 : finrank K V = 6 := hV
  have hQV : ∀ X, LinearMap.range (qf X).mulVecLin ≤ V := by
    rintro X _ ⟨x, rfl⟩
    exact mulVec_mem_imgSpan (LinearMap.mem_range_self qf X) x
  obtain ⟨A0, ⟨X0, rfl⟩, hX0⟩ := exists_rank_eq_crk (LinearMap.range qf)
  have hX04 : 4 ≤ (qf X0).rank := le_of_eq (by rw [hX0, hQc])
  -- Step 1: `rank (R(X) G) ≤ 2` when `rank Q(X) ≥ 4` and the columns of `G` lie in `V`.
  have step1 : ∀ {c : Type} [Fintype c] [DecidableEq c] (G : Matrix ι c K),
      LinearMap.range G.mulVecLin ≤ V → ∀ X, 4 ≤ (qf X).rank → (rf X * G).rank ≤ 2 := by
    intro c _ _ G hG X hX
    have := rank_mul_add_rank_le (hRQ X) (hQV X) hG
    omega
  -- Step 2: the common kernel `N` of `R` inside `V` has dimension `≤ 3`.
  set N9 : Submodule K (ι → K) := V ⊓ ⨅ X, LinearMap.ker (rf X).mulVecLin with hN9
  have hN9V : N9 ≤ V := inf_le_left
  have hN9k : ∀ X, ∀ n ∈ N9, rf X *ᵥ n = 0 := by
    intro X n hn
    have := (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp hn).2 X
    simpa using this
  have hN9le : finrank K N9 ≤ 3 := by
    have hc : IsCompression (LinearMap.range rf) N9 ⊥ := by
      rintro A ⟨X, rfl⟩ u hu
      rw [hN9k X u hu]
      exact Submodule.zero_mem _
    have := ncrk_le_of_compression hc
    rw [finrank_bot, zero_add, hι] at this
    omega
  -- Step 3: a complement `C` of `N` in `V`, and `T(X) = R(X) G`.
  obtain ⟨c, G, Pm, hcN, hGk, hGV, hGN, hPm⟩ := exists_compl_mat hN9V
  rw [hV6] at hcN
  set rfG : P →ₗ[K] Matrix m' (Fin c) K := mulRightLin G ∘ₗ rf with hrfG
  have hrfG_apply : ∀ X, rfG X = rf X * G := fun X => rfl
  have hlift := ncrk_lift rf G hGk N9 hN9k hGN
  rw [hι, ← hrfG] at hlift
  have hTn : 3 ≤ ncrk (LinearMap.range rfG) := by omega
  have hTc : crk (LinearMap.range rfG) ≤ 2 := by
    apply crk_le_of_forall
    rintro _ ⟨X, rfl⟩
    exact rank_le_of_generic rfG qf X0 hX04
      (fun X hX => by rw [hrfG_apply]; exact step1 G hGV X hX) X
  -- `dim N ≥ 3`, so `dim C = 3`.
  have hN9ge : 3 ≤ finrank K N9 := by
    by_contra hlt
    have hc4 : 4 ≤ c := by omega
    obtain ⟨-, hz, -⟩ := rank2_structure (LinearMap.range rfG) hTc (by omega)
    obtain ⟨z, hz0, hzk⟩ := hz (by rw [Fintype.card_fin]; exact hc4)
    apply hz0
    have hGzN : G *ᵥ z ∈ N9 := by
      refine Submodule.mem_inf.mpr ⟨hGV ⟨z, rfl⟩, (Submodule.mem_iInf _).mpr fun X => ?_⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hrfG_apply]
      exact hzk _ ⟨X, rfl⟩
    have hGz0 : G *ᵥ z ∈ LinearMap.range G.mulVecLin ⊓ N9 := ⟨⟨z, rfl⟩, hGzN⟩
    rw [hGN, Submodule.mem_bot] at hGz0
    have : z ∈ LinearMap.ker G.mulVecLin := hGz0
    rw [hGk, Submodule.mem_bot] at this
    exact this
  have hc3 : c = 3 := by omega
  -- `crk T = 2`.
  have hT2 : 2 ≤ crk (LinearMap.range rfG) := by
    by_contra hlt
    have := ncrk_le_one_of_crk_le_one (LinearMap.range rfG) (by omega)
    omega
  obtain ⟨T0, ⟨Y0, rfl⟩, hY0⟩ := exists_rank_eq_crk (LinearMap.range rfG)
  have hY02 : 2 ≤ (rfG Y0).rank := by rw [hY0]; exact hT2
  -- Step 5: `Q₃(X) = Pm Q(X)` satisfies `T(X) Q₃(X) = 0`.
  set q3 : P →ₗ[K] Matrix (Fin c) n' K := mulLeftLin Pm ∘ₗ qf with hq3
  have hq3_apply : ∀ X, q3 X = Pm * qf X := fun X => rfl
  have hcol : ∀ X x, rf X *ᵥ (G *ᵥ (Pm *ᵥ (qf X *ᵥ x))) = rf X *ᵥ (qf X *ᵥ x) := by
    intro X x
    have hw : qf X *ᵥ x ∈ V := hQV X ⟨x, rfl⟩
    have h0 := hN9k X _ (hPm _ hw)
    rw [Matrix.mulVec_sub, sub_eq_zero] at h0
    exact h0.symm
  have hT3 : ∀ X, rfG X * q3 X = 0 := by
    intro X
    refine eq_zero_of_mulVec_eq_zero fun x => ?_
    rw [hrfG_apply, hq3_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hcol, Matrix.mulVec_mulVec, hRQ, Matrix.zero_mulVec]
  -- Step 6: `rank Q₃(X) ≤ 1` for all `X`, so `ncrk Q₃ ≤ 1`.
  have hq3r : ∀ X, (q3 X).rank ≤ 1 := by
    intro X
    refine rank_le_of_generic q3 rfG Y0 hY02 (fun X hX => ?_) X
    have := rank_add_rank_le_of_mul_eq_zero (hT3 X)
    rw [Fintype.card_fin] at this
    omega
  have hq3n : ncrk (LinearMap.range q3) ≤ 1 := by
    refine ncrk_le_one_of_crk_le_one _ (crk_le_of_forall ?_)
    rintro _ ⟨X, rfl⟩
    exact hq3r X
  obtain ⟨U, Y3, hc3', hsize3⟩ := exists_compression_eq_ncrk (LinearMap.range q3)
  -- Lift to a compression of `Q` of size `≤ 4`.
  have hcQ : IsCompression (LinearMap.range qf) U (Y3.map G.mulVecLin ⊔ N9) := by
    rintro A ⟨X, rfl⟩ u hu
    have hw : qf X *ᵥ u ∈ V := hQV X ⟨u, rfl⟩
    have hY : Pm *ᵥ (qf X *ᵥ u) ∈ Y3 := by
      have := hc3' _ ⟨X, rfl⟩ u hu
      rwa [hq3_apply, ← Matrix.mulVec_mulVec] at this
    refine Submodule.mem_sup.mpr ⟨G *ᵥ (Pm *ᵥ (qf X *ᵥ u)), Submodule.mem_map_of_mem hY,
      qf X *ᵥ u - G *ᵥ (Pm *ᵥ (qf X *ᵥ u)), hPm _ hw, by abel⟩
  have hQle := ncrk_le_of_compression hcQ
  have hsup := Submodule.finrank_add_le_finrank_add_finrank (Y3.map G.mulVecLin) N9
  have hmap := Submodule.finrank_map_le G.mulVecLin Y3
  omega

end PaperIV
