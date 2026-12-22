/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.MasterAbs

/-!
# The quotient block of a compression

For a compression `(U, Y)` of `Q`, fix a complement basis `G_C` of `U` (columns) and a projection `Pm_Y` with
kernel containing `Y` (rows). The quotient block is `q₂₁(X) = Pm_Y X G_C`. `quot_block` provides:
* **lifting**: a compression `(U₂, Y₂)` of `q₂₁` gives the compression `(U + G_C U₂, Y + G_Y Y₂)` of `Q`, whose
  dimensions are the sums. For every member, `dim X(U) + dim q₂₁(X)(U₂) ≤ dim X(U + G_C U₂)`.
* `ncrk Q ≤ dim Y + ncrk q₂₁`;
* pointwise, `dim X(U) + rank q₂₁(X) ≤ rank X`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

variable {K : Type*} [Field K]

/-- `dim S ≥ dim T + dim π(S)` when `T ≤ S` and `π` kills `T`. -/
lemma finrank_ge_of_kill {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (π : V →ₗ[K] W) (S T : Submodule K V) (hTS : T ≤ S)
    (hT : ∀ v ∈ T, π v = 0) : finrank K T + finrank K (S.map π) ≤ finrank K S := by
  set g := π ∘ₗ S.subtype with hg
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 : LinearMap.range g = S.map π := by rw [hg, LinearMap.range_comp, Submodule.range_subtype]
  have h3 : T.comap S.subtype ≤ LinearMap.ker g := by
    intro x hx
    rw [LinearMap.mem_ker, hg, LinearMap.comp_apply]
    exact hT _ hx
  have h4 := Submodule.finrank_mono h3
  have h5 : finrank K (T.comap S.subtype) = finrank K T := (Submodule.comapSubtypeEquivOfLe hTS).finrank_eq
  rw [h2] at h1
  omega

/-- **The quotient block** of a compression `(U, Y)` of `Q`. -/
theorem quot_block {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Q : Submodule K (Matrix ι κ K)) (U : Submodule K (κ → K)) (Y : Submodule K (ι → K))
    (hc : IsCompression Q U Y) :
    ∃ (c cY : ℕ) (q21 : Q →ₗ[K] Matrix (Fin cY) (Fin c) K), c + finrank K U = Fintype.card κ ∧
      (∀ (U2 : Submodule K (Fin c → K)) (Y2 : Submodule K (Fin cY → K)),
        IsCompression (LinearMap.range q21) U2 Y2 →
        ∃ (U' : Submodule K (κ → K)) (Y' : Submodule K (ι → K)), IsCompression Q U' Y' ∧
          finrank K Y' = finrank K Y + finrank K Y2 ∧ finrank K U' = finrank K U + finrank K U2 ∧
          ∀ X : Q, finrank K (U.map (X : Matrix ι κ K).mulVecLin) + finrank K (U2.map (q21 X).mulVecLin) ≤
            finrank K (U'.map (X : Matrix ι κ K).mulVecLin)) ∧
      ncrk Q ≤ finrank K Y + ncrk (LinearMap.range q21) ∧
      ∀ X : Q, finrank K (U.map (X : Matrix ι κ K).mulVecLin) + (q21 X).rank ≤ (X : Matrix ι κ K).rank := by
  classical
  obtain ⟨c, GC, PmC, hcN, hGCk, -, hGCN, -⟩ := exists_compl_mat (le_top : U ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hcN
  obtain ⟨cY, GY, PmY, hcY, hGYk, -, hGYN, hPmY⟩ := exists_compl_mat (le_top : Y ≤ ⊤)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hcY
  have hPmY' : ∀ w, w - GY *ᵥ (PmY *ᵥ w) ∈ Y := fun w => hPmY w Submodule.mem_top
  have hYkill := pm_kill hGYk hGYN hPmY'
  set q21 : Q →ₗ[K] Matrix (Fin cY) (Fin c) K := mulLeftLin PmY ∘ₗ mulRightLin GC ∘ₗ Q.subtype with hq21
  have hq21_apply : ∀ X : Q, q21 X = PmY * ((X : Matrix ι κ K) * GC) := fun X => rfl
  -- lifting
  have hlift : ∀ (U2 : Submodule K (Fin c → K)) (Y2 : Submodule K (Fin cY → K)),
      IsCompression (LinearMap.range q21) U2 Y2 →
      ∃ (U' : Submodule K (κ → K)) (Y' : Submodule K (ι → K)), IsCompression Q U' Y' ∧
        finrank K Y' = finrank K Y + finrank K Y2 ∧ finrank K U' = finrank K U + finrank K U2 ∧
        ∀ X : Q, finrank K (U.map (X : Matrix ι κ K).mulVecLin) + finrank K (U2.map (q21 X).mulVecLin) ≤
          finrank K (U'.map (X : Matrix ι κ K).mulVecLin) := by
    intro U2 Y2 hc2
    refine ⟨U ⊔ U2.map GC.mulVecLin, Y ⊔ Y2.map GY.mulVecLin, ?_, ?_, ?_, ?_⟩
    · intro X hX v hv
      obtain ⟨u, hu, w, ⟨u2, hu2, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
      rw [Matrix.mulVec_add]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (hc X hX u hu)) ?_
      have hq : PmY *ᵥ (X *ᵥ (GC *ᵥ u2)) ∈ Y2 := by
        have := hc2 (q21 ⟨X, hX⟩) (LinearMap.mem_range_self _ _) u2 hu2
        rwa [hq21_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
      have hsplit : X *ᵥ (GC.mulVecLin u2) = GY *ᵥ (PmY *ᵥ (X *ᵥ (GC *ᵥ u2))) +
          (X *ᵥ (GC *ᵥ u2) - GY *ᵥ (PmY *ᵥ (X *ᵥ (GC *ᵥ u2)))) := by
        rw [Matrix.mulVecLin_apply]; abel
      rw [hsplit]
      exact Submodule.add_mem _ (Submodule.mem_sup_right ⟨_, hq, rfl⟩)
        (Submodule.mem_sup_left (hPmY' _))
    · have hinf : Y ⊓ Y2.map GY.mulVecLin = ⊥ := by
        rw [eq_bot_iff]
        rintro w ⟨hwY, ⟨y2, -, rfl⟩⟩
        have : GY.mulVecLin y2 ∈ LinearMap.range GY.mulVecLin ⊓ Y := ⟨⟨y2, rfl⟩, hwY⟩
        rwa [hGYN] at this
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq Y (Y2.map GY.mulVecLin)
      rw [hinf, finrank_bot] at h1
      have h2 : finrank K (Y2.map GY.mulVecLin) = finrank K Y2 :=
        (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hGYk) _).finrank_eq.symm
      omega
    · have hinf : U ⊓ U2.map GC.mulVecLin = ⊥ := by
        rw [eq_bot_iff]
        rintro w ⟨hwU, ⟨u2, -, rfl⟩⟩
        have : GC.mulVecLin u2 ∈ LinearMap.range GC.mulVecLin ⊓ U := ⟨⟨u2, rfl⟩, hwU⟩
        rwa [hGCN] at this
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (U2.map GC.mulVecLin)
      rw [hinf, finrank_bot] at h1
      have h2 : finrank K (U2.map GC.mulVecLin) = finrank K U2 :=
        (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp hGCk) _).finrank_eq.symm
      omega
    · intro X
      have h := finrank_ge_of_kill PmY.mulVecLin ((U ⊔ U2.map GC.mulVecLin).map (X : Matrix ι κ K).mulVecLin)
        (U.map (X : Matrix ι κ K).mulVecLin) (Submodule.map_mono le_sup_left) (by
          rintro _ ⟨u, hu, rfl⟩
          exact hYkill _ (hc X X.2 u hu))
      have hle : U2.map (q21 X).mulVecLin ≤
          ((U ⊔ U2.map GC.mulVecLin).map (X : Matrix ι κ K).mulVecLin).map PmY.mulVecLin := by
        rintro _ ⟨u2, hu2, rfl⟩
        refine ⟨X *ᵥ (GC *ᵥ u2), ⟨GC *ᵥ u2, Submodule.mem_sup_right ⟨u2, hu2, rfl⟩, rfl⟩, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hq21_apply, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
      have := Submodule.finrank_mono hle
      omega
  refine ⟨c, cY, q21, hcN, hlift, ?_, ?_⟩
  · obtain ⟨U2, Y2, hc2, hs2⟩ := exists_compression_eq_ncrk (LinearMap.range q21)
    obtain ⟨U', Y', hc', hY', hU', -⟩ := hlift U2 Y2 hc2
    have h := ncrk_le_of_compression hc'
    have hU2 : finrank K U2 ≤ c := by
      have := Submodule.finrank_le U2
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    simp only [Fintype.card_fin] at hs2
    omega
  · intro X
    have h := finrank_ge_of_kill PmY.mulVecLin (LinearMap.range (X : Matrix ι κ K).mulVecLin)
      (U.map (X : Matrix ι κ K).mulVecLin) (by rintro _ ⟨u, -, rfl⟩; exact ⟨u, rfl⟩) (by
        rintro _ ⟨u, hu, rfl⟩
        exact hYkill _ (hc X X.2 u hu))
    have hle : LinearMap.range (q21 X).mulVecLin ≤
        (LinearMap.range (X : Matrix ι κ K).mulVecLin).map PmY.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      refine ⟨X *ᵥ (GC *ᵥ v), ⟨GC *ᵥ v, rfl⟩, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hq21_apply, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    have := Submodule.finrank_mono hle
    unfold Matrix.rank
    omega

end PaperVII
