module

public import PaperIII.Blocks
public import PaperIII.DeltaM
public import PaperIII.Thm12One

/-!
# Normal form, the block step, and `Δ ≥ 1`

* `exists_normal_form` — every matrix space `X` with `crk X = r` is, after invertible changes of basis on
  both sides, a space `L ∋ diag(I_r, 0)` with the same `crk` and `ncrk`, whose images span at least as
  many dimensions.
* `blockStep` — over an infinite field, `BlockStep K` (Lemma 3.1 (2) in the form used by Theorem 1.2 (1))
  holds: from the normal form, `crk Q + crk R ≤ r` and `ncrk ≤ r + min(ncrk Q, ncrk R)`.
* `ncrk_add_s2_le` — hence `ncrk L ≤ 2 crk L − s₂(crk L)` (by the induction of Theorem 1.2 (1) with
  `H(t) = t + H(⌊t/2⌋)`), and `spaceBound_one` — `Δ ≥ 1`: `ncrk L ≤ 2 crk L − 1` for `crk L ≥ 1`.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

variable {K : Type*} [Field K]

/-- **Normal form for spaces of linear maps.** If `lcrk X = r`, there are bases in which some member of
`X` is `diag(I_r, 0)`. -/
theorem exists_normal_form_lin {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (X : Submodule K (V →ₗ[K] W)) (r : ℕ)
    (hr : lcrk X = r) :
    ∃ (a b : ℕ) (eV : (Fin r ⊕ Fin a → K) ≃ₗ[K] V) (eW : W ≃ₗ[K] (Fin r ⊕ Fin b → K)),
      Matrix.toLin' (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 :
        Matrix (Fin r ⊕ Fin b) (Fin r ⊕ Fin a) K) ∈ X.map (conj eV.symm eW).toLinearMap := by
  obtain ⟨A, hA, hrank⟩ := exists_rank_eq_lcrk X
  rw [hr] at hrank
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl (LinearMap.ker A)
  obtain ⟨W', hRW⟩ := Submodule.exists_isCompl (LinearMap.range A)
  have hdimC : finrank K C = r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hKC
    have h2 := LinearMap.finrank_range_add_finrank_ker A
    omega
  -- `A|_C : C ≃ range A`
  obtain ⟨fC, hfC⟩ : ∃ f : C →ₗ[K] LinearMap.range A, ∀ c : C, (f c : W) = A c :=
    ⟨LinearMap.codRestrict (LinearMap.range A) (A ∘ₗ C.subtype)
      (fun c => LinearMap.mem_range_self A c), fun c => rfl⟩
  have hinj : Function.Injective fC := by
    intro c c' h
    have h' : A ((c : V) - c') = 0 := by
      have := congrArg Subtype.val h
      rw [hfC, hfC] at this
      rw [map_sub, this, sub_self]
    have hmem : (c : V) - c' ∈ LinearMap.ker A ⊓ C :=
      Submodule.mem_inf.mpr ⟨h', C.sub_mem c.2 c'.2⟩
    rw [hKC.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
    exact Subtype.ext hmem
  have hsurj : Function.Surjective fC := by
    intro y
    obtain ⟨v, hv'⟩ := LinearMap.mem_range.mp y.2
    have hv : v ∈ LinearMap.ker A ⊔ C := by rw [hKC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    rw [hfC, ← hv', map_add, LinearMap.mem_ker.mp hk, zero_add]
  obtain ⟨eCR, heCR⟩ : ∃ e : C ≃ₗ[K] LinearMap.range A, ∀ c, e c = fC c :=
    ⟨LinearEquiv.ofBijective fC ⟨hinj, hsurj⟩, fun c => rfl⟩
  obtain ⟨eC⟩ : Nonempty (C ≃ₗ[K] (Fin r → K)) :=
    ⟨LinearEquiv.ofFinrankEq _ _ (by rw [hdimC, Module.finrank_fin_fun])⟩
  obtain ⟨eKer⟩ : Nonempty (LinearMap.ker A ≃ₗ[K] (Fin (finrank K (LinearMap.ker A)) → K)) :=
    ⟨LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])⟩
  obtain ⟨eW'⟩ : Nonempty (W' ≃ₗ[K] (Fin (finrank K W') → K)) :=
    ⟨LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])⟩
  obtain ⟨eV, heV⟩ : ∃ e : (Fin r ⊕ Fin (finrank K (LinearMap.ker A)) → K) ≃ₗ[K] V,
      ∀ x, e x = (eC.symm (x ∘ Sum.inl) : V) + (eKer.symm (x ∘ Sum.inr) : V) :=
    ⟨(LinearEquiv.sumArrowLequivProdArrow _ _ K K).trans
      ((eC.symm.prodCongr eKer.symm).trans (Submodule.prodEquivOfIsCompl C _ hKC.symm)),
      fun x => rfl⟩
  obtain ⟨eWinv, heWinv⟩ : ∃ e : (Fin r ⊕ Fin (finrank K W') → K) ≃ₗ[K] W,
      ∀ y, e y = (eCR (eC.symm (y ∘ Sum.inl)) : W) + (eW'.symm (y ∘ Sum.inr) : W) :=
    ⟨(LinearEquiv.sumArrowLequivProdArrow _ _ K K).trans
      (((eC.symm.trans eCR).prodCongr eW'.symm).trans (Submodule.prodEquivOfIsCompl _ _ hRW)),
      fun y => rfl⟩
  refine ⟨_, _, eV, eWinv.symm, A, hA, LinearMap.ext fun x => ?_⟩
  have hAeV : A (eV x) = A (eC.symm (x ∘ Sum.inl)) := by
    rw [heV, map_add, LinearMap.mem_ker.mp (eKer.symm (x ∘ Sum.inr)).2, add_zero]
  have hW : eWinv (Sum.elim (x ∘ Sum.inl) 0) = A (eC.symm (x ∘ Sum.inl)) := by
    rw [heWinv, Sum.elim_comp_inl, Sum.elim_comp_inr, map_zero, Submodule.coe_zero, add_zero,
      heCR, hfC]
  have hlhs : (conj eV.symm eWinv.symm).toLinearMap A x = eWinv.symm (A (eV x)) := rfl
  rw [hlhs, hAeV, ← hW, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply, Matrix.fromBlocks_mulVec]
  ext (i | i) <;> simp

theorem toLinSp_map_toLin'_symm {m n : Type*} [Fintype n] [DecidableEq n]
    (Y : Submodule K ((n → K) →ₗ[K] (m → K))) :
    toLinSp (Y.map (Matrix.toLin' : Matrix m n K ≃ₗ[K] _).symm.toLinearMap) = Y :=
  map_symm_map_equiv _ _

/-- **Normal form for matrix spaces.** -/
theorem exists_normal_form {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) :
    ∃ (a b : ℕ) (L : Submodule K (Matrix (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a) K)),
      Matrix.fromBlocks 1 0 0 0 ∈ L ∧ crk L = crk X ∧ ncrk L = ncrk X ∧
      finrank K (lcol (toLinSp X)) ≤ finrank K (lcol (toLinSp L)) := by
  obtain ⟨a, b, eV, eW, hmem⟩ := exists_normal_form_lin (toLinSp X) (crk X) (crk_eq_lcrk X).symm
  set Y := (toLinSp X).map (conj eV.symm eW).toLinearMap with hY
  refine ⟨a, b, Y.map (Matrix.toLin' : Matrix (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a) K ≃ₗ[K] _).symm.toLinearMap,
    ⟨_, hmem, by simp⟩, ?_, ?_, ?_⟩
  · rw [crk_eq_lcrk, toLinSp_map_toLin'_symm, hY, lcrk_map_arrowCongr, ← crk_eq_lcrk]
  · rw [ncrk_eq_lncrk, toLinSp_map_toLin'_symm, hY, lncrk_map_arrowCongr, ← ncrk_eq_lncrk]
  · rw [toLinSp_map_toLin'_symm]
    have h := Submodule.finrank_mono (lcol_le_map_lcol eV.symm eW (toLinSp X))
    rwa [LinearEquiv.finrank_map_eq] at h

variable [Infinite K]

/-- **The block step** (Lemma 3.1 (2) after a normal form) over an infinite field. -/
theorem blockStep : BlockStep K := by
  intro m n _ _ _ _ L _
  obtain ⟨a, b, L₀, hA, hcrk, hncrk, -⟩ := exists_normal_form L
  have hsum := crk_blkQ_add_crk_blkR_le L₀ hA hcrk
  have hnQ := ncrk_le_add_ncrk_blkQ L₀ hA hcrk
  have hnR := ncrk_le_add_ncrk_blkR L₀ hA hcrk
  rw [hncrk] at hnQ hnR
  rcases le_total (crk (L₀.map blkQ)) (crk (L₀.map blkR)) with h | h
  · exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, L₀.map blkQ,
      by omega, hnQ⟩
  · exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, L₀.map blkR,
      by omega, hnR⟩

theorem two_mul_sub_s2_le_succ (t : ℕ) : 2 * t - s2 t ≤ 2 * (t + 1) - s2 (t + 1) := by
  have h1 := s2_add_le (t + 1) t 1 rfl
  have h2 : s2 1 = 1 := by decide
  have h3 := s2_le_self t
  omega

theorem two_mul_sub_s2_mono {t t' : ℕ} (h : t ≤ t') : 2 * t - s2 t ≤ 2 * t' - s2 t' := by
  induction t', h using Nat.le_induction with
  | base => exact le_rfl
  | succ t' _ ih => exact ih.trans (two_mul_sub_s2_le_succ t')

/-- **`ncrk L ≤ 2 crk L − s₂(crk L)`** over an infinite field. -/
theorem ncrk_add_s2_le : ∀ (r : ℕ) (m n : Type) [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (L : Submodule K (Matrix m n K)), crk L = r → ncrk L + s2 r ≤ 2 * r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro m n _ _ _ _ L hL
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [ncrk_eq_zero_of_crk_eq_zero L hL]; simp [s2]
    obtain ⟨m', n', _, _, _, _, L', h1, h2⟩ := blockStep (K := K) m n L (by omega)
    have h3 := ih (crk L') (by omega) m' n' L' rfl
    have h4 := two_mul_sub_s2_mono (show crk L' ≤ r / 2 by omega)
    have h5 := s2_rec r
    have h6 := s2_le_self (crk L')
    have h7 := s2_le_self (r / 2)
    omega

/-- **`Δ ≥ 1`** over an infinite field: `ncrk X ≤ 2 crk X − 1` for every matrix space with `crk X ≥ 1`. -/
theorem spaceBound_one : SpaceBound K 1 1 := by
  intro p q _ _ _ _ X hX
  have h := ncrk_add_s2_le (crk X) p q X rfl
  have := one_le_s2 (x := crk X) hX
  omega

end PaperIII

end
