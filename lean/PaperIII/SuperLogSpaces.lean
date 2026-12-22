module

public import PaperIII.Lemma42
public import PaperIII.Thm12Three

/-!
# Theorem 1.2 (3) for matrix spaces

* `defectK K t` — the least defect `2 crk X − ncrk X` of a matrix space `X` over `K` with `crk X = t`.
* `lcrk_le_lncrk`, `crk_le_ncrk` — `crk ≤ ncrk`; `crk_top`, `ncrk_top` — the full matrix space
  `Mat_t(K)` has `crk = ncrk = t`, so `defectK K t ≤ t`.
* `le_defectK`, `le_defectK_of_spaceBound`, `spaceBound_of_le_defectK` translate between
  `SpaceBound K D r₀` and `D ≤ defectK K t` for `t ≥ r₀`. (`defectK` uses truncated subtraction; by
  `crk_le_ncrk` and `ncrk ≤ 2 crk` over infinite fields it agrees with the true defect.)
* `bootstrap_defectK` — `Bootstrap (defectK K)` over an infinite field, from Lemma 4.2
  (`spaceBound_bootstrap`).
* `ncrk_superlog` — **Theorem 1.2 (3) for matrix spaces over an infinite field**: for every `κ ≥ 1` and every
  space with `crk X ≥ R_κ`, `2 crk X − ncrk X ≥ c_κ ∏_{j=1}^{κ} log₂^{(j)}(crk X)`, from the base cases
  `r = 4, 5, 8, 12` of Theorem 1.2 (1) only.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

section Defect

variable (K : Type*) [Field K]

/-- The least defect `2 crk X − ncrk X` over matrix spaces `X` over `K` with `crk X = t`. -/
noncomputable def defectK (t : ℕ) : ℕ :=
  sInf {d | ∃ (p q : Type) (_ : Fintype p) (_ : Fintype q) (_ : DecidableEq p) (_ : DecidableEq q)
    (X : Submodule K (Matrix p q K)), crk X = t ∧ d = 2 * t - ncrk X}

variable {K}

/-- `rank f ≤ dim Y + codim U` for every member `f` and compression `(U, Y)`; hence `lcrk ≤ lncrk`. -/
theorem lcrk_le_lncrk {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (X : Submodule K (V →ₗ[K] W)) :
    lcrk X ≤ lncrk X := by
  obtain ⟨f, hf, hrank⟩ := exists_rank_eq_lcrk X
  obtain ⟨U, Y, hc, hsize⟩ := exists_min_comp X
  obtain ⟨C, hUC⟩ := Submodule.exists_isCompl U
  have hdim := Submodule.finrank_add_eq_of_isCompl hUC
  have hle : LinearMap.range f ≤ Y ⊔ C.map f := by
    rw [LinearMap.range_eq_map, ← hUC.sup_eq_top, Submodule.map_sup]
    refine sup_le_sup_right ?_ _
    rintro _ ⟨u, hu, rfl⟩
    exact hc f hf u hu
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq Y (C.map f)
  have h3 := Submodule.finrank_map_le f C
  omega

theorem crk_le_ncrk {p q : Type} [Fintype p] [Fintype q] [DecidableEq q] (X : Submodule K (Matrix p q K)) :
    crk X ≤ ncrk X := by
  rw [crk_eq_lcrk, ncrk_eq_lncrk]; exact lcrk_le_lncrk _

theorem crk_top (t : ℕ) : crk (⊤ : Submodule K (Matrix (Fin t) (Fin t) K)) = t := by
  apply le_antisymm
  · refine csSup_le ⟨_, 0, Submodule.zero_mem _, rfl⟩ ?_
    rintro _ ⟨A, -, rfl⟩
    simpa using A.rank_le_card_width
  · have := rank_le_crk (⊤ : Submodule K (Matrix (Fin t) (Fin t) K)) (Submodule.mem_top (x := 1))
    rwa [Matrix.rank_one, Fintype.card_fin] at this

theorem ncrk_top (t : ℕ) : ncrk (⊤ : Submodule K (Matrix (Fin t) (Fin t) K)) = t := by
  apply le_antisymm
  · rw [ncrk_eq_lncrk]
    have := lncrk_le_finrank_dom (toLinSp (⊤ : Submodule K (Matrix (Fin t) (Fin t) K)))
    rwa [Module.finrank_fin_fun] at this
  · have := crk_le_ncrk (⊤ : Submodule K (Matrix (Fin t) (Fin t) K))
    rwa [crk_top] at this

theorem defectK_le {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) {t : ℕ} (hX : crk X = t) : defectK K t ≤ 2 * t - ncrk X :=
  Nat.sInf_le ⟨p, q, inferInstance, inferInstance, inferInstance, inferInstance, X, hX, rfl⟩

theorem defectK_le_self (t : ℕ) : defectK K t ≤ t := by
  have := defectK_le (⊤ : Submodule K (Matrix (Fin t) (Fin t) K)) (crk_top t)
  rw [ncrk_top] at this
  omega

theorem le_defectK {t D : ℕ}
    (h : ∀ (p q : Type) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
      (X : Submodule K (Matrix p q K)), crk X = t → ncrk X + D ≤ 2 * t) : D ≤ defectK K t := by
  refine le_csInf ⟨_, Fin t, Fin t, inferInstance, inferInstance, inferInstance, inferInstance, ⊤,
    crk_top t, rfl⟩ ?_
  rintro _ ⟨p, q, _, _, _, _, X, hX, rfl⟩
  have := h p q X hX
  omega

theorem le_defectK_of_spaceBound {D r₀ : ℕ} (h : SpaceBound K D r₀) {t : ℕ} (ht : r₀ ≤ t) :
    D ≤ defectK K t :=
  le_defectK fun p q _ _ _ _ X hX => by
    have := h p q X (hX ▸ ht); rw [hX] at this; exact this

theorem spaceBound_of_le_defectK {D r₀ : ℕ} (hD : 1 ≤ D) (h : ∀ t, r₀ ≤ t → D ≤ defectK K t) :
    SpaceBound K D r₀ := fun p q _ _ _ _ X hX => by
  have h1 := h (crk X) hX
  have h2 := defectK_le X rfl
  omega

end Defect

variable {K : Type*} [Field K] [Infinite K]

/-- **Lemma 4.2 in the form `Bootstrap`** for the least defect over an infinite field. -/
theorem bootstrap_defectK : Bootstrap (defectK K) := by
  intro D r₀ η hD hr₀ hge h3 hη r hr
  have hg : SpaceBound K D r₀ := spaceBound_of_le_defectK hD hge
  have hg' : SpaceBound K (4 * η + 1) ((D - 3 * η + 2) / 2) :=
    spaceBound_of_le_defectK (by omega) hη
  have hb := spaceBound_bootstrap hD hr₀ h3 hg hg'
  have hDr : D ≤ r₀ := (hge r₀ le_rfl).trans (defectK_le_self r₀)
  exact le_defectK_of_spaceBound hb (by omega)

/-- **Theorem 1.2 (2) for the least defect** over an infinite field, from the base cases. -/
theorem defectK_log (h4 : NcrkBound K 4 6) (h5 : NcrkBound K 5 7) (h8 : NcrkBound K 8 13)
    (h12 : NcrkBound K 12 21) (t : ℕ) (ht : 8 ≤ t) : Nat.log 2 t / 3 + 2 ≤ defectK K t :=
  le_defectK fun p q _ _ _ _ X hX => by
    have := ncrk_log_bound h4 h5 h8 h12 X (hX ▸ ht)
    rw [hX] at this; exact this

/-- **Theorem 1.2 (3) for matrix spaces over an infinite field**, from the base cases `r = 4` (earlier
paper), `r = 5` (Proposition 3.3), `r = 8, 12` (Proposition 3.5): for every `κ ≥ 1` and every matrix space
`X` with `crk X ≥ R_κ`, `2 crk X − ncrk X ≥ c_κ ∏_{j=1}^{κ} log₂^{(j)}(crk X)`. -/
theorem ncrk_superlog (h4 : NcrkBound K 4 6) (h5 : NcrkBound K 5 7) (h8 : NcrkBound K 8 13)
    (h12 : NcrkBound K 12 21) (κ : ℕ) (hκ : 1 ≤ κ) {p q : Type} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K)) (hX : Rseq κ ≤ crk X) :
    cK κ * ∏ j ∈ Finset.range κ, ilog (j + 1) (crk X : ℝ) ≤ ((2 * crk X - ncrk X : ℕ) : ℝ) := by
  have h := defect_superlog (defectK K) (fun t _ => defectK_le_self t)
    (defectK_log h4 h5 h8 h12) bootstrap_defectK κ hκ (crk X) hX
  have h2 : (defectK K (crk X) : ℝ) ≤ ((2 * crk X - ncrk X : ℕ) : ℝ) := by
    exact_mod_cast defectK_le X rfl
  linarith

end PaperIII

end
