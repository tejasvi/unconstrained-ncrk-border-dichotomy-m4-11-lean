import MLNC.FieldInvA

/-!
# Lemma 2.1, descent of compressions from a field extension

Let `K ⊇ F` and let `L` be a set of `c × b` matrices over `F`. For an `F`-subspace `E₁ ⊆ K` of dimension `e` and
`F`-subspaces `𝒰 ⊆ K^b`, `𝒱 ⊆ K^c` with all coordinates in `E₁` and `A(𝒰) ⊆ 𝒱` for `A ∈ L`, there is a compression
`(U, V)` of `L` over `F` with `dim_F 𝒰 − dim_F 𝒱 ≤ e (dim U − dim V)` (`descent`).

Induction on `e`: pick `φ ∈ K^∨` (over `F`) not vanishing on `E₁` and apply it coordinatewise (`φ_*`); it commutes with
every `A ∈ L` (`compLeft_mulVec`). Then `(𝒰 ∩ ker φ_*, 𝒱 ∩ ker φ_*)` has coordinates in `E₁ ∩ ker φ` of dimension
`e − 1`, `(φ_* 𝒰, φ_* 𝒱)` is a compression over `F`, and `dim 𝒰 = dim (𝒰 ∩ ker φ_*) + dim φ_* 𝒰` (same for `𝒱`,
`finrank_inf_ker_add`); take the better of the two compressions.
-/

namespace MLNC

open Matrix Module

namespace FieldInv

variable {F K : Type} [Field F] [Field K] [Algebra F K] {c b : ℕ}

omit [Field K] [Algebra F K] in
/-- Rank–nullity on a subspace: `dim (P ∩ ker f) + dim f(P) = dim P`. -/
theorem finrank_inf_ker_add {E E' : Type} [AddCommGroup E] [Module F E] [AddCommGroup E'] [Module F E']
    (f : E →ₗ[F] E') (P : Submodule F E) [FiniteDimensional F P] :
    finrank F ↥(P ⊓ LinearMap.ker f) + finrank F ↥(P.map f) = finrank F P := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict P)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  omega

/-- An `F`-linear functional applied coordinatewise commutes with matrices over `F`. -/
theorem compLeft_mulVec (φ : K →ₗ[F] F) (A : Matrix (Fin c) (Fin b) F) (x : Fin b → K) :
    φ.compLeft (Fin c) ((A.map (algebraMap F K)) *ᵥ x) = A *ᵥ φ.compLeft (Fin b) x := by
  funext a
  simp only [LinearMap.compLeft_apply, Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- A subspace of `K^ι` with all coordinates in a finite-dimensional `E₁` is finite-dimensional. -/
theorem fd_of_coords {ι : Type} [Fintype ι] (E₁ : Submodule F K) [FiniteDimensional F E₁]
    (𝒰 : Submodule F (ι → K)) (h : ∀ x ∈ 𝒰, ∀ i, x i ∈ E₁) : FiniteDimensional F 𝒰 := by
  have hle : 𝒰 ≤ LinearMap.range (E₁.subtype.compLeft ι) := fun x hx => ⟨fun i => ⟨x i, h x hx i⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

/-- **Descent.** Subspaces `𝒰 ⊆ K^b`, `𝒱 ⊆ K^c` with coordinates in an `e`-dimensional `F`-subspace `E₁` and
`A(𝒰) ⊆ 𝒱` for `A ∈ L` give a compression `(U, V)` of `L` over `F` with
`dim 𝒰 + e dim V ≤ dim 𝒱 + e dim U`. -/
theorem descent (L : Set (Matrix (Fin c) (Fin b) F)) (e : ℕ) :
    ∀ (E₁ : Submodule F K) [FiniteDimensional F E₁], finrank F E₁ = e →
    ∀ (𝒰 : Submodule F (Fin b → K)) (𝒱 : Submodule F (Fin c → K)),
      (∀ x ∈ 𝒰, ∀ i, x i ∈ E₁) → (∀ y ∈ 𝒱, ∀ i, y i ∈ E₁) →
      (∀ A ∈ L, ∀ x ∈ 𝒰, (A.map (algebraMap F K)) *ᵥ x ∈ 𝒱) →
      ∃ (U : Submodule F (Fin b → F)) (V : Submodule F (Fin c → F)), (∀ A ∈ L, ∀ u ∈ U, A *ᵥ u ∈ V) ∧
        (finrank F 𝒰 : ℤ) + e * finrank F V ≤ finrank F 𝒱 + e * finrank F U := by
  induction e with
  | zero =>
    intro E₁ _ hE 𝒰 𝒱 h𝒰 _ _
    have hE0 : E₁ = ⊥ := Submodule.finrank_eq_zero.mp hE
    have h𝒰0 : 𝒰 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      funext i
      have := h𝒰 x hx i
      rw [hE0, Submodule.mem_bot] at this
      exact this
    refine ⟨⊥, ⊥, fun A _ u hu => ?_, ?_⟩
    · rw [Submodule.mem_bot] at hu ⊢
      rw [hu, Matrix.mulVec_zero]
    · rw [h𝒰0, finrank_bot]
      simp
  | succ e ih =>
    intro E₁ _ hE 𝒰 𝒱 h𝒰 h𝒱 hA
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ E₁, z ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h0 : E₁ = ⊥ := (Submodule.eq_bot_iff E₁).mpr hcon
      rw [h0, finrank_bot] at hE
      omega
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F K, φ z ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hz0 ((Module.forall_dual_apply_eq_zero_iff F z).mp hcon)
    have hE₂fd : FiniteDimensional F ↥(E₁ ⊓ LinearMap.ker φ) := Submodule.finiteDimensional_of_le inf_le_left
    have hE₂r : finrank F ↥(E₁ ⊓ LinearMap.ker φ) = e := by
      have h1 := finrank_inf_ker_add φ E₁
      have h2 : finrank F ↥(E₁.map φ) = 1 := by
        apply le_antisymm
        · exact (Submodule.finrank_le _).trans (Module.finrank_self F).le
        · rw [Nat.one_le_iff_ne_zero]
          intro h0
          rw [Submodule.finrank_eq_zero] at h0
          have hm : φ z ∈ E₁.map φ := Submodule.mem_map_of_mem hz
          rw [h0, Submodule.mem_bot] at hm
          exact hφ hm
      omega
    have h𝒰fd : FiniteDimensional F 𝒰 := fd_of_coords E₁ 𝒰 h𝒰
    have h𝒱fd : FiniteDimensional F 𝒱 := fd_of_coords E₁ 𝒱 h𝒱
    obtain ⟨U1, V1, hc1, hi1⟩ := ih (E₁ ⊓ LinearMap.ker φ) hE₂r (𝒰 ⊓ LinearMap.ker (φ.compLeft (Fin b)))
      (𝒱 ⊓ LinearMap.ker (φ.compLeft (Fin c)))
      (fun x hx i => Submodule.mem_inf.mpr ⟨h𝒰 x (Submodule.mem_inf.mp hx).1 i,
        LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hx).2) i)⟩)
      (fun y hy i => Submodule.mem_inf.mpr ⟨h𝒱 y (Submodule.mem_inf.mp hy).1 i,
        LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hy).2) i)⟩)
      (fun A hAL x hx => Submodule.mem_inf.mpr ⟨hA A hAL x (Submodule.mem_inf.mp hx).1, by
        rw [LinearMap.mem_ker, compLeft_mulVec, LinearMap.mem_ker.mp (Submodule.mem_inf.mp hx).2,
          Matrix.mulVec_zero]⟩)
    have hu := finrank_inf_ker_add (φ.compLeft (Fin b)) 𝒰
    have hv := finrank_inf_ker_add (φ.compLeft (Fin c)) 𝒱
    have hc2 : ∀ A ∈ L, ∀ u ∈ 𝒰.map (φ.compLeft (Fin b)), A *ᵥ u ∈ 𝒱.map (φ.compLeft (Fin c)) := by
      rintro A hAL _ ⟨x, hx, rfl⟩
      exact ⟨_, hA A hAL x hx, compLeft_mulVec φ A x⟩
    have hu' : (finrank F 𝒰 : ℤ) = finrank F ↥(𝒰 ⊓ LinearMap.ker (φ.compLeft (Fin b))) +
        finrank F ↥(𝒰.map (φ.compLeft (Fin b))) := by exact_mod_cast hu.symm
    have hv' : (finrank F 𝒱 : ℤ) = finrank F ↥(𝒱 ⊓ LinearMap.ker (φ.compLeft (Fin c))) +
        finrank F ↥(𝒱.map (φ.compLeft (Fin c))) := by exact_mod_cast hv.symm
    have he1 : ((e + 1 : ℕ) : ℤ) = (e : ℤ) + 1 := by push_cast; ring
    by_cases hcase : (finrank F V1 : ℤ) + finrank F ↥(𝒰.map (φ.compLeft (Fin b))) ≤
        finrank F ↥(𝒱.map (φ.compLeft (Fin c))) + finrank F U1
    · refine ⟨U1, V1, hc1, ?_⟩
      rw [he1, add_mul, add_mul, one_mul, one_mul]
      linarith
    · refine ⟨𝒰.map (φ.compLeft (Fin b)), 𝒱.map (φ.compLeft (Fin c)), hc2, ?_⟩
      push Not at hcase
      have hm := mul_le_mul_of_nonneg_left hcase.le (Int.natCast_nonneg e)
      rw [mul_add, mul_add] at hm
      rw [he1, add_mul, add_mul, one_mul, one_mul]
      linarith

end FieldInv

end MLNC
