import MLNC.FieldInvB

/-!
# Lemma 2.1: `PR_F(M) = ncrk_F(L) = ncrk_{F̄}(L)`

* `PR_F(M) = ncrk_F(L)`: `pr_le_ncrk` and `ncrk_le_pr` (`FieldInvA`).
* `ncrk_{F̄}(L) ≤ PR_F(M)`: a decomposition over `F` maps to one over `F̄` (`ncrk_le_pr`).
* `ncrk_F(L) ≤ ncrk_K(L)` for algebraic `K/F` (`ncrk_le_ncrk_ext`): take an optimal compression `(U*, V*)` over `K`
  with bases `(u_i)`, `(v_k)` and write `A_t u_i = ∑_k λ_{tik} v_k`. The coordinates of the `u_i`, `v_k` and the
  `λ_{tik}` generate a subalgebra `K₀ ⊆ K` of finite dimension `e` over `F`. The `F`-subspaces
  `𝒰 = ∑_i K₀ u_i` and `𝒱 = ∑_k K₀ v_k` have coordinates in `K₀`, `A_t(𝒰) ⊆ 𝒱`, `dim_F 𝒰 = e dim U*` and
  `dim_F 𝒱 ≤ e dim V*`. The descent (`FieldInvB.descent`) gives a compression `(U, V)` over `F` with
  `e(dim U* + dim V) ≤ e(dim V* + dim U)`, i.e. of size at most `dim V* + codim U*`.
-/

namespace MLNC

open Matrix Module

namespace FieldInv

variable {c b : ℕ}

/-- `ncrk_F(L) ≤ ncrk_K(L)` for an algebraic extension `K/F` and a finite family `L`. -/
theorem ncrk_le_ncrk_ext {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] {ι : Type}
    [Fintype ι] (Af : ι → Matrix (Fin c) (Fin b) F) :
    ncrkOver F (Set.range Af) ≤ ncrkOver K (Set.range Af) := by
  classical
  obtain ⟨Us, Vs, hK, hs⟩ := exists_ncrk K (Set.range Af)
  rw [hs]
  set bU := Module.finBasis K Us with hbU
  set bV := Module.finBasis K Vs with hbV
  have hAU : ∀ t i, (Af t).map (algebraMap F K) *ᵥ (bU i : Fin b → K) ∈ Vs := fun t i => hK _ ⟨t, rfl⟩ _ (bU i).2
  have hrep : ∀ t i, (Af t).map (algebraMap F K) *ᵥ (bU i : Fin b → K) =
      ∑ k, bV.repr ⟨_, hAU t i⟩ k • (bV k : Fin c → K) := by
    intro t i
    have h := congrArg Subtype.val (bV.sum_repr ⟨_, hAU t i⟩)
    rw [Submodule.coe_sum] at h
    simp only [Submodule.coe_smul] at h
    exact h.symm
  obtain ⟨lam, hlam⟩ : ∃ lam : ι → Fin (finrank K Us) → Fin (finrank K Vs) → K, ∀ t i,
      (Af t).map (algebraMap F K) *ᵥ (bU i : Fin b → K) = ∑ k, lam t i k • (bV k : Fin c → K) :=
    ⟨fun t i k => bV.repr ⟨_, hAU t i⟩ k, hrep⟩
  let s : Set K := (Set.range fun q : Fin (finrank K Us) × Fin b => (bU q.1 : Fin b → K) q.2) ∪
    (Set.range fun q : Fin (finrank K Vs) × Fin c => (bV q.1 : Fin c → K) q.2) ∪
    (Set.range fun q : ι × Fin (finrank K Us) × Fin (finrank K Vs) => lam q.1 q.2.1 q.2.2)
  have hsfin : s.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  have hsint : ∀ x ∈ s, IsIntegral F x := fun x _ => isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic x)
  let E₁ : Submodule F K := Subalgebra.toSubmodule (Algebra.adjoin F s)
  have hE₁ : FiniteDimensional F E₁ := Module.Finite.iff_fg.mpr (fg_adjoin_of_finite hsfin hsint)
  have hmem : ∀ x ∈ s, x ∈ E₁ := fun x hx => (Subalgebra.mem_toSubmodule _).mpr (Algebra.subset_adjoin hx)
  have hmul : ∀ x ∈ E₁, ∀ y ∈ E₁, x * y ∈ E₁ := fun x hx y hy => (Subalgebra.mem_toSubmodule _).mpr
    (Subalgebra.mul_mem _ ((Subalgebra.mem_toSubmodule _).mp hx) ((Subalgebra.mem_toSubmodule _).mp hy))
  have hU1 : ∀ i b', (bU i : Fin b → K) b' ∈ E₁ := fun i b' =>
    hmem _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨(i, b'), rfl⟩))
  have hV1 : ∀ k a, (bV k : Fin c → K) a ∈ E₁ := fun k a =>
    hmem _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨(k, a), rfl⟩))
  have hL1 : ∀ t i k, lam t i k ∈ E₁ := fun t i k => hmem _ (Set.mem_union_right _ ⟨(t, i, k), rfl⟩)
  let Ψ : (Fin (finrank K Us) → E₁) →ₗ[F] (Fin b → K) :=
    ∑ i, (E₁.subtype ∘ₗ LinearMap.proj i).smulRight (bU i : Fin b → K)
  let Ψ' : (Fin (finrank K Vs) → E₁) →ₗ[F] (Fin c → K) :=
    ∑ k, (E₁.subtype ∘ₗ LinearMap.proj k).smulRight (bV k : Fin c → K)
  have hΨ : ∀ μ, Ψ μ = ∑ i, (μ i : K) • (bU i : Fin b → K) := fun μ => by
    simp [Ψ, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hΨ' : ∀ ν, Ψ' ν = ∑ k, (ν k : K) • (bV k : Fin c → K) := fun ν => by
    simp [Ψ', LinearMap.sum_apply, LinearMap.smulRight_apply]
  have h𝒰 : ∀ x ∈ LinearMap.range Ψ, ∀ i, x i ∈ E₁ := by
    rintro _ ⟨μ, rfl⟩ b'
    rw [hΨ, Finset.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    exact hmul _ (μ i).2 _ (hU1 i b')
  have h𝒱 : ∀ y ∈ LinearMap.range Ψ', ∀ a, y a ∈ E₁ := by
    rintro _ ⟨ν, rfl⟩ a
    rw [hΨ', Finset.sum_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    exact hmul _ (ν k).2 _ (hV1 k a)
  have hA : ∀ A ∈ Set.range Af, ∀ x ∈ LinearMap.range Ψ,
      (A.map (algebraMap F K)) *ᵥ x ∈ LinearMap.range Ψ' := by
    rintro _ ⟨t, rfl⟩ _ ⟨μ, rfl⟩
    refine ⟨fun k => ⟨∑ i, (μ i : K) * lam t i k,
      Submodule.sum_mem _ fun i _ => hmul _ (μ i).2 _ (hL1 t i k)⟩, ?_⟩
    rw [hΨ', hΨ, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, hlam t, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hli : LinearIndependent K fun i => (bU i : Fin b → K) :=
    bU.linearIndependent.map' Us.subtype (Submodule.ker_subtype Us)
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro μ hμ
    rw [LinearMap.mem_ker, hΨ] at hμ
    funext i
    exact Subtype.ext (Fintype.linearIndependent_iff.mp hli (fun i => (μ i : K)) hμ i)
  have hdU : finrank F (LinearMap.range Ψ) = finrank K Us * finrank F E₁ := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
    simp
  have hdV : finrank F (LinearMap.range Ψ') ≤ finrank K Vs * finrank F E₁ := by
    refine (LinearMap.finrank_range_le Ψ').trans ?_
    rw [Module.finrank_pi_fintype]
    simp
  have he : 0 < finrank F E₁ := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    have h1 : (1 : K) ∈ E₁ := (Subalgebra.mem_toSubmodule _).mpr (Subalgebra.one_mem _)
    rw [h0, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  obtain ⟨U, V, hc, hineq⟩ := descent (Set.range Af) (finrank F E₁) E₁ rfl (LinearMap.range Ψ)
    (LinearMap.range Ψ') h𝒰 h𝒱 hA
  have hUb : finrank F U ≤ b := (Submodule.finrank_le U).trans_eq (Module.finrank_fin_fun F)
  have hub : finrank K Us ≤ b := (Submodule.finrank_le Us).trans_eq (Module.finrank_fin_fun K)
  have hkey : finrank K Us + finrank F V ≤ finrank K Vs + finrank F U := by
    rw [hdU] at hineq
    have h3 : (finrank F (LinearMap.range Ψ') : ℤ) ≤ finrank K Vs * finrank F E₁ := by exact_mod_cast hdV
    push_cast at hineq
    have h2 : (finrank F E₁ : ℤ) * (finrank K Us + finrank F V) ≤ finrank F E₁ * (finrank K Vs + finrank F U) := by
      linarith
    have h4 : finrank F E₁ * (finrank K Us + finrank F V) ≤ finrank F E₁ * (finrank K Vs + finrank F U) := by
      exact_mod_cast h2
    exact Nat.le_of_mul_le_mul_left h4 he
  refine (ncrk_le F (Set.range Af) U V fun A hA u hu => ?_).trans (by omega)
  rw [map_alg_id]
  exact hc A hA u hu

end FieldInv

open FieldInv in
/-- **Lemma 2.1** (`lem:field-invariance`): `PR_F(M) = ncrk_F(L) = ncrk_{F̄}(L)`. -/
theorem lem_field_invariance : stmt_lem_field_invariance := by
  intro F _ n c b M
  have h1 : partitionRank M = ncrkOver F (Set.range fun j₀ => coef M (idx j₀)) :=
    le_antisymm (pr_le_ncrk M) (ncrk_le_pr F M)
  have h2 : ncrkOver F (Set.range fun j₀ => coef M (idx j₀)) =
      ncrkOver (AlgebraicClosure F) (Set.range fun j₀ => coef M (idx j₀)) :=
    le_antisymm (ncrk_le_ncrk_ext _) ((ncrk_le_pr (AlgebraicClosure F) M).trans (pr_le_ncrk M))
  exact ⟨h1, h2⟩

end MLNC
