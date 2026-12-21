import MLNC.Spec6
import MLNC.HigherId
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Roots

/-!
# Lemma 3.1(2): `r_Q + r_R ≤ r` and `ncrk_K(L) ≤ r + min(ncrk_K(Q(L)), ncrk_K(R(L)))`

*Ranks along a line.* A matrix `A` of rank `≥ s` satisfies `X A Y = I_s` for suitable `X`, `Y` (normal form of the
square matrix `(0, A; 0, 0)`). If `rank (A + t₀ D) ≥ s`, then `det (X (A + t D) Y)` is a polynomial in `t`
which does not vanish at `t₀`, so `rank (A + t D) ≥ s` for all but finitely many `t`.

*`r_Q + r_R ≤ r`.* Take `B₁, B₂ ∈ L` with `rank Q(B₁) = r_Q` and `rank R(B₂) = r_R`. On the line
`B₁ + t (B₂ - B₁) ⊆ L` both ranks are maximal for all but finitely many `t`; choose such a `t` (`K` is infinite).
By Lemma 3.1(1) at `k = 0`, `R(B) Q(B) = 0`, so `rank R(B) + rank Q(B) ≤ r`.

*Compressions.* By Lemma 3.1(1), `S(B) = 0`. A compression `(U₁, V₁)` of `Q(L)` gives the compression
`(0 ⊕ U₁, V₁ ⊕ 0)` of `L`, and a compression `(U₂, V₂)` of `R(L)` gives `(U₂ ⊕ K^b, K^r ⊕ V₂)`; their sizes are at
most `r` plus the sizes of the given ones.
-/

namespace MLNC

open Matrix Module

namespace HigherId2

variable {K : Type} [Field K]

/-- A matrix of rank `≥ s` contains an `s × s` identity after multiplication by suitable matrices. -/
theorem exists_mul_mul_eq_one {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) {s : ℕ} (hs : s ≤ A.rank) :
    ∃ (X : Matrix (Fin s) m K) (Y : Matrix n (Fin s) K), X * A * Y = 1 := by
  let A' : Matrix (m ⊕ n) (m ⊕ n) K := Matrix.fromBlocks 0 A 0 0
  have hsub : A'.submatrix Sum.inl Sum.inr = A := by
    ext i j
    rfl
  have hA' : s ≤ A'.rank := by
    have h := rank_submatrix_le A' Sum.inl Sum.inr
    rw [hsub] at h
    exact hs.trans h
  obtain ⟨V, U, e, -, -, hVU⟩ := Matrix.exists_rank_normal_form A'
  let ι : Fin s → m ⊕ n := fun k => e.symm (Sum.inl (Fin.castLE hA' k))
  refine ⟨Matrix.of fun k a => V (ι k) (Sum.inl a), Matrix.of fun b l => U (Sum.inr b) (ι l), ?_⟩
  have h1 : (V * A' * U).submatrix ι ι = 1 := by
    rw [hVU]
    ext k l
    simp [ι, Matrix.one_apply]
  rw [← h1]
  ext k l
  simp [A', Matrix.mul_apply, Fintype.sum_sum_type]

/-- Along a line `A + t D`, the rank stays `≥ s` for all but finitely many `t` once it is `≥ s` somewhere. -/
theorem finite_rank_lt {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A D : Matrix m n K) (t₀ : K) {s : ℕ} (hs : s ≤ (A + t₀ • D).rank) :
    {t : K | (A + t • D).rank < s}.Finite := by
  obtain ⟨X, Y, hXY⟩ := exists_mul_mul_eq_one (A + t₀ • D) hs
  let Mp : Matrix (Fin s) (Fin s) (Polynomial K) :=
    (X * A * Y).map (Polynomial.C : K →+* Polynomial K) +
      (Polynomial.X : Polynomial K) • (X * D * Y).map (Polynomial.C : K →+* Polynomial K)
  have hev : ∀ t : K, Mp.map (Polynomial.eval t) = X * (A + t • D) * Y := by
    intro t
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    ext i j
    simp only [Mp, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hdet : ∀ t : K, Polynomial.eval t Mp.det = (X * (A + t • D) * Y).det := by
    intro t
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom, hev]
  have hne : Mp.det ≠ 0 := by
    intro h
    have h0 := hdet t₀
    rw [h, Polynomial.eval_zero, hXY, Matrix.det_one] at h0
    exact zero_ne_one h0
  refine (Polynomial.finite_setOfPred_isRoot hne).subset fun t ht => ?_
  have ht' : (A + t • D).rank < s := ht
  show Polynomial.eval t Mp.det = 0
  by_contra hne'
  rw [hdet] at hne'
  have hu : IsUnit (X * (A + t • D) * Y) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne')
  have h1 := rank_of_isUnit _ hu
  rw [Fintype.card_fin] at h1
  have h2 : (X * (A + t • D) * Y).rank ≤ (A + t • D).rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  omega

/-- `r_Q + r_R ≤ r`. -/
theorem sup_add_sup_le [Infinite K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrank : ∀ M ∈ L, M.rank ≤ r) :
    sSup ((fun X : Matrix (Fin r) (Fin b) K => X.rank) ''
        ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _))) +
      sSup ((fun X : Matrix (Fin c) (Fin r) K => X.rank) ''
        ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _))) ≤ r := by
  have hQ := Nat.sSup_mem (s := (fun X : Matrix (Fin r) (Fin b) K => X.rank) ''
      ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)))
    ⟨_, ⟨_, ⟨_, hA, rfl⟩, rfl⟩⟩ ⟨r, by rintro _ ⟨X, -, rfl⟩; exact rank_le_height X⟩
  have hR := Nat.sSup_mem (s := (fun X : Matrix (Fin c) (Fin r) K => X.rank) ''
      ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _)))
    ⟨_, ⟨_, ⟨_, hA, rfl⟩, rfl⟩⟩ ⟨r, by rintro _ ⟨X, -, rfl⟩; exact rank_le_width X⟩
  obtain ⟨X₁, ⟨B₁, hB₁, hX₁⟩, hq⟩ := hQ
  obtain ⟨X₂, ⟨B₂, hB₂, hX₂⟩, hr⟩ := hR
  rw [← hq, ← hr]
  show X₁.rank + X₂.rank ≤ r
  have hX₁' : B₁.toBlocks₁₂ = X₁ := hX₁
  have hX₂' : B₂.toBlocks₂₁ = X₂ := hX₂
  subst hX₁' hX₂'
  have hf1 := finite_rank_lt B₁.toBlocks₁₂ (B₂.toBlocks₁₂ - B₁.toBlocks₁₂) 0
    (s := B₁.toBlocks₁₂.rank) (by rw [zero_smul, add_zero])
  have hf2 := finite_rank_lt B₁.toBlocks₂₁ (B₂.toBlocks₂₁ - B₁.toBlocks₂₁) 1
    (s := B₂.toBlocks₂₁.rank) (by rw [one_smul, add_sub_cancel])
  obtain ⟨t, ht⟩ := (hf1.union hf2).infinite_compl.nonempty
  have ht0 := (Set.mem_compl_iff _ _).mp ht
  have ht1 : ¬ (B₁.toBlocks₁₂ + t • (B₂.toBlocks₁₂ - B₁.toBlocks₁₂)).rank < B₁.toBlocks₁₂.rank :=
    fun h => ht0 (Set.mem_union_left _ h)
  have ht2 : ¬ (B₁.toBlocks₂₁ + t • (B₂.toBlocks₂₁ - B₁.toBlocks₂₁)).rank < B₂.toBlocks₂₁.rank :=
    fun h => ht0 (Set.mem_union_right _ h)
  have hB : B₁ + t • (B₂ - B₁) ∈ L := L.add_mem hB₁ (L.smul_mem t (L.sub_mem hB₂ hB₁))
  have hQB : (B₁ + t • (B₂ - B₁)).toBlocks₁₂ = B₁.toBlocks₁₂ + t • (B₂.toBlocks₁₂ - B₁.toBlocks₁₂) := by
    ext i j
    rfl
  have hRB : (B₁ + t • (B₂ - B₁)).toBlocks₂₁ = B₁.toBlocks₂₁ + t • (B₂.toBlocks₂₁ - B₁.toBlocks₂₁) := by
    ext i j
    rfl
  have hRQ : (B₁ + t • (B₂ - B₁)).toBlocks₂₁ * (B₁ + t • (B₂ - B₁)).toBlocks₁₂ = 0 := by
    have h := (lem_higher_id K r c b L hA hrank _ hB).2 0
    rwa [pow_zero, Matrix.mul_one] at h
  have hsum := Matrix.rank_add_rank_le_card_of_mul_eq_zero hRQ
  rw [Fintype.card_fin, hQB, hRB] at hsum
  omega

/-- Over `K` itself, `A.map (algebraMap K K) = A`. -/
theorem map_algebraMap_self {m n : Type} (A : Matrix m n K) : A.map (algebraMap K K) = A := by
  ext i j
  simp

/-- `ncrk_K` is attained by some compression. -/
theorem ncrk_spec {c b : ℕ} (L : Set (Matrix (Fin c) (Fin b) K)) :
    ∃ (U : Submodule K (Fin b → K)) (V : Submodule K (Fin c → K)),
      (∀ A ∈ L, ∀ u ∈ U, A *ᵥ u ∈ V) ∧ ncrkOver K L = finrank K V + (b - finrank K U) := by
  have hne : {s | ∃ (U : Submodule K (Fin b → K)) (V : Submodule K (Fin c → K)),
      (∀ A ∈ L, ∀ u ∈ U, (A.map (algebraMap K K)) *ᵥ u ∈ V) ∧ s = finrank K V + (b - finrank K U)}.Nonempty :=
    ⟨_, ⊥, ⊥, fun A _ u hu => by rw [(Submodule.mem_bot K).mp hu, Matrix.mulVec_zero]; exact zero_mem _, rfl⟩
  obtain ⟨U, V, hUV, hs⟩ := Nat.sInf_mem hne
  refine ⟨U, V, fun A hA u hu => ?_, hs⟩
  have h := hUV A hA u hu
  rwa [map_algebraMap_self] at h

/-- A compression of `L` with blocks indexed by sums gives an upper bound for `ncrk_K` of the reindexed `L`. -/
theorem ncrk_reindex_le {r c b : ℕ} (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (U : Submodule K (Fin r ⊕ Fin b → K)) (V : Submodule K (Fin r ⊕ Fin c → K))
    (hUV : ∀ B ∈ L, ∀ u ∈ U, B *ᵥ u ∈ V) :
    ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' L) ≤ finrank K V + (r + b - finrank K U) := by
  let eb := LinearEquiv.funCongrLeft K K (finSumFinEquiv : Fin r ⊕ Fin b ≃ Fin (r + b)).symm
  let ec := LinearEquiv.funCongrLeft K K (finSumFinEquiv : Fin r ⊕ Fin c ≃ Fin (r + c)).symm
  unfold ncrkOver
  apply Nat.sInf_le
  refine ⟨U.map (eb : (Fin r ⊕ Fin b → K) →ₗ[K] (Fin (r + b) → K)),
    V.map (ec : (Fin r ⊕ Fin c → K) →ₗ[K] (Fin (r + c) → K)), ?_, ?_⟩
  · intro A hA w hw
    obtain ⟨B, hB, rfl⟩ := hA
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
    refine Submodule.mem_map.mpr ⟨B *ᵥ u, hUV B hB u hu, ?_⟩
    show (B *ᵥ u) ∘ (finSumFinEquiv.symm : Fin (r + c) ≃ Fin r ⊕ Fin c) =
      (Matrix.reindex finSumFinEquiv finSumFinEquiv B).map (algebraMap K K) *ᵥ
        (u ∘ (finSumFinEquiv.symm : Fin (r + b) ≃ Fin r ⊕ Fin b))
    rw [map_algebraMap_self, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    have hu' : (u ∘ (finSumFinEquiv.symm : Fin (r + b) ≃ Fin r ⊕ Fin b)) ∘
        (finSumFinEquiv.symm : Fin (r + b) ≃ Fin r ⊕ Fin b).symm = u := by
      funext y
      simp
    rw [hu']
  · rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]

/-- Block form of `B *ᵥ (x, w)`. -/
theorem mulVec_sum {r c b : ℕ} (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (x : Fin r → K) (w : Fin b → K) :
    B *ᵥ (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin b) K K).symm (x, w) =
      (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin c) K K).symm
        (B.toBlocks₁₁ *ᵥ x + B.toBlocks₁₂ *ᵥ w, B.toBlocks₂₁ *ᵥ x + B.toBlocks₂₂ *ᵥ w) := by
  have h := Matrix.fromBlocks_mulVec B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂
    ((LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin b) K K).symm (x, w))
  rw [Matrix.fromBlocks_toBlocks] at h
  rw [h]
  funext y
  rcases y with a | i <;> rfl

/-- `finrank (p × q) = finrank p + finrank q` for submodules. -/
theorem finrank_prod' {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [FiniteDimensional K M] [FiniteDimensional K N] (p : Submodule K M) (q : Submodule K N) :
    finrank K (p.prod q) = finrank K p + finrank K q :=
  (Submodule.prodEquiv p q).finrank_eq.trans Module.finrank_prod

/-- `ncrk_K(L) ≤ r + ncrk_K(Q(L))` when `S = 0` on `L`. -/
theorem ncrk_le_Q {r c b : ℕ} (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) :
    ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' L) ≤
      r + ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' L) := by
  obtain ⟨U₁, V₁, hUV, hs⟩ := ncrk_spec ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' L)
  let Eb := (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin b) K K).symm
  let Ec := (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin c) K K).symm
  have h := ncrk_reindex_le L (((⊥ : Submodule K (Fin r → K)).prod U₁).map (Eb : _ →ₗ[K] _))
    ((V₁.prod (⊥ : Submodule K (Fin c → K))).map (Ec : _ →ₗ[K] _)) (by
      intro B hB u hu
      obtain ⟨⟨x, w⟩, hxw, rfl⟩ := Submodule.mem_map.mp hu
      rw [Submodule.mem_prod] at hxw
      have hx : x = 0 := (Submodule.mem_bot K).mp hxw.1
      subst hx
      refine Submodule.mem_map.mpr ⟨_, ?_, (mulVec_sum B 0 w).symm⟩
      rw [Submodule.mem_prod]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.mulVec_zero, zero_add]
        exact hUV _ ⟨B, hB, rfl⟩ w hxw.2
      · simp only [Matrix.mulVec_zero, zero_add, hS B hB, Matrix.zero_mulVec]
        exact zero_mem _)
  rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, finrank_prod', finrank_prod', finrank_bot,
    finrank_bot] at h
  rw [hs]
  omega

/-- `ncrk_K(L) ≤ r + ncrk_K(R(L))` when `S = 0` on `L`. -/
theorem ncrk_le_R {r c b : ℕ} (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) :
    ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' L) ≤
      r + ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' L) := by
  obtain ⟨U₂, V₂, hUV, hs⟩ := ncrk_spec ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' L)
  let Eb := (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin b) K K).symm
  let Ec := (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin c) K K).symm
  have h := ncrk_reindex_le L ((U₂.prod (⊤ : Submodule K (Fin b → K))).map (Eb : _ →ₗ[K] _))
    (((⊤ : Submodule K (Fin r → K)).prod V₂).map (Ec : _ →ₗ[K] _)) (by
      intro B hB u hu
      obtain ⟨⟨x, w⟩, hxw, rfl⟩ := Submodule.mem_map.mp hu
      rw [Submodule.mem_prod] at hxw
      refine Submodule.mem_map.mpr ⟨_, ?_, (mulVec_sum B x w).symm⟩
      rw [Submodule.mem_prod]
      refine ⟨Submodule.mem_top, ?_⟩
      simp only [hS B hB, Matrix.zero_mulVec, add_zero]
      exact hUV _ ⟨B, hB, rfl⟩ x hxw.1)
  rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, finrank_prod', finrank_prod', finrank_top,
    finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  rw [hs]
  omega

end HigherId2

open HigherId2

/-- **Lemma 3.1(2)**. -/
theorem lem_higher_id_2 : stmt_lem_higher_id_2 := by
  intro K _ _ r c b L hA hrank LQ LR
  have hS : ∀ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)), B.toBlocks₂₂ = 0 :=
    fun B hB => (lem_higher_id K r c b L hA hrank B hB).1
  refine ⟨sup_add_sup_le hA hrank, ?_⟩
  rcases le_total (ncrkOver K LQ) (ncrkOver K LR) with h | h
  · rw [min_eq_left h]
    exact ncrk_le_Q _ hS
  · rw [min_eq_right h]
    exact ncrk_le_R _ hS

end MLNC
