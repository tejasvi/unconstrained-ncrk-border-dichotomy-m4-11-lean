import MLNC.Spec8
import MLNC.HigherId2
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Digits.Defs

/-!
# The bound `ncrk_K(L) ≤ 2r − s_2(r)` over an infinite field

Put `f(r) = 2r − s_2(r)`; then `f(r) = r + f(⌊r/2⌋)` and `f` is monotone. We work with compressions of matrix sets
indexed by arbitrary finite types: `S` has a compression of size `≤ k` if some `U ⊆ K^n`, `V ⊆ K^m` satisfy
`A U ⊆ V` for all `A ∈ S` and `dim V + codim U ≤ k`. If `Pl P = 1`, `Q Qr = 1` and `P S Q ⊆ S'`, a compression
`(U', V')` of `S'` gives the compression `(Qr⁻¹ U', Pl V')` of `S`, which is no larger.

By strong induction on `r`: if every `M ∈ L` has rank `< r`, use `r − 1`. Otherwise take `A ∈ L` of rank `r`; with
invertible `V, U` putting the square matrix `(0, A; 0, 0)` into normal form we get `P, Q` with one-sided inverses
and `P A Q = diag(I_r, 0)`. The space `P L Q` contains `diag(I_r, 0)` and has ranks `≤ r`, so Lemma 3.1(2) gives
`ncrk ≤ r + min(ncrk Q(PLQ), ncrk R(PLQ))` with `r_Q + r_R ≤ r`; the smaller of `r_Q, r_R` is `≤ ⌊r/2⌋ < r`, and the
induction hypothesis bounds the corresponding term by `f(⌊r/2⌋)`.
-/

namespace MLNC

open Matrix Module

namespace Popcount

variable {K : Type} [Field K]

/-- `f(r) = 2r − s_2(r)`. -/
def popf (r : ℕ) : ℕ := 2 * r - (Nat.digits 2 r).sum

theorem popf_rec (n : ℕ) : popf n = n + popf (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [popf]
  · unfold popf
    rw [Nat.digits_def' (by norm_num : 1 < 2) hn, List.sum_cons]
    have h1 := Nat.digit_sum_le 2 (n / 2)
    have h2 := Nat.div_add_mod n 2
    have h3 := Nat.mod_lt n (by norm_num : 2 > 0)
    omega

theorem popf_mono : ∀ n m : ℕ, m ≤ n → popf m ≤ popf n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hmn
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.le_zero.mp hmn]
    · rw [popf_rec m, popf_rec n]
      have := ih (n / 2) (Nat.div_lt_self hn (by norm_num)) (m / 2) (Nat.div_le_div_right hmn)
      omega

/-- `S` has a compression of size at most `k`: subspaces `U ⊆ K^n`, `V ⊆ K^m` with `A U ⊆ V` for all `A ∈ S` and
`dim V + codim U ≤ k`. -/
def HasComp {m n : Type} [Fintype m] [Fintype n] (S : Set (Matrix m n K)) (k : ℕ) : Prop :=
  ∃ (U : Submodule K (n → K)) (V : Submodule K (m → K)), (∀ A ∈ S, ∀ u ∈ U, A *ᵥ u ∈ V) ∧
    finrank K V + (Fintype.card n - finrank K U) ≤ k

theorem HasComp.mono {m n : Type} [Fintype m] [Fintype n] {S : Set (Matrix m n K)} {k k' : ℕ}
    (h : HasComp S k) (hk : k ≤ k') : HasComp S k' := by
  obtain ⟨U, V, hUV, h⟩ := h
  exact ⟨U, V, hUV, h.trans hk⟩

theorem hasComp_ncrk {c b : ℕ} (S : Set (Matrix (Fin c) (Fin b) K)) : HasComp S (ncrkOver K S) := by
  obtain ⟨U, V, hUV, hs⟩ := HigherId2.ncrk_spec S
  refine ⟨U, V, hUV, ?_⟩
  rw [Fintype.card_fin]
  exact hs.symm.le

theorem ncrk_le_of_hasComp {c b k : ℕ} (S : Set (Matrix (Fin c) (Fin b) K)) (h : HasComp S k) :
    ncrkOver K S ≤ k := by
  obtain ⟨U, V, hUV, hk⟩ := h
  rw [Fintype.card_fin] at hk
  have hmem : finrank K V + (b - finrank K U) ∈ {s | ∃ (U : Submodule K (Fin b → K)) (V : Submodule K (Fin c → K)),
      (∀ A ∈ S, ∀ u ∈ U, (A.map (algebraMap K K)) *ᵥ u ∈ V) ∧ s = finrank K V + (b - finrank K U)} :=
    ⟨U, V, fun A hA u hu => by rw [HigherId2.map_algebraMap_self]; exact hUV A hA u hu, rfl⟩
  exact (Nat.sInf_le hmem).trans hk

theorem hasComp_rows {m n : Type} [Fintype m] [Fintype n] (S : Set (Matrix m n K)) :
    HasComp S (Fintype.card m) :=
  ⟨⊤, ⊤, fun _ _ _ _ => Submodule.mem_top, by
    rw [finrank_top, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    omega⟩

theorem hasComp_cols {m n : Type} [Fintype m] [Fintype n] (S : Set (Matrix m n K)) :
    HasComp S (Fintype.card n) :=
  ⟨⊥, ⊥, fun A _ u hu => by rw [(Submodule.mem_bot K).mp hu, Matrix.mulVec_zero]; exact zero_mem _, by
    rw [finrank_bot, finrank_bot]
    omega⟩

/-- The codimension of a preimage is at most the codimension of the subspace. -/
theorem codim_comap_le {n n' : Type} [Fintype n] [Fintype n'] (g : (n → K) →ₗ[K] (n' → K))
    (W : Submodule K (n' → K)) :
    Fintype.card n - finrank K (W.comap g) ≤ Fintype.card n' - finrank K W := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (W.mkQ ∘ₗ g)
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, Module.finrank_fintype_fun_eq_card] at h1
  have h2 := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fintype_fun_eq_card] at h2
  have h3 := Submodule.finrank_le (LinearMap.range (W.mkQ ∘ₗ g))
  omega

/-- Compressions pull back along `M ↦ P M Q` when `P` has a left and `Q` a right inverse. -/
theorem HasComp.of_mul {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq m]
    [DecidableEq n] {S : Set (Matrix m n K)} {S' : Set (Matrix m' n' K)} {k : ℕ}
    (P : Matrix m' m K) (Q : Matrix n n' K) (Pl : Matrix m m' K) (Qr : Matrix n' n K)
    (hP : Pl * P = 1) (hQ : Q * Qr = 1) (hS : ∀ M ∈ S, P * M * Q ∈ S') (h : HasComp S' k) :
    HasComp S k := by
  obtain ⟨U', V', hUV, hk⟩ := h
  refine ⟨U'.comap Qr.mulVecLin, V'.map Pl.mulVecLin, fun M hM u hu => ?_, ?_⟩
  · have hu' : Qr *ᵥ u ∈ U' := hu
    have hM' := hUV _ (hS M hM) _ hu'
    have he : M *ᵥ u = Pl *ᵥ ((P * M * Q) *ᵥ (Qr *ᵥ u)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Pl * P * M), hQ, Matrix.mul_one, hP,
        Matrix.one_mul]
    rw [he]
    exact Submodule.mem_map_of_mem hM'
  · have h1 := Submodule.finrank_map_le Pl.mulVecLin V'
    have h2 := codim_comap_le Qr.mulVecLin U'
    omega

theorem submatrix_mul_mul {l m n o l' o' : Type} [Fintype m] [Fintype n] (P : Matrix l m K) (M : Matrix m n K)
    (Q : Matrix n o K) (e₁ : l' → l) (e₂ : o' → o) :
    (P * M * Q).submatrix e₁ e₂ = P.submatrix e₁ id * M * Q.submatrix id e₂ := by
  rw [Matrix.submatrix_mul (P * M) Q e₁ id e₂ Function.bijective_id,
    Matrix.submatrix_mul P M e₁ id id Function.bijective_id, Matrix.submatrix_id_id]

/-- Rank normal form of a rectangular matrix, with one-sided inverses of the transforming matrices. -/
theorem normal_form {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n K) :
    ∃ (ρ c' : ℕ) (P : Matrix (Fin ρ ⊕ Fin c') m K) (Q : Matrix n (Fin ρ ⊕ Fin c') K)
      (Pl : Matrix m (Fin ρ ⊕ Fin c') K) (Qr : Matrix (Fin ρ ⊕ Fin c') n K),
      ρ = A.rank ∧ Pl * P = 1 ∧ Q * Qr = 1 ∧ P * A * Q = Matrix.fromBlocks 1 0 0 0 := by
  let E₁ : Matrix (m ⊕ n) m K := Matrix.fromRows 1 0
  let E₁' : Matrix m (m ⊕ n) K := Matrix.fromCols 1 0
  let E₂ : Matrix n (m ⊕ n) K := Matrix.fromCols 0 1
  let E₂' : Matrix (m ⊕ n) n K := Matrix.fromRows 0 1
  have h1 : E₁' * E₁ = 1 := by
    simp only [E₁, E₁', Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have h2 : E₂ * E₂' = 1 := by
    simp only [E₂, E₂', Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, zero_add]
  obtain ⟨V, U, e, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form (E₁ * A * E₂)
  have hVd := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hUd := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hρ : (E₁ * A * E₂).rank = A.rank := by
    refine le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_
    have hA : E₁' * (E₁ * A * E₂) * E₂' = A := by
      simp only [Matrix.mul_assoc]
      rw [h2, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    calc A.rank = (E₁' * (E₁ * A * E₂) * E₂').rank := by rw [hA]
      _ ≤ (E₁ * A * E₂).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine ⟨_, _, (V * E₁).submatrix e.symm id, (E₂ * U).submatrix id e.symm, (E₁' * V⁻¹).submatrix id e.symm,
    (U⁻¹ * E₂').submatrix e.symm id, hρ, ?_, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, Matrix.mul_assoc, ← Matrix.mul_assoc V⁻¹,
      Matrix.nonsing_inv_mul V hVd, Matrix.one_mul, h1]
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      Matrix.mul_nonsing_inv U hUd, Matrix.one_mul, h2]
  · rw [← submatrix_mul_mul, show V * E₁ * A * (E₂ * U) = V * (E₁ * A * E₂) * U by simp only [Matrix.mul_assoc],
      hVU]
    ext i j
    simp

/-- A block space of rank `≤ s ≤ ⌊ρ/2⌋` with `ρ` rows or columns has `ncrk_K ≤ f(⌊ρ/2⌋)`, given the bound below `ρ`. -/
theorem sub_bound {ρ p q s : ℕ}
    (ih : ∀ s' < ρ, ∀ L' : Submodule K (Matrix (Fin p) (Fin q) K), (∀ M ∈ L', M.rank ≤ s') →
      HasComp (L' : Set (Matrix (Fin p) (Fin q) K)) (popf s'))
    (hpq : min p q ≤ ρ) (hs : s ≤ ρ / 2) (L' : Submodule K (Matrix (Fin p) (Fin q) K))
    (hL' : ∀ M ∈ L', M.rank ≤ s) : ncrkOver K (L' : Set (Matrix (Fin p) (Fin q) K)) ≤ popf (ρ / 2) := by
  rcases Nat.eq_zero_or_pos ρ with h0 | h0
  · have h1 := ncrk_le_of_hasComp _ (hasComp_rows (L' : Set (Matrix (Fin p) (Fin q) K)))
    have h2 := ncrk_le_of_hasComp _ (hasComp_cols (L' : Set (Matrix (Fin p) (Fin q) K)))
    rw [Fintype.card_fin] at h1 h2
    omega
  · have h := ncrk_le_of_hasComp _ (ih s (by omega) L' hL')
    exact h.trans (popf_mono (ρ / 2) s hs)

/-- The bound `f(r)` for subspaces of rank `≤ r`, for matrices indexed by arbitrary finite types. -/
theorem main [Infinite K] (r : ℕ) : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (L : Submodule K (Matrix α β K)), (∀ M ∈ L, M.rank ≤ r) → HasComp (L : Set (Matrix α β K)) (popf r) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro α β _ _ _ _ L hL
  by_cases hex : ∃ A ∈ L, A.rank = r
  swap
  · have hr0 : r ≠ 0 := by
      rintro rfl
      exact hex ⟨0, L.zero_mem, Matrix.rank_zero⟩
    refine (ih (r - 1) (by omega) L fun M hM => ?_).mono (popf_mono r (r - 1) (by omega))
    have h1 := hL M hM
    have h2 : M.rank ≠ r := fun h => hex ⟨M, hM, h⟩
    omega
  obtain ⟨A, hA, hAr⟩ := hex
  obtain ⟨ρ, c', P, Q, Pl, Qr, hρ, hPl, hQr, hPAQ⟩ := normal_form A
  have hρr : ρ = r := hρ.trans hAr
  let Φ : Matrix α β K →ₗ[K] Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K :=
    { toFun := fun M => P * M * Q
      map_add' := fun M N => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a M => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  let L₂ := L.map Φ
  have hA₂ : Matrix.fromBlocks 1 0 0 0 ∈ L₂ := Submodule.mem_map.mpr ⟨A, hA, hPAQ⟩
  have hrank₂ : ∀ M ∈ L₂, M.rank ≤ ρ := by
    intro M' hM'
    obtain ⟨M, hM, rfl⟩ := Submodule.mem_map.mp hM'
    have h1 : (P * M * Q).rank ≤ M.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    have h2 := hL M hM
    show (P * M * Q).rank ≤ ρ
    omega
  have H := lem_higher_id_2 K ρ c' c' L₂ hA₂ hrank₂
  have H1 : sSup ((fun X : Matrix (Fin ρ) (Fin c') K => X.rank) ''
        ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _))) +
      sSup ((fun X : Matrix (Fin c') (Fin ρ) K => X.rank) ''
        ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _))) ≤ ρ := H.1
  have H2 : ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L₂ : Set _)) ≤
      ρ + min (ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _)))
        (ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _))) := H.2
  set sQ := sSup ((fun X : Matrix (Fin ρ) (Fin c') K => X.rank) ''
    ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _))) with hsQ
  set sR := sSup ((fun X : Matrix (Fin c') (Fin ρ) K => X.rank) ''
    ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _))) with hsR
  let TQ : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K →ₗ[K] Matrix (Fin ρ) (Fin c') K :=
    { toFun := fun B => B.toBlocks₁₂, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let TR : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K →ₗ[K] Matrix (Fin c') (Fin ρ) K :=
    { toFun := fun B => B.toBlocks₂₁, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hTQ : ((L₂.map TQ : Submodule K _) : Set (Matrix (Fin ρ) (Fin c') K)) =
      (fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _) := rfl
  have hTR : ((L₂.map TR : Submodule K _) : Set (Matrix (Fin c') (Fin ρ) K)) =
      (fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _) := rfl
  have hbQ : BddAbove ((fun X : Matrix (Fin ρ) (Fin c') K => X.rank) ''
      ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _))) :=
    ⟨ρ, by rintro _ ⟨X, -, rfl⟩; exact rank_le_height X⟩
  have hbR : BddAbove ((fun X : Matrix (Fin c') (Fin ρ) K => X.rank) ''
      ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _))) :=
    ⟨ρ, by rintro _ ⟨X, -, rfl⟩; exact rank_le_width X⟩
  have hQrk : ∀ X ∈ L₂.map TQ, X.rank ≤ sQ := fun X hX => le_csSup hbQ ⟨X, hX, rfl⟩
  have hRrk : ∀ X ∈ L₂.map TR, X.rank ≤ sR := fun X hX => le_csSup hbR ⟨X, hX, rfl⟩
  have ihF : ∀ {p q : ℕ}, ∀ s' < ρ, ∀ L' : Submodule K (Matrix (Fin p) (Fin q) K), (∀ M ∈ L', M.rank ≤ s') →
      HasComp (L' : Set (Matrix (Fin p) (Fin q) K)) (popf s') :=
    fun s' hs' L' hL' => ih s' (by omega) L' hL'
  have hmin : min (ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) ''
      (L₂ : Set _))) (ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) ''
      (L₂ : Set _))) ≤ popf (ρ / 2) := by
    rcases le_total sQ sR with h | h
    · refine (min_le_left _ _).trans ?_
      rw [← hTQ]
      exact sub_bound ihF (min_le_left _ _) (by omega) _ hQrk
    · refine (min_le_right _ _).trans ?_
      rw [← hTR]
      exact sub_bound ihF (min_le_right _ _) (by omega) _ hRrk
  have hfin : ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L₂ : Set _)) ≤ popf r := by
    rw [← hρr, popf_rec ρ]
    omega
  have hS₂ := (hasComp_ncrk ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L₂ : Set _))).mono hfin
  refine HasComp.of_mul (P.submatrix (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm id)
    (Q.submatrix id (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm)
    (Pl.submatrix id (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm)
    (Qr.submatrix (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm id) ?_ ?_ ?_ hS₂
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hPl]
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hQr]
  · intro M hM
    refine ⟨P * M * Q, Submodule.mem_map.mpr ⟨M, hM, rfl⟩, ?_⟩
    show Matrix.reindex finSumFinEquiv finSumFinEquiv (P * M * Q) = _
    rw [Matrix.reindex_apply, submatrix_mul_mul]

end Popcount

open Popcount

/-- **`ncrk_K(L) ≤ 2r − s_2(r)`** over an infinite field. -/
theorem ncrk_popcount_inf : stmt_ncrk_popcount_inf := by
  intro K _ _ c b r L hL
  exact ncrk_le_of_hasComp _ (main r L hL)

end MLNC
