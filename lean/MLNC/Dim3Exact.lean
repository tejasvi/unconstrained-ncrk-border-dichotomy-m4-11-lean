import MLNC.Spec5
import MLNC.Blowup
import MLNC.FieldInv

/-!
# Theorem 1.4(2), exactness: `crk(L) = r` and `ncrk(L) = ncrk_{F̄}(L) = ⌊3r/2⌋` with three generators

Write `r = 2k + ε`, `ε ∈ {0, 1}`, and `Alt_3(u, s, t) = [[0, u, s], [−u, 0, t], [−s, −t, 0]]` (a relabelling of
the paper's `Alt_3`, spanning the same space of skew-symmetric `3 × 3` matrices). The linear matrix
`M = (Alt_3(u, s, t) ⊗ I_k) ⊕ u I_ε` (`Mk`, rows and columns `Fin 3 × Fin k ⊕ Fin ε`) has:

* `crk(M) = 2k + ε`: over `F(x)`, `Alt_3 = C D` with `C` of size `3 × 2` and `D = [[1, 0, −t/u], [0, 1, s/u]]`, so the
  generic matrix factors through `2k + ε` coordinates; and rows/columns `1, 2` of each block give the invertible
  matrix `[[0, u], [−u, 0]]^{⊕ k} ⊕ u I_ε`.
* `PR_F(M) = 3k + ε`: `≤` by its `3k + ε` rows; `≥` by the blow-up inequality with `k_1 = 2` and
  `(u, s, t) ↦ (I_2, S_{−1}, S_1)`: after reordering, `Φ(M) = B^{⊕ k} ⊕ I_{2ε}` with an integer `6 × 6` matrix `B`
  with integer inverse, so `rank Φ(M) = 2(3k + ε)`.
* By Lemma 2.1, `ncrk_{F̄}(L) = PR_F(M) = 3k + ε = ⌊3r/2⌋`.
-/

namespace MLNC

open Matrix Finset

namespace Dim3

variable (F : Type) [Field F]

/-- The row and column index `Fin 3 × Fin k ⊕ Fin ε`. -/
abbrev Ix (k ε : ℕ) := Fin 3 × Fin k ⊕ Fin ε

/-- The coefficient of `x_{1,v}` in the entry `(x, y)` of `Alt_3(x_{1,0}, x_{1,1}, x_{1,2})`. -/
def altZ : Fin 3 → Fin 3 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![1, 0, 0], ![0, 1, 0]], ![![-1, 0, 0], ![0, 0, 0], ![0, 0, 1]],
    ![![0, -1, 0], ![0, 0, -1], ![0, 0, 0]]]

/-- The matrices `T_{1,v}`: `I_2`, `S_{−1}`, `S_1`. -/
def TZ : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![![![1, 0], ![0, 1]], ![![0, 1], ![0, 0]], ![![0, 0], ![1, 0]]]

/-- The blow-up `B = ∑_v Alt_3^{(v)} ⊗ T_{1,v}` of `Alt_3`. -/
def BZ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℤ := fun xr yc => ∑ v, altZ xr.1 yc.1 v * TZ v xr.2 yc.2

/-- The inverse of `B`. -/
def binv : Fin 3 → Fin 2 → Fin 3 → Fin 2 → ℤ :=
  ![![![![0, 0], ![-1, 0], ![0, 0]], ![![0, 0], ![0, 0], ![-1, 0]]],
    ![![![0, 0], ![0, 0], ![0, -1]], ![![0, 1], ![0, 0], ![0, 0]]],
    ![![![0, 0], ![0, 1], ![-1, 0]], ![![1, 0], ![0, 0], ![0, 1]]]]

/-- The inverse of `B` as a matrix. -/
def BinvZ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℤ := fun xr yc => binv xr.1 xr.2 yc.1 yc.2

theorem BZ_mul : BZ * BinvZ = 1 := by decide

/-- `B` over `F`. -/
def BF : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) F := BZ.map (Int.castRingHom F)

/-- `B⁻¹` over `F`. -/
def BinvF : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) F := BinvZ.map (Int.castRingHom F)

theorem BF_mul : BF F * BinvF F = 1 := by
  have h := congrArg (Int.castRingHom F).mapMatrix BZ_mul
  rwa [map_mul, map_one] at h

/-- The `ℳ_1`-matrix `M = (Alt_3(u, s, t) ⊗ I_k) ⊕ u I_ε`. -/
def Mk (k ε : ℕ) : MdMatrix F (fun _ : Fin 1 => 3) (Ix k ε) (Ix k ε) :=
  fun a b j => fromBlocks (blockDiagonal fun _ : Fin k => Matrix.of fun x y : Fin 3 => (altZ x y (j 0) : F)) 0 0
    (if j 0 = 0 then (1 : Matrix (Fin ε) (Fin ε) F) else 0) a b

theorem sum_fin1 {R : Type} [AddCommMonoid R] (f : (Fin 1 → Fin 3) → R) : ∑ j, f j = ∑ v, f fun _ => v :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun j => by
    show f j = f fun _ => j default
    congr 1
    funext i
    rw [Subsingleton.elim i default]

/-! ### Partition rank -/

/-- The matrices `T_{1,v}` over `F`. -/
def Tm : (i : Fin 1) → Fin 3 → Matrix (Fin 2) (Fin 2) F := fun _ v => (TZ v).map (Int.castRingHom F)

theorem TZ_zero : TZ 0 = 1 := by decide

theorem Tm_zero : Tm F 0 0 = 1 := by
  show (TZ 0).map (Int.castRingHom F) = 1
  rw [TZ_zero]
  exact map_one (Int.castRingHom F).mapMatrix

theorem blowup_apply {α β : Type} [Fintype α] [Fintype β] (M : MdMatrix F (fun _ : Fin 1 => 3) α β)
    (T : (i : Fin 1) → Fin 3 → Matrix (Fin 2) (Fin 2) F) (a : α) (b : β) (r c : Fin 1 → Fin 2) :
    blowup M (fun _ => 2) T (a, r) (b, c) = ∑ v, M a b (fun _ => v) * T 0 v (r 0) (c 0) := by
  show ∑ j, M a b j * ∏ i, T i (j i) (r i) (c i) = _
  rw [sum_fin1 fun j => M a b j * ∏ i, T i (j i) (r i) (c i)]
  simp only [Fin.prod_univ_one]

/-- Reordering the rows of the blow-up: `((x, p), r) ↦ ((x, r), p)`. -/
def eB (k ε : ℕ) : Ix k ε × (Fin 1 → Fin 2) ≃ (Fin 3 × Fin 2) × Fin k ⊕ Fin ε × (Fin 1 → Fin 2) where
  toFun z := match z with
    | (Sum.inl (x, p), r) => Sum.inl ((x, r 0), p)
    | (Sum.inr a, r) => Sum.inr (a, r)
  invFun w := match w with
    | Sum.inl ((x, r), p) => (Sum.inl (x, p), fun _ => r)
    | Sum.inr (a, r) => (Sum.inr a, r)
  left_inv z := by
    rcases z with ⟨⟨x, p⟩ | a, r⟩
    · show (Sum.inl (x, p), fun _ => r 0) = (Sum.inl (x, p), r)
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
    · rfl
  right_inv w := by
    rcases w with ⟨⟨x, r⟩, p⟩ | ⟨a, r⟩ <;> rfl

theorem reindex_blowup (k ε : ℕ) :
    reindex (eB k ε) (eB k ε) (blowup (Mk F k ε) (fun _ => 2) (Tm F)) =
      fromBlocks (blockDiagonal fun _ : Fin k => BF F) 0 0 1 := by
  ext i j
  rcases i with ⟨⟨x, r⟩, p⟩ | ⟨a, r⟩ <;> rcases j with ⟨⟨y, c⟩, q⟩ | ⟨b, c⟩
  · show blowup (Mk F k ε) (fun _ => 2) (Tm F) (Sum.inl (x, p), fun _ => r) (Sum.inl (y, q), fun _ => c) = _
    rw [blowup_apply]
    by_cases hpq : p = q
    · subst hpq
      simp [Mk, Tm, BF, BZ, blockDiagonal_apply]
    · simp [Mk, blockDiagonal_apply, hpq]
  · show blowup (Mk F k ε) (fun _ => 2) (Tm F) (Sum.inl (x, p), fun _ => r) (Sum.inr b, c) = _
    rw [blowup_apply]
    simp [Mk]
  · show blowup (Mk F k ε) (fun _ => 2) (Tm F) (Sum.inr a, r) (Sum.inl (y, q), fun _ => c) = _
    rw [blowup_apply]
    simp [Mk]
  · show blowup (Mk F k ε) (fun _ => 2) (Tm F) (Sum.inr a, r) (Sum.inr b, c) =
      (1 : Matrix (Fin ε × (Fin 1 → Fin 2)) (Fin ε × (Fin 1 → Fin 2)) F) (a, r) (b, c)
    rw [blowup_apply, Fin.sum_univ_three]
    by_cases hab : a = b
    · subst hab
      by_cases h0 : r 0 = c 0
      · obtain rfl : r = c := funext fun i => by rw [Subsingleton.elim i 0]; exact h0
        simp [Mk, Tm_zero]
      · rw [Matrix.one_apply_ne fun h => h0 (congrArg (fun z : Fin ε × (Fin 1 → Fin 2) => z.2 0) h)]
        simp [Mk, Tm_zero, Matrix.one_apply_ne h0]
    · rw [Matrix.one_apply_ne fun h => hab (Prod.ext_iff.mp h).1]
      simp [Mk, Matrix.one_apply_ne hab]

theorem rank_blowup (k ε : ℕ) : (blowup (Mk F k ε) (fun _ => 2) (Tm F)).rank = 2 * (3 * k + ε) := by
  rw [← rank_reindex (eB k ε) (eB k ε), reindex_blowup]
  have h1 : (blockDiagonal fun _ : Fin k => (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) F)) = 1 :=
    blockDiagonal_one
  have hmul : fromBlocks (blockDiagonal fun _ : Fin k => BF F) 0 0 (1 : Matrix (Fin ε × (Fin 1 → Fin 2))
      (Fin ε × (Fin 1 → Fin 2)) F) * fromBlocks (blockDiagonal fun _ : Fin k => BinvF F) 0 0 1 = 1 := by
    rw [fromBlocks_multiply]
    simp only [← blockDiagonal_mul, BF_mul, h1, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
      fromBlocks_one]
  rw [rank_of_isUnit _ ⟨⟨_, _, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ]
  ring

theorem partitionRank_Mk (k ε : ℕ) : partitionRank (Mk F k ε) = 3 * k + ε := by
  apply le_antisymm
  · obtain ⟨P, hP, hM⟩ := Blowup.rowDecomp (Mk F k ε)
    have h := Nat.sInf_le (s := {R | ∃ P : Fin R → MdMatrix F (fun _ : Fin 1 => 3) (Ix k ε) (Ix k ε),
      (∀ l, IsPR1 (P l)) ∧ Mk F k ε = ∑ l, P l}) ⟨P, hP, hM⟩
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact h
  · have h := thm_blowup F 1 (fun _ => 3) (Ix k ε) (Ix k ε) (Mk F k ε) (fun _ => 2) (Tm F)
    rw [rank_blowup] at h
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h
    omega

/-! ### Commutative rank -/

/-- The rational function field `F(u, s, t)`. -/
abbrev Fx := FractionRing (MvPolynomial ((_ : Fin 1) × Fin 3) F)

/-- The variable `x_{1,v}` in `F(x)`. -/
noncomputable def xs (v : Fin 3) : Fx F :=
  algebraMap (MvPolynomial ((_ : Fin 1) × Fin 3) F) (Fx F) (MvPolynomial.X ⟨0, v⟩)

/-- The constants `F → F(x)`. -/
noncomputable def cst : F →+* Fx F := (algebraMap (MvPolynomial ((_ : Fin 1) × Fin 3) F) (Fx F)).comp MvPolynomial.C

theorem xs_ne_zero (v : Fin 3) : xs F v ≠ 0 := by
  intro h
  exact MvPolynomial.X_ne_zero _ ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 h)

theorem generic_apply {α β : Type} [Fintype α] [Fintype β] (M : MdMatrix F (fun _ : Fin 1 => 3) α β) (a : α)
    (b : β) : generic M a b = ∑ v, cst F (M a b fun _ => v) * xs F v := by
  simp only [generic, map_sum, map_mul]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun j => ?_
  simp only [Fin.prod_univ_one]
  have hj : (fun _ : Fin 1 => j default) = j := funext fun i => by rw [Subsingleton.elim i default]
  show _ = cst F (M a b fun _ => j default) * xs F (j default)
  rw [hj]
  rfl

/-- `Alt_3(u, s, t)` over `F(x)`. -/
noncomputable def AltG : Matrix (Fin 3) (Fin 3) (Fx F) := fun x y => ∑ v, cst F (altZ x y v : F) * xs F v

theorem generic_Mk (k ε : ℕ) :
    generic (Mk F k ε) = fromBlocks (blockDiagonal fun _ : Fin k => AltG F) 0 0 (diagonal fun _ => xs F 0) := by
  ext a b
  rw [generic_apply]
  rcases a with ⟨x, p⟩ | a <;> rcases b with ⟨y, q⟩ | b
  · by_cases hpq : p = q
    · subst hpq
      simp [Mk, AltG, blockDiagonal_apply]
    · simp [Mk, blockDiagonal_apply, hpq]
  · simp [Mk]
  · simp [Mk]
  · by_cases hab : a = b
    · subst hab
      simp [Mk, Fin.sum_univ_three]
    · simp [Mk, Fin.sum_univ_three, Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]

/-- The factor `C` of `Alt_3 = C D`. -/
noncomputable def Cm : Matrix (Fin 3) (Fin 2) (Fx F) := !![0, xs F 0; -xs F 0, 0; -xs F 1, -xs F 2]

/-- The factor `D` of `Alt_3 = C D`. -/
noncomputable def Dm : Matrix (Fin 2) (Fin 3) (Fx F) := !![1, 0, -(xs F 2 / xs F 0); 0, 1, xs F 1 / xs F 0]

theorem Cm_mul_Dm : Cm F * Dm F = AltG F := by
  have hu := xs_ne_zero F 0
  ext x y
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases x <;> fin_cases y <;> simp [Cm, Dm, AltG, altZ, Fin.sum_univ_three]
  all_goals field_simp
  all_goals ring

/-- Rows `1, 2` of a block. -/
noncomputable def Ps : Matrix (Fin 2) (Fin 3) (Fx F) := !![1, 0, 0; 0, 1, 0]

/-- Columns `1, 2` of a block. -/
noncomputable def Qs : Matrix (Fin 3) (Fin 2) (Fx F) := !![1, 0; 0, 1; 0, 0]

/-- `[[0, u], [−u, 0]]`. -/
noncomputable def W2 : Matrix (Fin 2) (Fin 2) (Fx F) := !![0, xs F 0; -xs F 0, 0]

/-- `[[0, u], [−u, 0]]⁻¹`. -/
noncomputable def W2inv : Matrix (Fin 2) (Fin 2) (Fx F) := !![0, -(xs F 0)⁻¹; (xs F 0)⁻¹, 0]

theorem Ps_Alt_Qs : Ps F * AltG F * Qs F = W2 F := by
  ext x y
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases x <;> fin_cases y <;> simp [Ps, Qs, W2, AltG, altZ, Fin.sum_univ_three]

theorem W2_mul : W2 F * W2inv F = 1 := by
  have hu := xs_ne_zero F 0
  ext x y
  fin_cases x <;> fin_cases y <;> simp [W2, W2inv, Matrix.mul_apply, Fin.sum_univ_two, hu]

theorem commRank_Mk (k ε : ℕ) : commRank (Mk F k ε) = 2 * k + ε := by
  unfold commRank
  rw [generic_Mk]
  apply le_antisymm
  · have hf : fromBlocks (blockDiagonal fun _ : Fin k => AltG F) 0 0 (diagonal fun _ : Fin ε => xs F 0) =
        fromBlocks (blockDiagonal fun _ : Fin k => Cm F) 0 0 (diagonal fun _ : Fin ε => xs F 0) *
          fromBlocks (blockDiagonal fun _ : Fin k => Dm F) 0 0 1 := by
      rw [fromBlocks_multiply]
      simp only [← blockDiagonal_mul, Cm_mul_Dm, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.mul_one]
    rw [hf]
    refine (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans_eq ?_)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  · set G := fromBlocks (blockDiagonal fun _ : Fin k => AltG F) 0 0 (diagonal fun _ : Fin ε => xs F 0)
    have hW : fromBlocks (blockDiagonal fun _ : Fin k => Ps F) 0 0 (1 : Matrix (Fin ε) (Fin ε) (Fx F)) * G *
        fromBlocks (blockDiagonal fun _ : Fin k => Qs F) 0 0 1 =
          fromBlocks (blockDiagonal fun _ : Fin k => W2 F) 0 0 (diagonal fun _ : Fin ε => xs F 0) := by
      simp only [G, fromBlocks_multiply, ← blockDiagonal_mul, Ps_Alt_Qs, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        zero_add, Matrix.mul_one, Matrix.one_mul]
    have h1 : (blockDiagonal fun _ : Fin k => (1 : Matrix (Fin 2) (Fin 2) (Fx F))) = 1 := blockDiagonal_one
    have hinv : fromBlocks (blockDiagonal fun _ : Fin k => W2 F) 0 0 (diagonal fun _ : Fin ε => xs F 0) *
        fromBlocks (blockDiagonal fun _ : Fin k => W2inv F) 0 0 (diagonal fun _ : Fin ε => (xs F 0)⁻¹) = 1 := by
      rw [fromBlocks_multiply]
      simp only [← blockDiagonal_mul, W2_mul, h1, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        diagonal_mul_diagonal, mul_inv_cancel₀ (xs_ne_zero F 0), diagonal_one, fromBlocks_one]
    have hr : (fromBlocks (blockDiagonal fun _ : Fin k => W2 F) 0 0 (diagonal fun _ : Fin ε => xs F 0)).rank =
        Fintype.card (Fin 2 × Fin k ⊕ Fin ε) := rank_of_isUnit _ ⟨⟨_, _, hinv, mul_eq_one_comm.mp hinv⟩, rfl⟩
    rw [← hW] at hr
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hr
    rw [← hr]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-! ### Reindexing to `Fin c` -/

/-- Reindexing the rows and columns of an `ℳ_1`-matrix. -/
def reidx {α β α' β' : Type} (M : MdMatrix F (fun _ : Fin 1 => 3) α β) (eα : α ≃ α') (eβ : β ≃ β') :
    MdMatrix F (fun _ : Fin 1 => 3) α' β' :=
  fun a b j => M (eα.symm a) (eβ.symm b) j

theorem commRank_reidx {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (M : MdMatrix F (fun _ : Fin 1 => 3) α β) (eα : α ≃ α') (eβ : β ≃ β') :
    commRank (reidx F M eα eβ) = commRank M := by
  unfold commRank
  have e : generic (reidx F M eα eβ) = (generic M).submatrix eα.symm eβ.symm := rfl
  rw [e, Matrix.rank_submatrix]

theorem partitionRank_reidx {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (M : MdMatrix F (fun _ : Fin 1 => 3) α β) (eα : α ≃ α') (eβ : β ≃ β') :
    partitionRank (reidx F M eα eβ) = partitionRank M := by
  have hpr : ∀ {γ δ γ' δ' : Type} [Fintype γ] [Fintype δ] [Fintype γ'] [Fintype δ']
      (N : MdMatrix F (fun _ : Fin 1 => 3) γ δ) (eγ : γ ≃ γ') (eδ : δ ≃ δ') {R : ℕ}
      (P : Fin R → MdMatrix F (fun _ : Fin 1 => 3) γ δ), (∀ l, IsPR1 (P l)) → N = ∑ l, P l →
      partitionRank (reidx F N eγ eδ) ≤ R := by
    intro γ δ γ' δ' _ _ _ _ N eγ eδ R P hP hN
    refine Nat.sInf_le ⟨fun l => reidx F (P l) eγ eδ, fun l => ?_, ?_⟩
    · obtain ⟨S, u, v, huv⟩ := hP l
      exact ⟨S, fun a => u (eγ.symm a), fun b => v (eδ.symm b), fun a b j => huv _ _ _⟩
    · funext a b j
      simp only [reidx, hN, Finset.sum_apply]
  have hne : ∀ {γ δ : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] (N : MdMatrix F (fun _ : Fin 1 => 3) γ δ),
      {R | ∃ P : Fin R → MdMatrix F (fun _ : Fin 1 => 3) γ δ, (∀ l, IsPR1 (P l)) ∧ N = ∑ l, P l}.Nonempty :=
    fun N => ⟨_, Blowup.rowDecomp N⟩
  classical
  apply le_antisymm
  · obtain ⟨P, hP, hM⟩ := Nat.sInf_mem (hne M)
    exact hpr M eα eβ P hP hM
  · obtain ⟨P, hP, hM⟩ := Nat.sInf_mem (hne (reidx F M eα eβ))
    have h := hpr (reidx F M eα eβ) eα.symm eβ.symm P hP hM
    have e : reidx F (reidx F M eα eβ) eα.symm eβ.symm = M := by
      funext a b j
      simp [reidx]
    rwa [e] at h

end Dim3

open Dim3 in
/-- **Theorem 1.4(2)**, exactness: for every `r` some space spanned by three matrices has `crk = r` and
`ncrk = ncrk_{F̄} = ⌊3r/2⌋`. -/
theorem thm_dim3_exact : stmt_thm_dim3_exact := by
  intro F _ r
  let eα := Fintype.equivFin (Ix (r / 2) (r % 2))
  refine ⟨fun _ => 3, _, _, reidx F (Mk F (r / 2) (r % 2)) eα eα, le_rfl, ?_, ?_⟩
  · rw [commRank_reidx, commRank_Mk]
    omega
  · obtain ⟨h1, h2⟩ := lem_field_invariance F (fun _ => 3) _ _ (reidx F (Mk F (r / 2) (r % 2)) eα eα)
    have hc : ncrkOver (AlgebraicClosure F) (Set.range (coeffMats (reidx F (Mk F (r / 2) (r % 2)) eα eα))) =
        partitionRank (reidx F (Mk F (r / 2) (r % 2)) eα eα) := (h1.trans h2).symm
    rw [hc, partitionRank_reidx, partitionRank_Mk]
    omega

end MLNC
