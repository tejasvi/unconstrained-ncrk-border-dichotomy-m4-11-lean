import MLNC.Wedge
import MLNC.Kron

/-!
# Theorem 1.1(2): the ranks of `M_{p,d} = X(p, 2p+1)^{⊗ d}`

* Every evaluation of `M_{p,d}`, and the generic matrix over `F(x)`, is the `d`-fold Kronecker product of the
  matrices `X(p, 2p+1)(v_i)`; rank is multiplicative, and `rank X(p, 2p+1)(v) = C(2p, p)` for `v ≠ 0` (and `0` for
  `v = 0`). Hence `MRk_F(M_{p,d}) = CR(M_{p,d}) = C(2p, p)^d`.
* `PR_F(M_{p,d}) ≤ C(2p+1, p)^d`: each of the `C(2p+1, p+1)^d` rows is a partition-rank-one summand (`S = ∅`).
* `PR_F(M_{p,d}) ≥ C(2p+1, p)^d`: with `k_i = p + 1` and `T_{i,u} = S_{u−p−1}` the Kronecker blow-up of `M_{p,d}`
  is, after interleaving the tensor factors, `B_p^{⊗ d}`, of rank `N_p^d = (p+1)^d C(2p+1, p)^d` by the
  invertibility of `B_p` (Theorem 1.1(3)); the blow-up inequality (Theorem 1.1(1)) gives the bound.
-/

namespace MLNC

open Matrix Finset

namespace TR

theorem card_rows_eq (p : ℕ) :
    Fintype.card {S : Finset (Fin (2 * p + 1)) // S.card = p} =
      Fintype.card {T : Finset (Fin (2 * p + 1)) // T.card = p + 1} := by
  rw [Fintype.card_finset_len, Fintype.card_finset_len, Fintype.card_fin, Nat.choose_symm_half]

theorem evalAt_kronX (F : Type) [Field F] (p d : ℕ) (x : (i : Fin d) → Fin (2 * p + 1) → F) :
    evalAt (kronX F p d) x = kron fun i => Xk F (2 * p + 1) p (x i) := by
  ext T S
  simp only [evalAt, kronX, kron, Xk, of_apply, wedgeCoef_eq]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]

/-- The rational function field `F(x)` of `M_{p,d}`. -/
abbrev Fx (F : Type) [Field F] (p d : ℕ) := FractionRing (MvPolynomial ((_ : Fin d) × Fin (2 * p + 1)) F)

/-- The generic vector `x_i = (x_{i,1}, …, x_{i,2p+1})` over `F(x)`. -/
noncomputable def xGen (F : Type) [Field F] (p d : ℕ) (i : Fin d) : Fin (2 * p + 1) → Fx F p d :=
  fun u => algebraMap (MvPolynomial ((_ : Fin d) × Fin (2 * p + 1)) F) _ (MvPolynomial.X ⟨i, u⟩)

theorem generic_kronX (F : Type) [Field F] (p d : ℕ) :
    generic (kronX F p d) = kron fun i => Xk (Fx F p d) (2 * p + 1) p (xGen F p d i) := by
  ext T S
  simp only [generic, kronX, kron, Xk, of_apply, wedgeCoef_eq, xGen, map_sum, map_mul, map_prod, map_intCast]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]

theorem xGen_ne_zero (F : Type) [Field F] (p d : ℕ) (i : Fin d) : xGen F p d i ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [xGen, Pi.zero_apply] at h0
  exact MvPolynomial.X_ne_zero _ ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 h0)

theorem maxRank_kronX (F : Type) [Field F] (p d : ℕ) (hp : 1 ≤ p) :
    maxRank (kronX F p d) = Nat.choose (2 * p) p ^ d := by
  have hle : ∀ x : (i : Fin d) → Fin (2 * p + 1) → F,
      (evalAt (kronX F p d) x).rank ≤ (2 * p).choose p ^ d := by
    intro x
    rw [evalAt_kronX, rank_kron _ fun _ => card_rows_eq p]
    calc ∏ i, (Xk F (2 * p + 1) p (x i)).rank ≤ ∏ _i : Fin d, (2 * p).choose p :=
          Finset.prod_le_prod fun i _ => rank_Xk_le F p hp (x i)
      _ = (2 * p).choose p ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hx0 : (evalAt (kronX F p d) fun _ _ => 1).rank = (2 * p).choose p ^ d := by
    rw [evalAt_kronX, rank_kron _ fun _ => card_rows_eq p,
      Finset.prod_congr rfl fun i _ => rank_Xk F p hp _ fun h => one_ne_zero (congrFun h 0),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold maxRank
  exact IsGreatest.csSup_eq ⟨⟨fun _ _ => 1, hx0⟩, by rintro _ ⟨x, rfl⟩; exact hle x⟩

theorem commRank_kronX (F : Type) [Field F] (p d : ℕ) (hp : 1 ≤ p) :
    commRank (kronX F p d) = Nat.choose (2 * p) p ^ d := by
  unfold commRank
  rw [generic_kronX, rank_kron _ fun _ => card_rows_eq p,
    Finset.prod_congr rfl fun i _ => rank_Xk _ p hp _ (xGen_ne_zero F p d i), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem partitionRank_kronX_le (F : Type) [Field F] (p d : ℕ) :
    partitionRank (kronX F p d) ≤ Nat.choose (2 * p + 1) p ^ d := by
  classical
  have hR : Fintype.card (Fin d → {T : Finset (Fin (2 * p + 1)) // T.card = p + 1}) =
      Nat.choose (2 * p + 1) p ^ d := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_finset_len,
      Fintype.card_fin, Nat.choose_symm_half]
  rw [← hR]
  unfold partitionRank
  apply Nat.sInf_le
  let e := (Fintype.equivFin (Fin d → {T : Finset (Fin (2 * p + 1)) // T.card = p + 1})).symm
  refine ⟨fun l a b j => if a = e l then kronX F p d a b j else 0, fun l => ?_, ?_⟩
  · refine ⟨∅, fun a _ => if a = e l then 1 else 0,
      fun b j' => kronX F p d (e l) b fun i => j' ⟨i, Finset.notMem_empty i⟩, ?_⟩
    intro a b j
    by_cases h : a = e l
    · subst h
      simp
    · simp [h]
  · funext a b j
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (e.symm a)]
    · simp
    · intro l _ hl
      rw [ite_eq_right]
      intro h
      exact hl (by rw [h, Equiv.symm_apply_apply])
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The Toeplitz shifts `(S_r)_{j,c} = [j − c = r]` attached to the variables `u ∈ [2p+1]`, `r = u − p − 1`. -/
def shiftT (F : Type) [Field F] (p d : ℕ) (_i : Fin d) (u : Fin (2 * p + 1)) : Matrix (Fin (p + 1)) (Fin (p + 1)) F :=
  fun r c => if (r : ℤ) - c = (u : ℤ) - p then 1 else 0

theorem blowup_kronX (F : Type) [Field F] (p d : ℕ) :
    blowup (kronX F p d) (fun _ => p + 1) (shiftT F p d) =
      (kron fun _ : Fin d => (toeplitzB p).map (Int.cast : ℤ → F)).submatrix
        (Equiv.arrowProdEquivProdArrow _ _ _).symm (Equiv.arrowProdEquivProdArrow _ _ _).symm := by
  ext ar bc
  simp only [blowup, kronX, kron, submatrix_apply, of_apply, map_apply, toeplitzB, shiftT,
    Equiv.arrowProdEquivProdArrow_symm_apply]
  push_cast
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]

theorem le_partitionRank_kronX (h1 : stmt_thm_blowup) (h3 : stmt_thm_toeplitz) (F : Type) [Field F]
    (p d : ℕ) (hp : 1 ≤ p) : Nat.choose (2 * p + 1) p ^ d ≤ partitionRank (kronX F p d) := by
  classical
  have hb := h1 F d (fun _ => 2 * p + 1) _ _ (kronX F p d) (fun _ => p + 1) (shiftT F p d)
  have hcard : ∀ _ : Fin d, Fintype.card ({S : Finset (Fin (2 * p + 1)) // S.card = p} × Fin (p + 1)) =
      Fintype.card ({T : Finset (Fin (2 * p + 1)) // T.card = p + 1} × Fin (p + 1)) := by
    intro _
    rw [Fintype.card_prod, Fintype.card_prod, card_rows_eq]
  rw [blowup_kronX, rank_submatrix, rank_kron _ hcard] at hb
  simp only [(h3 p hp).2 F, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow] at hb
  have hpos : 0 < (p + 1) ^ d := by positivity
  exact Nat.le_of_mul_le_mul_left (by linarith) hpos

end TR

/-- **Theorem 1.1(2)**, from parts (1) and (3): `MRk_F(M_{p,d}) = CR(M_{p,d}) = C(2p, p)^d` and
`PR_F(M_{p,d}) = C(2p+1, p)^d` for every field `F` and `p, d ≥ 1`. -/
theorem thm_tight_ranks_of (h1 : stmt_thm_blowup) (h3 : stmt_thm_toeplitz) : stmt_thm_tight_ranks := by
  intro F _ p d hp _
  exact ⟨TR.maxRank_kronX F p d hp, TR.commRank_kronX F p d hp,
    le_antisymm (TR.partitionRank_kronX_le F p d) (TR.le_partitionRank_kronX h1 h3 F p d hp)⟩

end MLNC
