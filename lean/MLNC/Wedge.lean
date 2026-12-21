import MLNC.Spec
import Mathlib.Tactic.LinearCombination

/-!
# Exterior multiplication by a nonzero vector: rank `C(2p, p)`

For a field `K` and `w ∈ K^m`, `Xk K m k w` is the matrix of `u ↦ w ∧ u : Λ^k K^m → Λ^{k+1} K^m` in the
standard bases indexed by `k`- and `(k+1)`-subsets of `[m]`. If `w_a ≠ 0`, the rows `T ∋ a` and columns `S ∌ a`
form a nonsingular diagonal submatrix (after matching `S ↦ S ∪ {a}`), so `rank ≥ C(m − 1, k)`; and
`(w ∧ ·) ∘ (w ∧ ·) = 0`, so by Sylvester's inequality `rank X_{p} + rank X_{p−1} ≤ C(2p+1, p)`. Together these
give `rank X(p, 2p+1)(w) = C(2p, p)` for every `w ≠ 0`.
-/

namespace MLNC.TR

open Matrix Finset

/-- The coefficient of `e_u ∧ e_S` on `e_T` for arbitrary subsets `S, T ⊆ [m]`. -/
def gwc {m : ℕ} (u : Fin m) (T S : Finset (Fin m)) : ℤ :=
  if u ∉ S ∧ T = insert u S then (-1) ^ (S.filter (· < u)).card else 0

theorem wedgeCoef_eq (p : ℕ) (v : Fin (2 * p + 1)) (T : {T : Finset (Fin (2 * p + 1)) // T.card = p + 1})
    (S : {S : Finset (Fin (2 * p + 1)) // S.card = p}) : wedgeCoef p v T S = gwc v T.1 S.1 := rfl

/-- The matrix of `w ∧ · : Λ^k K^m → Λ^{k+1} K^m`. -/
def Xk (K : Type*) [Field K] (m k : ℕ) (w : Fin m → K) :
    Matrix {T : Finset (Fin m) // T.card = k + 1} {S : Finset (Fin m) // S.card = k} K :=
  Matrix.of fun T S => ∑ u, (gwc u T.1 S.1 : K) * w u

theorem Xk_zero (K : Type*) [Field K] (m k : ℕ) : Xk K m k 0 = 0 := by
  ext T S
  simp [Xk]

theorem gwc_insert_self {m : ℕ} {a : Fin m} {S : Finset (Fin m)} (ha : a ∉ S) :
    gwc a (insert a S) S = (-1) ^ (S.filter (· < a)).card := by
  simp [gwc, ha]

theorem gwc_ne_zero {m : ℕ} {u : Fin m} {T S : Finset (Fin m)} (h : gwc u T S ≠ 0) :
    u ∉ S ∧ T = insert u S := by
  unfold gwc at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

theorem gwc_insert_ne_zero {m : ℕ} {a u : Fin m} {S S' : Finset (Fin m)} (ha : a ∉ S) (ha' : a ∉ S')
    (h : gwc u (insert a S) S' ≠ 0) : u = a ∧ S = S' := by
  obtain ⟨-, he⟩ := gwc_ne_zero h
  have hau : a = u := by
    have hmem : a ∈ insert u S' := he ▸ Finset.mem_insert_self a S
    rcases Finset.mem_insert.1 hmem with h' | h'
    · exact h'
    · exact absurd h' ha'
  refine ⟨hau.symm, ?_⟩
  rw [← Finset.erase_insert ha, he, ← hau, Finset.erase_insert ha']

/-- The `k`-subsets avoiding `a`. -/
abbrev Idx (m k : ℕ) (a : Fin m) := {S : Finset (Fin m) // S.card = k ∧ a ∉ S}

/-- `S ↦ S ∪ {a}`. -/
def idxRow {m k : ℕ} {a : Fin m} (S : Idx m k a) : {T : Finset (Fin m) // T.card = k + 1} :=
  ⟨insert a S.1, by rw [Finset.card_insert_of_notMem S.2.2, S.2.1]⟩

/-- `S ↦ S`. -/
def idxCol {m k : ℕ} {a : Fin m} (S : Idx m k a) : {S : Finset (Fin m) // S.card = k} := ⟨S.1, S.2.1⟩

theorem card_Idx (m k : ℕ) (a : Fin m) : Fintype.card (Idx m k a) = (m - 1).choose k := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun S : Finset (Fin m) => S.card = k ∧ a ∉ S) =
      Finset.powersetCard k (Finset.univ.erase a) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hk, ha⟩
      refine ⟨fun x hx => Finset.mem_erase.2 ⟨fun hxa => ha (hxa ▸ hx), Finset.mem_univ x⟩, hk⟩
    · rintro ⟨hs, hk⟩
      exact ⟨hk, fun ha => (Finset.mem_erase.1 (hs ha)).1 rfl⟩
  rw [h, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    Fintype.card_fin]

theorem choose_le_rank_Xk (K : Type*) [Field K] (m k : ℕ) (w : Fin m → K) (a : Fin m) (hw : w a ≠ 0) :
    (m - 1).choose k ≤ (Xk K m k w).rank := by
  classical
  have hsub : (Xk K m k w).submatrix (idxRow (a := a)) idxCol =
      diagonal fun S : Idx m k a => ((gwc a (insert a S.1) S.1 : ℤ) : K) * w a := by
    ext S1 S2
    simp only [submatrix_apply, Xk, of_apply, diagonal_apply, idxRow, idxCol]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single a]
      · intro u _ hu
        have : gwc u (insert a S1.1) S1.1 = 0 := by
          by_contra hne
          exact hu (gwc_insert_ne_zero S1.2.2 S1.2.2 hne).1
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ a) h
    · refine Finset.sum_eq_zero fun u _ => ?_
      have : gwc u (insert a S1.1) S2.1 = 0 := by
        by_contra hne
        exact h (Subtype.ext (gwc_insert_ne_zero S1.2.2 S2.2.2 hne).2)
      simp [this]
  have hnz : ∀ S : Idx m k a, ((gwc a (insert a S.1) S.1 : ℤ) : K) * w a ≠ 0 := by
    intro S
    rw [gwc_insert_self S.2.2]
    push_cast
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hw
  have hdiag : (diagonal fun S : Idx m k a => ((gwc a (insert a S.1) S.1 : ℤ) : K) * w a).rank =
      Fintype.card (Idx m k a) := by
    rw [rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv hnz)
  calc (m - 1).choose k = Fintype.card (Idx m k a) := (card_Idx m k a).symm
    _ = ((Xk K m k w).submatrix (idxRow (a := a)) idxCol).rank := by rw [hsub, hdiag]
    _ ≤ (Xk K m k w).rank := rank_submatrix_le _ _ _

/-! ### `(w ∧ ·) ∘ (w ∧ ·) = 0` -/

theorem card_filter_insert {m : ℕ} {u v : Fin m} {U : Finset (Fin m)} (hv : v ∉ U) :
    ((insert v U).filter (· < u)).card = (U.filter (· < u)).card + if v < u then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem fun hm => hv (Finset.mem_filter.1 hm).1]
  · rw [add_zero]

/-- The coefficient of `e_u ∧ e_v ∧ e_U` on `e_T`, summed over the intermediate `(k+1)`-sets. -/
def cc {m k : ℕ} (T : Finset (Fin m)) (U : {U : Finset (Fin m) // U.card = k}) (u v : Fin m) : ℤ :=
  ∑ S : {S : Finset (Fin m) // S.card = k + 1}, gwc u T S.1 * gwc v S.1 U.1

theorem cc_eq {m k : ℕ} (T : Finset (Fin m)) (U : {U : Finset (Fin m) // U.card = k}) (u v : Fin m) :
    cc T U u v = if v ∉ U.1 ∧ u ∉ insert v U.1 ∧ T = insert u (insert v U.1) then
      (-1) ^ ((insert v U.1).filter (· < u)).card * (-1) ^ (U.1.filter (· < v)).card else 0 := by
  unfold cc
  by_cases hv : v ∉ U.1
  · have hcard : (insert v U.1).card = k + 1 := by rw [Finset.card_insert_of_notMem hv, U.2]
    rw [Finset.sum_eq_single ⟨insert v U.1, hcard⟩]
    · simp only [gwc, hv, not_false_eq_true, true_and]
      split_ifs <;> simp_all
    · intro S _ hS
      have : gwc v S.1 U.1 = 0 := by
        by_contra hne
        exact hS (Subtype.ext (gwc_ne_zero hne).2)
      rw [this, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right (fun h => hv h.1)]
    refine Finset.sum_eq_zero fun S _ => ?_
    have : gwc v S.1 U.1 = 0 := by
      by_contra hne
      exact hv (gwc_ne_zero hne).1
    rw [this, mul_zero]

theorem cc_self {m k : ℕ} (T : Finset (Fin m)) (U : {U : Finset (Fin m) // U.card = k}) (u : Fin m) :
    cc T U u u = 0 := by
  rw [cc_eq, ite_eq_right]
  rintro ⟨-, h, -⟩
  exact h (Finset.mem_insert_self u _)

theorem cc_antisymm {m k : ℕ} (T : Finset (Fin m)) (U : {U : Finset (Fin m) // U.card = k}) (u v : Fin m) :
    cc T U u v + cc T U v u = 0 := by
  by_cases huv : u = v
  · subst huv
    rw [cc_self, add_zero]
  rw [cc_eq, cc_eq]
  have hiff : (v ∉ U.1 ∧ u ∉ insert v U.1 ∧ T = insert u (insert v U.1)) ↔
      (u ∉ U.1 ∧ v ∉ insert u U.1 ∧ T = insert v (insert u U.1)) := by
    rw [Finset.insert_comm u v]
    simp only [Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      exact ⟨h3, ⟨Ne.symm h2, h1⟩, h4⟩
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      exact ⟨h3, ⟨Ne.symm h2, h1⟩, h4⟩
  by_cases hc : v ∉ U.1 ∧ u ∉ insert v U.1 ∧ T = insert u (insert v U.1)
  · rw [ite_eq_left hc, ite_eq_left (hiff.1 hc), card_filter_insert hc.1, card_filter_insert (hiff.1 hc).1]
    rcases lt_or_gt_of_ne huv with h | h
    · simp only [h, not_lt_of_gt h, ite_true, ite_false, add_zero, pow_succ]
      ring
    · simp only [h, not_lt_of_gt h, ite_true, ite_false, add_zero, pow_succ]
      ring
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.2 h)), add_zero]

theorem Xk_comp (K : Type*) [Field K] (m k : ℕ) (w : Fin m → K) : Xk K m (k + 1) w * Xk K m k w = 0 := by
  ext T U
  simp only [mul_apply, Xk, of_apply, Matrix.zero_apply]
  have h1 : ∑ S : {S : Finset (Fin m) // S.card = k + 1},
      (∑ u, (gwc u T.1 S.1 : K) * w u) * (∑ v, (gwc v S.1 U.1 : K) * w v) =
      ∑ u, ∑ v, ((cc T.1 U u v : ℤ) : K) * (w u * w v) := by
    calc ∑ S : {S : Finset (Fin m) // S.card = k + 1},
          (∑ u, (gwc u T.1 S.1 : K) * w u) * (∑ v, (gwc v S.1 U.1 : K) * w v)
        = ∑ S : {S : Finset (Fin m) // S.card = k + 1}, ∑ u, ∑ v,
            ((gwc u T.1 S.1 : K) * gwc v S.1 U.1) * (w u * w v) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ u, ∑ S : {S : Finset (Fin m) // S.card = k + 1}, ∑ v,
            ((gwc u T.1 S.1 : K) * gwc v S.1 U.1) * (w u * w v) := Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ S : {S : Finset (Fin m) // S.card = k + 1},
            ((gwc u T.1 S.1 : K) * gwc v S.1 U.1) * (w u * w v) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u, ∑ v, ((cc T.1 U u v : ℤ) : K) * (w u * w v) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_mul]
          simp only [cc, Int.cast_sum, Int.cast_mul]
  rw [h1, ← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
  · intro x _
    dsimp only
    have := cc_antisymm T.1 U x.1 x.2
    have hc : ((cc T.1 U x.1 x.2 : ℤ) : K) + ((cc T.1 U x.2 x.1 : ℤ) : K) = 0 := by
      rw [← Int.cast_add, this, Int.cast_zero]
    linear_combination (w x.1 * w x.2) * hc
  · intro x _ hx heq
    apply hx
    have h12 : x.1 = x.2 := (Prod.ext_iff.1 heq).2
    rw [h12, cc_self, Int.cast_zero, zero_mul]

/-! ### The rank of `X(p, 2p+1)(w)` -/

theorem rank_Xk (K : Type*) [Field K] (p : ℕ) (hp : 1 ≤ p) (w : Fin (2 * p + 1) → K) (hw : w ≠ 0) :
    (Xk K (2 * p + 1) p w).rank = (2 * p).choose p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, w a ≠ 0 := by
    by_contra h
    exact hw (funext fun a => not_not.1 fun h' => h ⟨a, h'⟩)
  have h1 := choose_le_rank_Xk K (2 * (q + 1) + 1) (q + 1) w a ha
  have h2 := choose_le_rank_Xk K (2 * (q + 1) + 1) q w a ha
  have h3 := Matrix.rank_mul_ge (Xk K (2 * (q + 1) + 1) (q + 1) w) (Xk K (2 * (q + 1) + 1) q w)
  rw [Xk_comp, rank_zero, zero_add, Fintype.card_finset_len, Fintype.card_fin, Nat.choose_succ_succ'] at h3
  simp only [Nat.add_sub_cancel] at h1 h2
  omega

theorem rank_Xk_le (K : Type*) [Field K] (p : ℕ) (hp : 1 ≤ p) (w : Fin (2 * p + 1) → K) :
    (Xk K (2 * p + 1) p w).rank ≤ (2 * p).choose p := by
  by_cases hw : w = 0
  · rw [hw, Xk_zero, rank_zero]; exact Nat.zero_le _
  · exact (rank_Xk K p hp w hw).le

end MLNC.TR
