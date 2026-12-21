import MLNC.Spec
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Theorem 1.1(3): the Toeplitz blow-up `B_p` is unitriangular up to permutations and signs

Rows of `B_p` are pairs `(T, j)` (`|T| = p + 1`, `0 ≤ j ≤ p`), columns pairs `(S, c)` (`|S| = p`), and the entry is
`±1` iff `S = T ∖ {v}` and `j − c = v − p`. With `t_j` the `j`-th smallest element of `T`:

* `Ψ(T, j) = (T ∖ {t_j}, j + p − t_j)` is a bijection from rows to columns; it is injective because the number
  `g_S(x) = #{z < x : z ∉ S}` of non-elements of `S` below `x` is strictly increasing on the complement of `S`, and
  `g_S(t_j) = t_j − j`;
* the entry at `((T, j), Ψ(T, j))` is `(−1)^j`;
* if the entry at `((T, j), Ψ(T', j'))` is nonzero and `(T, j) ≠ (T', j')`, the potential
  `κ(T, j) = ∑_{x ∈ T, x ≥ t_j} 2^x` strictly increases: with `S = T ∖ {v} = T' ∖ {w}` (`w = t'_{j'}`),
  `g_S(w) − g_S(v) = rk_T(v) − j`; if `v > t_j` then `w > v` and `T`, `T'` agree above `w`, where only `T'` contains
  `w`; if `v < t_j` then `w < v` and `{x ∈ T : x ≥ t_j} ⊊ {x ∈ T' : x ≥ w}`.

Ordering the rows by `κ` (ties broken arbitrarily) and the columns by `Ψ` makes `B_p` upper triangular with
diagonal entries `±1`; its determinant is `±1`, so it has full rank over every field.
-/

namespace MLNC

open Matrix Finset
open scoped BigOperators

namespace Toep

section Count

variable {m : ℕ}

/-- The number of elements of `X` below `x`. -/
def rk (X : Finset (Fin m)) (x : Fin m) : ℕ := (X.filter (· < x)).card

/-- The number of non-elements of `X` below `x`. -/
def gapC (X : Finset (Fin m)) (x : Fin m) : ℕ := ((Iio x).filter (· ∉ X)).card

theorem rk_add_gapC (X : Finset (Fin m)) (x : Fin m) : rk X x + gapC X x = x.val := by
  unfold rk gapC
  have e : X.filter (· < x) = (Iio x).filter (· ∈ X) := by
    ext y
    simp only [mem_filter, mem_Iio]
    tauto
  rw [e, Finset.card_filter_add_card_filter_not, Fin.card_Iio]

theorem gapC_mono (X : Finset (Fin m)) {x y : Fin m} (hxy : x ≤ y) : gapC X x ≤ gapC X y := by
  unfold gapC
  refine Finset.card_le_card fun z hz => ?_
  simp only [mem_filter, mem_Iio] at hz ⊢
  exact ⟨lt_of_lt_of_le hz.1 hxy, hz.2⟩

theorem gapC_strict (X : Finset (Fin m)) {v w : Fin m} (hv : v ∉ X) (hvw : v < w) : gapC X v < gapC X w := by
  unfold gapC
  refine Finset.card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
  · simp only [mem_filter, mem_Iio] at hz ⊢
    exact ⟨lt_trans hz.1 hvw, hz.2⟩
  · have hmem : v ∈ (Iio w).filter (· ∉ X) := by simp [hvw, hv]
    have := h hmem
    simp at this

theorem rk_le (X : Finset (Fin m)) (x : Fin m) : rk X x ≤ x.val := by
  have := rk_add_gapC X x
  omega

theorem rk_strict (X : Finset (Fin m)) {x y : Fin m} (hx : x ∈ X) (hxy : x < y) : rk X x < rk X y := by
  unfold rk
  refine Finset.card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
  · simp only [mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 hxy⟩
  · have hmem : x ∈ X.filter (· < y) := by simp [hx, hxy]
    have := h hmem
    simp at this

theorem rk_erase_self (X : Finset (Fin m)) (v : Fin m) : rk (X.erase v) v = rk X v := by
  unfold rk
  congr 1
  ext y
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨ne_of_lt h2, h1⟩, h2⟩

theorem geom2 (n : ℕ) : ∑ i ∈ range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem sum_lt_pow {A : Finset (Fin m)} {w : Fin m} (h : ∀ x ∈ A, x < w) :
    ∑ x ∈ A, 2 ^ x.val < 2 ^ w.val := by
  calc ∑ x ∈ A, 2 ^ x.val = ∑ i ∈ A.image Fin.val, 2 ^ i :=
        (Finset.sum_image (fun x _ y _ hxy => Fin.ext hxy)).symm
    _ ≤ ∑ i ∈ range w.val, 2 ^ i := Finset.sum_le_sum_of_subset fun i hi => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_range.mpr (h x hx)
    _ < 2 ^ w.val := geom2 _

/-- Colex comparison: sets agreeing above `w`, only the second containing `w`. -/
theorem colex {A B : Finset (Fin m)} {w : Fin m} (hab : ∀ x, w < x → (x ∈ A ↔ x ∈ B)) (hwB : w ∈ B)
    (hwA : w ∉ A) : ∑ x ∈ A, 2 ^ x.val < ∑ x ∈ B, 2 ^ x.val := by
  rw [← Finset.sum_filter_add_sum_filter_not A (fun x => w < x),
    ← Finset.sum_filter_add_sum_filter_not B (fun x => w < x)]
  have e : A.filter (fun x => w < x) = B.filter (fun x => w < x) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hab x h2).mp h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hab x h2).mpr h1, h2⟩
  rw [e]
  have h1 : ∑ x ∈ A.filter (fun x => ¬ w < x), 2 ^ x.val < 2 ^ w.val := sum_lt_pow fun x hx => by
    obtain ⟨hxA, hx⟩ := mem_filter.mp hx
    exact lt_of_le_of_ne (not_lt.mp hx) fun h => hwA (h ▸ hxA)
  have h2 : 2 ^ w.val ≤ ∑ x ∈ B.filter (fun x => ¬ w < x), 2 ^ x.val :=
    Finset.single_le_sum (f := fun x : Fin m => 2 ^ x.val) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨hwB, lt_irrefl w⟩)
  omega

end Count

variable {p : ℕ}

/-- The rows `(T, j)` of `B_p`. -/
abbrev Rw (p : ℕ) := {T : Finset (Fin (2 * p + 1)) // T.card = p + 1} × Fin (p + 1)

/-- The columns `(S, c)` of `B_p`. -/
abbrev Cl (p : ℕ) := {S : Finset (Fin (2 * p + 1)) // S.card = p} × Fin (p + 1)

/-- The `j`-th smallest element `t_j` of `T`. -/
noncomputable def elt (T : {T : Finset (Fin (2 * p + 1)) // T.card = p + 1}) (j : Fin (p + 1)) :
    Fin (2 * p + 1) :=
  T.1.orderEmbOfFin T.2 j

theorem elt_mem (T : {T : Finset (Fin (2 * p + 1)) // T.card = p + 1}) (j : Fin (p + 1)) : elt T j ∈ T.1 :=
  T.1.orderEmbOfFin_mem T.2 j

theorem rk_elt (T : {T : Finset (Fin (2 * p + 1)) // T.card = p + 1}) (j : Fin (p + 1)) :
    rk T.1 (elt T j) = j.val := by
  unfold rk elt
  have hrange := Finset.range_orderEmbOfFin T.1 T.2
  generalize T.1.orderEmbOfFin T.2 = f at hrange ⊢
  have hT : T.1 = univ.image f := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hrange]
  rw [hT, Finset.filter_image, Finset.card_image_of_injective _ f.injective]
  have e : (univ.filter fun i => f i < f j) = Iio j := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Iio]
    exact f.lt_iff_lt
  rw [e, Fin.card_Iio]

theorem elt_ge (T : {T : Finset (Fin (2 * p + 1)) // T.card = p + 1}) (j : Fin (p + 1)) :
    j.val ≤ (elt T j).val := by
  have := rk_le T.1 (elt T j)
  rw [rk_elt] at this
  exact this

theorem elt_le (T : {T : Finset (Fin (2 * p + 1)) // T.card = p + 1}) (j : Fin (p + 1)) :
    (elt T j).val ≤ j.val + p := by
  set t := elt T j
  have ht := elt_mem T j
  have hle : (T.1.filter (· ≤ t)).card = j.val + 1 := by
    have e : T.1.filter (· ≤ t) = insert t (T.1.filter (· < t)) := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hx, hxt⟩
        rcases lt_or_eq_of_le hxt with h | h
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl h
      · rintro (rfl | ⟨hx, hxt⟩)
        · exact ⟨ht, le_rfl⟩
        · exact ⟨hx, hxt.le⟩
    rw [e, Finset.card_insert_of_notMem (by simp), ← rk, rk_elt]
  have hsplit := Finset.card_filter_add_card_filter_not (s := T.1) (fun x => x ≤ t)
  rw [hle, T.2] at hsplit
  have habove : (T.1.filter fun x => ¬ x ≤ t).card ≤ 2 * p - t.val := by
    have h := Finset.card_le_card (s := T.1.filter fun x => ¬ x ≤ t) (t := Ioi t) fun x hx => by
      simp only [mem_filter, not_le] at hx
      exact mem_Ioi.mpr hx.2
    rw [Fin.card_Ioi] at h
    omega
  have := t.isLt
  omega

/-- `Ψ(T, j) = (T ∖ {t_j}, j + p − t_j)`. -/
noncomputable def Psi (R : Rw p) : Cl p :=
  (⟨R.1.1.erase (elt R.1 R.2), by rw [Finset.card_erase_of_mem (elt_mem _ _), R.1.2]; rfl⟩,
    ⟨R.2.val + p - (elt R.1 R.2).val, by have := elt_ge R.1 R.2; omega⟩)

theorem Psi_fst (R : Rw p) : (Psi R).1.1 = R.1.1.erase (elt R.1 R.2) := rfl

theorem Psi_snd (R : Rw p) : ((Psi R).2 : ℕ) = R.2.val + p - (elt R.1 R.2).val := rfl

theorem Psi_injective : Function.Injective (Psi (p := p)) := by
  intro R R' h
  have h1 : R.1.1.erase (elt R.1 R.2) = R'.1.1.erase (elt R'.1 R'.2) := congrArg (fun C : Cl p => C.1.1) h
  have h2 : R.2.val + p - (elt R.1 R.2).val = R'.2.val + p - (elt R'.1 R'.2).val :=
    congrArg (fun C : Cl p => (C.2 : ℕ)) h
  set v := elt R.1 R.2
  set w := elt R'.1 R'.2
  set S := R.1.1.erase v
  have hv := elt_le R.1 R.2
  have hw := elt_le R'.1 R'.2
  have hvS : v ∉ S := Finset.notMem_erase v _
  have hwS : w ∉ S := by rw [h1]; exact Finset.notMem_erase w _
  have rv : rk S v = R.2.val := by
    show rk (R.1.1.erase v) v = R.2.val
    rw [rk_erase_self, rk_elt]
  have rw' : rk S w = R'.2.val := by
    rw [h1, rk_erase_self, rk_elt]
  have gv : gapC S v = v.val - R.2.val := by
    have := rk_add_gapC S v
    omega
  have gw : gapC S w = w.val - R'.2.val := by
    have := rk_add_gapC S w
    omega
  have hvw : v = w := by
    rcases lt_trichotomy v w with hlt | heq | hgt
    · have := gapC_strict S hvS hlt
      omega
    · exact heq
    · have := gapC_strict S hwS hgt
      omega
  have hT : R.1 = R'.1 := by
    apply Subtype.ext
    rw [← Finset.insert_erase (elt_mem R.1 R.2), ← Finset.insert_erase (elt_mem R'.1 R'.2)]
    show insert v S = insert w (R'.1.1.erase w)
    rw [← h1, hvw]
  have hj : R.2 = R'.2 := by
    apply Fin.ext
    rw [← rk_elt R.1 R.2, ← rk_elt R'.1 R'.2]
    show rk R.1.1 v = rk R'.1.1 w
    rw [hT, hvw]
  exact Prod.ext hT hj

theorem card_Rw : Fintype.card (Rw p) = (p + 1) * Nat.choose (2 * p + 1) p := by
  rw [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin, Fintype.card_fin, Nat.choose_symm_half,
    mul_comm]

theorem card_Cl : Fintype.card (Cl p) = (p + 1) * Nat.choose (2 * p + 1) p := by
  rw [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin, Fintype.card_fin, mul_comm]

theorem Psi_bijective : Function.Bijective (Psi (p := p)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨Psi_injective, by rw [card_Rw, card_Cl]⟩

/-- The entry at `((T, j), Ψ(T, j))` is `(−1)^j`. -/
theorem diag (R : Rw p) : toeplitzB p R (Psi R) = (-1) ^ R.2.val := by
  unfold toeplitzB
  set t := elt R.1 R.2
  have ht := elt_mem R.1 R.2
  rw [Finset.sum_eq_single t]
  · unfold wedgeCoef
    have h1 : t ∉ (Psi R).1.1 := by rw [Psi_fst]; exact Finset.notMem_erase t _
    have h2 : R.1.1 = insert t (Psi R).1.1 := by rw [Psi_fst, Finset.insert_erase ht]
    have hle := elt_le R.1 R.2
    have h3 : (R.2 : ℤ) - ((Psi R).2 : ℤ) = (t : ℤ) - p := by
      have e : (((Psi R).2 : ℕ) : ℤ) = ((R.2.val + p - t.val : ℕ) : ℤ) := by rw [Psi_snd]
      omega
    have h4 : ((Psi R).1.1.filter (· < t)).card = R.2.val := by
      rw [Psi_fst, ← rk, rk_erase_self, rk_elt]
    rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h3, h4, mul_one]
  · intro v _ hv
    unfold wedgeCoef
    have hnot : ¬ (v ∉ (Psi R).1.1 ∧ R.1.1 = insert v (Psi R).1.1) := by
      rintro ⟨hvS, hT⟩
      apply hvS
      rw [Psi_fst]
      have hvT : v ∈ R.1.1 := by rw [hT]; exact Finset.mem_insert_self v _
      exact Finset.mem_erase.mpr ⟨hv, hvT⟩
    rw [ite_eq_right hnot, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- A nonzero entry at `((T, j), (S, c))` comes from `v ∉ S` with `T = S ∪ {v}` and `j − c = v − p`. -/
theorem support {R : Rw p} {C : Cl p} (h : toeplitzB p R C ≠ 0) :
    ∃ v : Fin (2 * p + 1), v ∉ C.1.1 ∧ R.1.1 = insert v C.1.1 ∧ (R.2 : ℤ) - C.2 = (v : ℤ) - p := by
  unfold toeplitzB at h
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  unfold wedgeCoef at hv
  by_cases h1 : v ∉ C.1.1 ∧ R.1.1 = insert v C.1.1
  · by_cases h2 : (R.2 : ℤ) - C.2 = (v : ℤ) - p
    · exact ⟨v, h1.1, h1.2, h2⟩
    · rw [ite_eq_right h2, mul_zero] at hv
      exact absurd rfl hv
  · rw [ite_eq_right h1, zero_mul] at hv
    exact absurd rfl hv

/-- The potential `κ(T, j) = ∑_{x ∈ T, x ≥ t_j} 2^x`. -/
noncomputable def kap (R : Rw p) : ℕ := ∑ x ∈ R.1.1.filter (fun x => elt R.1 R.2 ≤ x), 2 ^ x.val

/-- Off-diagonal nonzero entries increase the potential. -/
theorem kap_lt {R R' : Rw p} (h : toeplitzB p R (Psi R') ≠ 0) (hne : R ≠ R') : kap R < kap R' := by
  obtain ⟨v, hvS, hT, hshift⟩ := support h
  set t := elt R.1 R.2 with ht_def
  set w := elt R'.1 R'.2 with hw_def
  have hS : (Psi R').1.1 = R'.1.1.erase w := Psi_fst R'
  set S := (Psi R').1.1
  have hwle := elt_le R'.1 R'.2
  have hshift' : (v : ℤ) - R.2.val = (w : ℤ) - R'.2.val := by
    have e : (((Psi R').2 : ℕ) : ℤ) = ((R'.2.val + p - w.val : ℕ) : ℤ) := by rw [Psi_snd]
    omega
  have hvT : v ∈ R.1.1 := by rw [hT]; exact Finset.mem_insert_self v _
  have hwT' : w ∈ R'.1.1 := elt_mem R'.1 R'.2
  have hwS : w ∉ S := by rw [hS]; exact Finset.notMem_erase w _
  have htT : t ∈ R.1.1 := elt_mem R.1 R.2
  have rkSw : rk S w = R'.2.val := by rw [hS, rk_erase_self, rk_elt]
  have rkSv : rk S v = rk R.1.1 v := by
    rw [hT]
    unfold rk
    congr 1
    ext y
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd (h1 ▸ h2) (lt_irrefl v)
      · exact ⟨h1, h2⟩
  have gw := rk_add_gapC S w
  have gv := rk_add_gapC S v
  rw [rkSw] at gw
  rw [rkSv] at gv
  have hmemT : ∀ x, x ∈ R.1.1 ↔ x = v ∨ x ∈ S := fun x => by rw [hT, Finset.mem_insert]
  have hmemT' : ∀ x, x ∈ R'.1.1 ↔ x = w ∨ x ∈ S := fun x => by
    rw [hS, Finset.mem_erase]
    constructor
    · intro hx
      by_cases hxw : x = w
      · exact Or.inl hxw
      · exact Or.inr ⟨hxw, hx⟩
    · rintro (rfl | ⟨-, hx⟩)
      · exact hwT'
      · exact hx
  rcases lt_trichotomy v t with hvt | hvt | hvt
  · -- left step
    have hu : rk R.1.1 v < R.2.val := by rw [← rk_elt R.1 R.2]; exact rk_strict _ hvT hvt
    have hwv : w < v := by
      by_contra hc
      have := gapC_mono S (not_lt.mp hc)
      omega
    unfold kap
    rw [← ht_def, ← hw_def]
    refine Finset.sum_lt_sum_of_subset (fun x hx => ?_) (i := w) ?_ ?_ (by positivity) (fun _ _ _ => Nat.zero_le _)
    · obtain ⟨hxT, htx⟩ := mem_filter.mp hx
      have hvx : v < x := lt_of_lt_of_le hvt htx
      have hxS : x ∈ S := ((hmemT x).mp hxT).resolve_left (ne_of_gt hvx)
      exact mem_filter.mpr ⟨(hmemT' x).mpr (Or.inr hxS), (lt_trans hwv hvx).le⟩
    · exact mem_filter.mpr ⟨hwT', le_rfl⟩
    · intro hw
      have hwT := (mem_filter.mp hw).1
      rcases (hmemT w).mp hwT with h1 | h1
      · exact absurd h1 (ne_of_lt hwv)
      · exact hwS h1
  · -- the diagonal case: `R = R'`
    exfalso
    apply hne
    apply Psi_injective
    have hle := elt_le R.1 R.2
    apply Prod.ext
    · apply Subtype.ext
      rw [Psi_fst, ← ht_def, ← hvt, hT, Finset.erase_insert hvS]
    · apply Fin.ext
      rw [Psi_snd, Psi_snd, ← ht_def, ← hw_def, ← hvt]
      omega
  · -- right step
    have hu : R.2.val < rk R.1.1 v := by rw [← rk_elt R.1 R.2]; exact rk_strict _ htT hvt
    have hvw : v < w := by
      by_contra hc
      have := gapC_mono S (not_lt.mp hc)
      omega
    unfold kap
    rw [← ht_def, ← hw_def]
    refine colex (w := w) (fun x hwx => ?_) (mem_filter.mpr ⟨hwT', le_rfl⟩) (fun hw => ?_)
    · have hvx : v < x := lt_trans hvw hwx
      have htx : t ≤ x := (lt_trans hvt hvx).le
      simp only [mem_filter]
      rw [hmemT, hmemT']
      constructor
      · rintro ⟨h1 | h1, -⟩
        · exact absurd h1 (ne_of_gt hvx)
        · exact ⟨Or.inr h1, hwx.le⟩
      · rintro ⟨h1 | h1, -⟩
        · exact absurd h1 (ne_of_gt hwx)
        · exact ⟨Or.inr h1, htx⟩
    · have hwT := (mem_filter.mp hw).1
      rcases (hmemT w).mp hwT with h1 | h1
      · exact absurd h1 (ne_of_gt hvw)
      · exact hwS h1

end Toep

open Toep

/-- **Theorem 1.1(3)**: `B_p` is permutation-equivalent to an upper-triangular matrix with diagonal `±1`, hence of
full rank over every field. -/
theorem thm_toeplitz : stmt_thm_toeplitz := by
  intro p _
  set N := (p + 1) * Nat.choose (2 * p + 1) p with hN
  have hcard : Fintype.card (Rw p) = N := card_Rw
  -- sort the rows by the potential
  let ι : Rw p → ℕ := fun R => (Fintype.equivFin (Rw p) R : ℕ)
  have hι : ∀ R, ι R < Fintype.card (Rw p) := fun R => (Fintype.equivFin (Rw p) R).isLt
  let key : Rw p → ℕ := fun R => ι R + kap R * Fintype.card (Rw p)
  have hkey_inj : Function.Injective key := by
    intro R R' h
    have h1 : key R % Fintype.card (Rw p) = key R' % Fintype.card (Rw p) := by rw [h]
    simp only [key, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hι _)] at h1
    exact (Fintype.equivFin (Rw p)).injective (Fin.ext h1)
  have hkey_lt : ∀ R R', kap R < kap R' → key R < key R' := by
    intro R R' h
    have h1 := hι R
    have h2 : (kap R + 1) * Fintype.card (Rw p) ≤ kap R' * Fintype.card (Rw p) :=
      Nat.mul_le_mul_right _ h
    simp only [key]
    nlinarith
  let K : Finset ℕ := univ.image key
  have hK : K.card = N := by rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, hcard]
  let iso := K.orderIsoOfFin hK
  let f : Rw p → K := fun R => ⟨key R, Finset.mem_image_of_mem _ (Finset.mem_univ R)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun R R' h => hkey_inj (congrArg Subtype.val h), fun k => ?_⟩
    obtain ⟨R, -, hR⟩ := Finset.mem_image.mp k.2
    exact ⟨R, Subtype.ext hR⟩
  let E := Equiv.ofBijective f hf
  let e₁ : Fin N ≃ Rw p := iso.toEquiv.trans E.symm
  have he₁ : ∀ i, key (e₁ i) = (iso i : ℕ) := fun i => by
    have : f (e₁ i) = iso i := E.apply_symm_apply (iso i)
    exact congrArg Subtype.val this
  have hmono : ∀ i j, key (e₁ i) < key (e₁ j) → i < j := by
    intro i j h
    rw [he₁, he₁] at h
    exact iso.lt_iff_lt.mp h
  let e₂ : Fin N ≃ Cl p := e₁.trans (Equiv.ofBijective Psi Psi_bijective)
  have he₂ : ∀ j, e₂ j = Psi (e₁ j) := fun j => rfl
  have htri : ∀ i j, j < i → toeplitzB p (e₁ i) (e₂ j) = 0 := by
    intro i j hji
    by_contra hnz
    rw [he₂] at hnz
    by_cases heq : e₁ i = e₁ j
    · exact absurd (e₁.injective heq) (ne_of_gt hji)
    · exact absurd (hmono i j (hkey_lt _ _ (kap_lt hnz heq))) (not_lt.mpr hji.le)
  have hdiag : ∀ i, toeplitzB p (e₁ i) (e₂ i) = 1 ∨ toeplitzB p (e₁ i) (e₂ i) = -1 := by
    intro i
    rw [he₂, Toep.diag]
    exact neg_one_pow_eq_or ℤ _
  refine ⟨⟨e₁, e₂, htri, hdiag⟩, fun F _ => ?_⟩
  -- full rank over every field
  let A : Matrix (Fin N) (Fin N) ℤ := (toeplitzB p).submatrix e₁ e₂
  have hA : A.IsUpperTriangular := fun i j hji => htri i j hji
  have hdet : IsUnit A.det := by
    rw [det_of_isUpperTriangular hA, IsUnit.prod_univ_iff]
    intro i
    show IsUnit (toeplitzB p (e₁ i) (e₂ i))
    rcases hdiag i with h | h
    · rw [h]
      exact isUnit_one
    · rw [h]
      exact isUnit_one.neg
  have hAF : IsUnit (A.map (Int.cast : ℤ → F)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have e : (Int.castRingHom F) A.det = (A.map (Int.cast : ℤ → F)).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Int.coe_castRingHom]
    rw [← e]
    exact hdet.map _
  have hrank := Matrix.rank_of_isUnit _ hAF
  rw [Fintype.card_fin] at hrank
  rw [← hrank]
  exact (Matrix.rank_submatrix ((toeplitzB p).map (Int.cast : ℤ → F)) e₁ e₂).symm

end MLNC
