module

public import PaperIII.H12

/-!
# The quantity `δ_M(r)` of Theorem 1.3 (2) and its lower bounds

`δ_M(r) = 2r − max_{x, y ≥ 0, x + y ≤ r} (min(r, M(x)) + min(r, M(y)))`, for the maximum `M(t)` of `ncrk`
over spaces of commutative rank `t`, treated as an abstract function with
`M` monotone, `M ≤ H₁₂` (Theorem 1.2 (1); the paper uses the weaker `H ≥ H₁₂`), and, for (d),
`M(t) ≤ 2t − ⌊(log₂ t)/3⌋ − 2` for `t ≥ 8` (Theorem 1.2 (2)).

* `deltaM`, `le_deltaM_iff` — the definition and its characterization.
* `s2_add_le` — `s₂(x + y) ≤ s₂(x) + s₂(y)`.
* `deltaM_ge_s2` — (a) `δ_M(r) ≥ max(2, s₂(r))` for `r ≥ 2`.
* `deltaM_eight` — (b) `δ_M(8) ≥ 4`.
* `deltaM_ge_log` — (d) `δ_M(r) ≥ 2⌊(log₂ r)/3⌋ + 1` for `r ≥ 4`.
-/

@[expose] public section

namespace PaperIII

/-- `δ_M(r)`. -/
def deltaM (M : ℕ → ℕ) (r : ℕ) : ℕ :=
  2 * r - (Finset.range (r + 1)).sup fun x =>
    (Finset.range (r + 1 - x)).sup fun y => min r (M x) + min r (M y)

/-- `c ≤ δ_M(r)` iff every `x + y ≤ r` has `min(r, M x) + min(r, M y) + c ≤ 2r`. -/
theorem le_deltaM_iff (M : ℕ → ℕ) (r c : ℕ) :
    c ≤ deltaM M r ↔ ∀ x y, x + y ≤ r → min r (M x) + min r (M y) + c ≤ 2 * r := by
  have hbound : ∀ x y, min r (M x) + min r (M y) ≤ 2 * r := fun x y => by omega
  constructor
  · intro h x y hxy
    have hx : x ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    have hy : y ∈ Finset.range (r + 1 - x) := Finset.mem_range.mpr (by omega)
    have h1 := Finset.le_sup (f := fun y => min r (M x) + min r (M y)) hy
    have h2 := Finset.le_sup (f := fun x => (Finset.range (r + 1 - x)).sup fun y =>
      min r (M x) + min r (M y)) hx
    unfold deltaM at h
    omega
  · intro h
    unfold deltaM
    have hsup : ((Finset.range (r + 1)).sup fun x =>
        (Finset.range (r + 1 - x)).sup fun y => min r (M x) + min r (M y)) + c ≤ 2 * r := by
      have : ((Finset.range (r + 1)).sup fun x =>
          (Finset.range (r + 1 - x)).sup fun y => min r (M x) + min r (M y)) ≤ 2 * r - c := by
        refine Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
        rw [Finset.mem_range] at hx hy
        have := h x y (by omega)
        omega
      have hc : c ≤ 2 * r := by have := h 0 0 (by omega); omega
      omega
    omega

/-- **`s₂(x + y) ≤ s₂(x) + s₂(y)`.** -/
theorem s2_add_le : ∀ n x y, x + y = n → s2 (x + y) ≤ s2 x + s2 y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn
    rcases Nat.eq_zero_or_pos (x + y) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
      simp
    rw [s2_rec (x + y), s2_rec x, s2_rec y]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy
    · have e : (x + y) / 2 = x / 2 + y / 2 := by omega
      rw [e]
      have := ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) rfl
      omega
    · have e : (x + y) / 2 = x / 2 + y / 2 := by omega
      rw [e]
      have := ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) rfl
      omega
    · have e : (x + y) / 2 = x / 2 + y / 2 := by omega
      rw [e]
      have := ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) rfl
      omega
    · have e : (x + y) / 2 = (x / 2 + y / 2) + 1 := by omega
      rw [e]
      have h1 := ih ((x / 2 + y / 2) + 1) (by omega) (x / 2 + y / 2) 1 rfl
      have h2 := ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) rfl
      have h3 : s2 1 = 1 := by decide
      omega

theorem one_le_s2 {x : ℕ} (hx : 1 ≤ x) : 1 ≤ s2 x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [s2_rec x]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have := ih (x / 2) (by omega) (by omega); omega
    · omega

theorem s2_le_self (r : ℕ) : s2 r ≤ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [s2]
    · rw [s2_rec r]; have := ih (r / 2) (by omega); omega

theorem H12_add_s2_le (t : ℕ) : H12 t + s2 t ≤ 2 * t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [H12, H12aux, s2]
  · have := H12_closed t ht; omega

variable (M : ℕ → ℕ)

/-- **(a)** `δ_M(r) ≥ max(2, s₂(r))` for `r ≥ 2`. -/
theorem deltaM_ge_s2 (hmono : Monotone M) (hH : ∀ t, M t ≤ H12 t) {r : ℕ}
    (hr : 2 ≤ r) : max 2 (s2 r) ≤ deltaM M r := by
  have hM0 : M 0 = 0 := Nat.le_zero.mp ((hH 0).trans H12_zero.le)
  rw [le_deltaM_iff]
  intro x y hxy
  -- reduce to `x + y = r` by monotonicity
  have hy' : M y ≤ M (r - x) := hmono (by omega)
  have hx1 := hH x
  have hy1 := hH (r - x)
  have hsx := H12_add_s2_le x
  have hsy := H12_add_s2_le (r - x)
  have hsub := s2_add_le r x (r - x) (by omega)
  rw [show x + (r - x) = r by omega] at hsub
  have hs2r : s2 r ≤ r := s2_le_self r
  have hmx : min r (M x) ≤ M x := min_le_right _ _
  have hmy : min r (M y) ≤ M y := min_le_right _ _
  have hmxr : min r (M x) ≤ r := min_le_left _ _
  have hmyr : min r (M y) ≤ r := min_le_left _ _
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · -- `x = 0`: the sum is at most `r`
    have hmax : max 2 (s2 r) ≤ r := max_le hr hs2r
    rw [hM0] at hmx
    omega
  · rcases Nat.eq_zero_or_pos (r - x) with hrx | hrx
    · -- `x = r`, `y = 0`
      obtain rfl : y = 0 := by omega
      have hmax : max 2 (s2 r) ≤ r := max_le hr hs2r
      rw [hM0] at hmy
      omega
    · have h1 := one_le_s2 (x := x) hx0
      have h2 := one_le_s2 (x := r - x) hrx
      have hmax : max 2 (s2 r) ≤ s2 x + s2 (r - x) := max_le (by omega) hsub
      omega

/-- **(b)** `δ_M(8) ≥ 4`. -/
theorem deltaM_eight (hH : ∀ t, M t ≤ H12 t) : 4 ≤ deltaM M 8 := by
  rw [le_deltaM_iff]
  intro x y hxy
  have key : ∀ x ≤ 8, ∀ y ≤ 8, x + y ≤ 8 → min 8 (H12 x) + min 8 (H12 y) + 4 ≤ 16 := by decide
  have h1 : min 8 (M x) ≤ min 8 (H12 x) := min_le_min_left _ (hH x)
  have h2 : min 8 (M y) ≤ min 8 (H12 y) := min_le_min_left _ (hH y)
  have := key x (by omega) y (by omega) hxy
  omega

/-- `4L ≤ 2^L` for `L ≥ 4`. -/
theorem four_mul_le_two_pow : ∀ L, 4 ≤ L → 4 * L ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L _ ih => rw [pow_succ]; omega

theorem two_sub_H12 {t : ℕ} (ht : 3 ≤ t) : H12 t + 2 ≤ 2 * t := by
  rcases Nat.lt_or_ge t 7 with h | h
  · interval_cases t <;> decide
  · have := H12_add_three_le t h; omega

theorem one_sub_H12 {t : ℕ} (ht : 1 ≤ t) : H12 t + 1 ≤ 2 * t := by
  rcases Nat.lt_or_ge t 3 with h | h
  · interval_cases t <;> decide
  · have := two_sub_H12 h; omega

/-- **(d)** `δ_M(r) ≥ 2⌊(log₂ r)/3⌋ + 1` for `r ≥ 4`. -/
theorem deltaM_ge_log (hmono : Monotone M) (hH : ∀ t, M t ≤ H12 t)
    (hlog : ∀ t, 8 ≤ t → M t + (Nat.log 2 t / 3 + 2) ≤ 2 * t) {r : ℕ} (hr : 4 ≤ r) :
    2 * (Nat.log 2 r / 3) + 1 ≤ deltaM M r := by
  rw [le_deltaM_iff]
  -- the target is symmetric; assume `x ≤ y`
  suffices H : ∀ x y, x ≤ y → x + y ≤ r → min r (M x) + min r (M y) + (2 * (Nat.log 2 r / 3) + 1) ≤ 2 * r by
    intro x y hxy
    rcases le_total x y with h | h
    · exact H x y h hxy
    · have := H y x h (by omega); omega
  intro x y hxy hsum
  set L := Nat.log 2 r with hL
  have hpowL : 2 ^ L ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hL2 : 2 ≤ L := by
    have := Nat.log_mono_right (b := 2) hr
    have h4 : Nat.log 2 4 = 2 := by decide
    omega
  have hmx : min r (M x) ≤ M x := min_le_right _ _
  have hmy : min r (M y) ≤ M y := min_le_right _ _
  have hmyr : min r (M y) ≤ r := min_le_left _ _
  rcases Nat.lt_or_ge (4 * x) (r + 1) with hx4 | hx4
  · -- `x ≤ r/4`: the sum is at most `2x + r ≤ 2r − r/2`, and `r/2 ≥ 2⌊L/3⌋ + 1`
    have := hH x
    have hx2 : H12 x ≤ 2 * x := by have := H12_add_s2_le x; omega
    have hr2 : 2 * (L / 3) + 1 ≤ r / 2 := by
      rcases Nat.lt_or_ge L 4 with hL4 | hL4
      · interval_cases L <;> omega
      · have := four_mul_le_two_pow L hL4; omega
    omega
  · -- `x > r/4`, hence `x ≥ 1`, `y ≥ r/2`
    have hx1 : 1 ≤ x := by omega
    rcases Nat.lt_or_ge r 8 with hr8 | hr8
    · -- `4 ≤ r ≤ 7`: target `1`
      have hLr : L / 3 = 0 := by
        have := Nat.log_mono_right (b := 2) (show r ≤ 7 by omega)
        have h7 : Nat.log 2 7 = 2 := by decide
        omega
      have h1 := one_sub_H12 hx1
      have h2 := one_sub_H12 (t := y) (by omega)
      have := hH x; have := hH y
      omega
    rcases Nat.lt_or_ge r 64 with hr64 | hr64
    · -- `8 ≤ r ≤ 63`: target `3`; `x ≥ 3` gives `Δ(x) ≥ 2`
      have hLr : L / 3 = 1 := by
        have h1 := Nat.log_mono_right (b := 2) (show r ≤ 63 by omega)
        have h2 := Nat.log_mono_right (b := 2) hr8
        have h63 : Nat.log 2 63 = 5 := by decide
        have h8 : Nat.log 2 8 = 3 := by decide
        omega
      have h1 := two_sub_H12 (t := x) (by omega)
      have h2 := one_sub_H12 (t := y) (by omega)
      have := hH x; have := hH y
      omega
    · -- `r ≥ 64`: replace `y` by `r − x ≥ r/2` (monotonicity); `x ≥ 17`, `r − x ≥ 32`
      have hyr : M y ≤ M (r - x) := hmono (by omega)
      have hx8 : 8 ≤ x := by omega
      have hy8 : 8 ≤ r - x := by omega
      have h1 := hlog x hx8
      have h2 := hlog (r - x) hy8
      -- `log₂ r ≤ log₂ x + 2` and `log₂ r ≤ log₂ (r − x) + 1`
      have hlx : L ≤ Nat.log 2 x + 2 := by
        have : r ≤ x * 2 * 2 := by omega
        have h := Nat.log_mono_right (b := 2) this
        rw [Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega)] at h
        omega
      have hly : L ≤ Nat.log 2 (r - x) + 1 := by
        have : r ≤ (r - x) * 2 := by omega
        have h := Nat.log_mono_right (b := 2) this
        rw [Nat.log_mul_base (by norm_num) (by omega)] at h
        omega
      omega

end PaperIII

end
