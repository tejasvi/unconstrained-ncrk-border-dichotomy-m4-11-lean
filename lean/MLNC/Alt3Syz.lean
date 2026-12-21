import MLNC.Spec7
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Lemma 3.2: the linear syzygies of `Alt_3`

Let `u, s, t ∈ V^∨` be linearly independent. Then `B ↦ (u(B), s(B), t(B))` is onto `K³` (a nonzero functional on
`K³` vanishing on the image would give a linear relation among `u, s, t`); choose `B_u, B_s, B_t` mapping to the
standard basis. For a row `r` with `r(B) A(B) = 0`, the three entries read `u r₁ + t r₂ = 0`, `u r₀ + s r₂ = 0`,
`t r₀ − s r₁ = 0` pointwise. Evaluating at `B_u + C`, `B_t + C` for `C ∈ ker u ∩ ker s ∩ ker t` shows that every
`r_i` vanishes on this kernel, so `r_i = r_i(B_u) u + r_i(B_s) s + r_i(B_t) t`; evaluating the three equations at
`B_u, B_t, B_u + B_s, B_u + B_t, B_s + B_t` then forces `r = γ (s, t, −u)` with `γ = r₀(B_s)`. The column case leads
to the same three equations.
-/

namespace MLNC

open Matrix

namespace Alt3

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem surj (u s t : Module.Dual K V) (h : LinearIndependent K ![u, s, t]) :
    ∀ x : Fin 3 → K, ∃ B : V, u B = x 0 ∧ s B = x 1 ∧ t B = x 2 := by
  let Φ : V →ₗ[K] (Fin 3 → K) := LinearMap.pi ![u, s, t]
  have hΦ : LinearMap.range Φ = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    apply hf
    set c : Fin 3 → K := fun i => f fun j => if i = j then 1 else 0 with hc
    have hzero : ∀ B, u B * c 0 + s B * c 1 + t B * c 2 = 0 := by
      intro B
      have hmem : f (Φ B) ∈ (LinearMap.range Φ).map f := Submodule.mem_map_of_mem (LinearMap.mem_range_self Φ B)
      rw [hmap, Submodule.mem_bot, LinearMap.pi_apply_eq_sum_univ, Fin.sum_univ_three] at hmem
      simpa [Φ, hc] using hmem
    have hcomb : ∑ i, c i • ![u, s, t] i = 0 := by
      refine LinearMap.ext fun B => ?_
      simp [Fin.sum_univ_three]
      linear_combination hzero B
    have hc0 := Fintype.linearIndependent_iff.1 h c hcomb
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp only [LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [show f (fun j => if i = j then 1 else 0) = c i from rfl, hc0 i,
      smul_zero]
  intro x
  obtain ⟨B, hB⟩ := LinearMap.range_eq_top.1 hΦ x
  exact ⟨B, by simpa [Φ] using congrFun hB 0, by simpa [Φ] using congrFun hB 1, by simpa [Φ] using congrFun hB 2⟩

/-- The common core of the row and column statements. -/
theorem core (u s t : Module.Dual K V) (hsurj : ∀ x : Fin 3 → K, ∃ B : V, u B = x 0 ∧ s B = x 1 ∧ t B = x 2)
    (r : Fin 3 → Module.Dual K V) (h0 : ∀ B, u B * r 1 B + t B * r 2 B = 0)
    (h1 : ∀ B, u B * r 0 B + s B * r 2 B = 0) (h2 : ∀ B, t B * r 0 B - s B * r 1 B = 0) :
    ∃ γ : K, r = γ • ![s, t, -u] := by
  obtain ⟨Bu, hu1, hs1, ht1⟩ := hsurj ![1, 0, 0]
  obtain ⟨Bs, hu2, hs2, ht2⟩ := hsurj ![0, 1, 0]
  obtain ⟨Bt, hu3, hs3, ht3⟩ := hsurj ![0, 0, 1]
  simp at hu1 hs1 ht1 hu2 hs2 ht2 hu3 hs3 ht3
  -- values of the `r_i` on `B_u, B_s, B_t`
  have a1 := h0 Bu
  have a2 := h0 Bt
  have a3 := h0 (Bu + Bs)
  have a4 := h0 (Bs + Bt)
  have b1 := h1 Bu
  have b2 := h1 (Bu + Bt)
  have b3 := h1 (Bu + Bs)
  have c1 := h2 (Bs + Bt)
  simp only [map_add, hu1, hs1, ht1, hu2, hs2, ht2, hu3, hs3, ht3] at a1 a2 a3 a4 b1 b2 b3 c1
  have e10 : r 1 Bu = 0 := by linear_combination a1
  have e22 : r 2 Bt = 0 := by linear_combination a2
  have e11 : r 1 Bs = 0 := by linear_combination a3 - a1
  have e21 : r 2 Bs = 0 := by linear_combination a4 - a2
  have e00 : r 0 Bu = 0 := by linear_combination b1
  have e02 : r 0 Bt = 0 := by linear_combination b2 - b1
  have e12 : r 1 Bt = r 0 Bs := by linear_combination e02 - e11 - c1
  have e20 : r 2 Bu = -r 0 Bs := by linear_combination b3 - b1 - e21
  -- every `r_i` vanishes on `ker u ∩ ker s ∩ ker t`
  have hker : ∀ C, u C = 0 → s C = 0 → t C = 0 → ∀ i, r i C = 0 := by
    intro C hu hs ht i
    have k0 := h1 (Bu + C)
    have k1 := h0 (Bu + C)
    have k2 := h0 (Bt + C)
    simp only [map_add, hu1, hs1, ht1, hu3, ht3, hu, hs, ht] at k0 k1 k2
    fin_cases i
    · show r 0 C = 0
      linear_combination k0 - e00
    · show r 1 C = 0
      linear_combination k1 - e10
    · show r 2 C = 0
      linear_combination k2 - e22
  -- the decomposition `B = u(B) B_u + s(B) B_s + t(B) B_t + C`
  have hdec : ∀ i B, r i B = u B * r i Bu + s B * r i Bs + t B * r i Bt := by
    intro i B
    have hC := hker (B - u B • Bu - s B • Bs - t B • Bt)
      (by simp [hu1, hu2, hu3]) (by simp [hs1, hs2, hs3]) (by simp [ht1, ht2, ht3]) i
    simp only [map_sub, map_smul, smul_eq_mul] at hC
    linear_combination hC
  refine ⟨r 0 Bs, ?_⟩
  funext i
  ext B
  fin_cases i
  · show r 0 B = (r 0 Bs • s) B
    rw [hdec 0 B, e00, e02, LinearMap.smul_apply, smul_eq_mul]
    ring
  · show r 1 B = (r 0 Bs • t) B
    rw [hdec 1 B, e10, e11, e12, LinearMap.smul_apply, smul_eq_mul]
    ring
  · show r 2 B = (r 0 Bs • -u) B
    rw [hdec 2 B, e20, e21, e22, LinearMap.smul_apply, smul_eq_mul, LinearMap.neg_apply]
    ring

theorem vecMul_alt3 (x : Fin 3 → K) (u s t : K) :
    vecMul x (alt3 u s t) = ![-(x 1 * u) - x 2 * t, x 0 * u + x 2 * s, x 0 * t - x 1 * s] := by
  ext j
  fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_three, alt3] <;> ring

theorem alt3_mulVec (x : Fin 3 → K) (u s t : K) :
    alt3 u s t *ᵥ x = ![u * x 1 + t * x 2, -(u * x 0) - s * x 2, -(t * x 0) + s * x 1] := by
  ext j
  fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three, alt3]
  ring

end Alt3

/-- **Lemma 3.2**: the linear syzygies of `Alt_3(u, s, t)` (rows and columns) are the multiples of `(s, t, −u)`. -/
theorem lem_alt3_syz : stmt_lem_alt3_syz := by
  intro K _ _ V _ _ _ u s t hli
  have hsurj := Alt3.surj u s t hli
  refine ⟨fun r hr => ?_, fun q hq => ?_⟩
  · refine Alt3.core u s t hsurj r (fun B => ?_) (fun B => ?_) (fun B => ?_)
    all_goals have e := hr B
    all_goals rw [Alt3.vecMul_alt3] at e
    · have e0 : -(r 1 B * u B) - r 2 B * t B = 0 := by simpa using congrFun e 0
      linear_combination -e0
    · have e1 : r 0 B * u B + r 2 B * s B = 0 := by simpa using congrFun e 1
      linear_combination e1
    · have e2 : r 0 B * t B - r 1 B * s B = 0 := by simpa using congrFun e 2
      linear_combination e2
  · refine Alt3.core u s t hsurj q (fun B => ?_) (fun B => ?_) (fun B => ?_)
    all_goals have e := hq B
    all_goals rw [Alt3.alt3_mulVec] at e
    · have e0 : u B * q 1 B + t B * q 2 B = 0 := by simpa using congrFun e 0
      linear_combination e0
    · have e1 : -(u B * q 0 B) - s B * q 2 B = 0 := by simpa using congrFun e 1
      linear_combination -e1
    · have e2 : -(t B * q 0 B) + s B * q 1 B = 0 := by simpa using congrFun e 2
      linear_combination -e2

end MLNC
