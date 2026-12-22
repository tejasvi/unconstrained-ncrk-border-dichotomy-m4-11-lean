module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Linear syzygies of `Alt₃` (Lemma 3.2)

`Alt₃(u, s, t) = (0 u t; −u 0 −s; −t s 0)`. Let `u, s, t` be linearly independent linear forms on a
vector space `L` over a field `K`. If a row vector `r` of linear forms satisfies `r(B) Alt₃(u(B), s(B),
t(B)) = 0` for all `B ∈ L`, then `r = γ (s, t, −u)` for some `γ ∈ K`; symmetrically for column vectors.
(The paper states this over an algebraically closed field and a finite-dimensional `L`; the proof below
works over every field: `r` vanishes on `ker u ∩ ker s ∩ ker t`, so `r` is a combination of `u, s, t`,
and the coefficients are read off at five points.)

* `alt3_row_syzygy`, `alt3_col_syzygy`.
-/

@[expose] public section

namespace PaperIII

open Matrix

variable {K : Type*} [Field K]

/-- `Alt₃(u, s, t)`. -/
def alt3 (u s t : K) : Matrix (Fin 3) (Fin 3) K := !![0, u, t; -u, 0, -s; -t, s, 0]

theorem alt3_mulVec (u s t : K) (q : Fin 3 → K) :
    (alt3 u s t).mulVec q = -Matrix.vecMul q (alt3 u s t) := by
  ext i
  fin_cases i <;>
    simp [alt3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail] <;> ring

variable {L : Type*} [AddCommGroup L] [Module K L]

/-- Linearly independent `u, s, t` take every value: points `B₁, B₂, B₃` with `(u, s, t)(Bᵢ) = eᵢ`. -/
theorem exists_dual_points (u s t : L →ₗ[K] K) (hind : LinearIndependent K ![u, s, t]) :
    ∃ B₁ B₂ B₃ : L, u B₁ = 1 ∧ s B₁ = 0 ∧ t B₁ = 0 ∧ u B₂ = 0 ∧ s B₂ = 1 ∧ t B₂ = 0 ∧
      u B₃ = 0 ∧ s B₃ = 0 ∧ t B₃ = 1 := by
  let Φ : L →ₗ[K] (Fin 3 → K) := LinearMap.pi ![u, s, t]
  have hsurj : LinearMap.range Φ = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    have hcomb : ∀ B : L, f (Φ B) = 0 := fun B => by
      have : f (Φ B) ∈ (LinearMap.range Φ).map f := ⟨Φ B, ⟨B, rfl⟩, rfl⟩
      rw [hf] at this
      exact (Submodule.mem_bot K).mp this
    -- `f v = ∑ᵢ f(eᵢ) vᵢ`
    have hf_apply : ∀ v : Fin 3 → K, f v = ∑ i, f (Pi.single i 1) * v i := by
      intro v
      conv_lhs => rw [show v = ∑ i, v i • Pi.single i 1 by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul, mul_comm]
    have hzero : ∑ i, f (Pi.single i 1) • ![u, s, t] i = 0 := by
      ext B
      have := hcomb B
      rw [hf_apply] at this
      simpa [Φ, Fin.sum_univ_three, LinearMap.pi_apply] using this
    have hc := Fintype.linearIndependent_iff.mp hind _ hzero
    apply hf0
    refine LinearMap.ext fun v => ?_
    rw [hf_apply v]
    simp [hc]
  have h1 : Pi.single 0 1 ∈ LinearMap.range Φ := hsurj ▸ Submodule.mem_top
  have h2 : Pi.single 1 1 ∈ LinearMap.range Φ := hsurj ▸ Submodule.mem_top
  have h3 : Pi.single 2 1 ∈ LinearMap.range Φ := hsurj ▸ Submodule.mem_top
  obtain ⟨B₁, hB₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  obtain ⟨B₃, hB₃⟩ := h3
  refine ⟨B₁, B₂, B₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact (congrFun hB₁ 0).trans (by simp)
    | exact (congrFun hB₁ 1).trans (by simp)
    | exact (congrFun hB₁ 2).trans (by simp)
    | exact (congrFun hB₂ 0).trans (by simp)
    | exact (congrFun hB₂ 1).trans (by simp)
    | exact (congrFun hB₂ 2).trans (by simp)
    | exact (congrFun hB₃ 0).trans (by simp)
    | exact (congrFun hB₃ 1).trans (by simp)
    | exact (congrFun hB₃ 2).trans (by simp)

/-- **Lemma 3.2 (rows).** -/
theorem alt3_row_syzygy (u s t : L →ₗ[K] K) (hind : LinearIndependent K ![u, s, t])
    (r : Fin 3 → L →ₗ[K] K)
    (hr : ∀ B, Matrix.vecMul (fun i => r i B) (alt3 (u B) (s B) (t B)) = 0) :
    ∃ γ : K, r = γ • ![s, t, -u] := by
  obtain ⟨B₁, B₂, B₃, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := exists_dual_points u s t hind
  -- the three components of `r(B) Alt₃ = 0`
  have e1 : ∀ B, -(u B * r 1 B) - t B * r 2 B = 0 := fun B => by
    have := congrFun (hr B) 0
    simp [alt3, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at this
    linear_combination this
  have e2 : ∀ B, u B * r 0 B + s B * r 2 B = 0 := fun B => by
    have := congrFun (hr B) 1
    simp [alt3, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at this
    linear_combination this
  have e3 : ∀ B, t B * r 0 B - s B * r 1 B = 0 := fun B => by
    have := congrFun (hr B) 2
    simp [alt3, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at this
    linear_combination this
  -- each `r i` is the combination of `u, s, t` with coefficients `r i Bⱼ`
  have hcomb : ∀ i B, r i B = r i B₁ * u B + r i B₂ * s B + r i B₃ * t B := by
    intro i B
    set C := B - u B • B₁ - s B • B₂ - t B • B₃ with hCdef
    have hu : u C = 0 := by simp [hCdef, h11, h21, h31]
    have hs : s C = 0 := by simp [hCdef, h12, h22, h32]
    have ht : t C = 0 := by simp [hCdef, h13, h23, h33]
    -- `Alt₃` vanishes at `C`, so `r(C) Alt₃(B') = 0` for all `B'`; at `B₁`, `B₃` this gives `r(C) = 0`
    have a := e1 (B₁ + C)
    have a' := e1 B₁
    have b := e2 (B₁ + C)
    have b' := e2 B₁
    have c := e1 (B₃ + C)
    have c' := e1 B₃
    simp only [map_add, hu, hs, ht, h11, h12, h13, h31, h33] at a a' b b' c c'
    have r0C : r 0 C = 0 := by linear_combination b - b'
    have r1C : r 1 C = 0 := by linear_combination (-1 : K) * a + a'
    have r2C : r 2 C = 0 := by linear_combination (-1 : K) * c + c'
    have riC : r i C = 0 := by
      fin_cases i
      · exact r0C
      · exact r1C
      · exact r2C
    simp only [hCdef, map_sub, map_smul, smul_eq_mul] at riC
    linear_combination riC
  -- the coefficients, from the identities at `B₁, B₂, B₃, B₁ + B₂, B₂ + B₃`
  have a1 : r 0 B₁ = 0 := by
    have := e2 B₁; simp only [h11, h12] at this; linear_combination this
  have c1 : r 0 B₃ = 0 := by
    have := e3 B₃; simp only [h33, h32] at this; linear_combination this
  have a2 : r 1 B₁ = 0 := by
    have := e1 B₁; simp only [h11, h13] at this; linear_combination (-1 : K) * this
  have b2 : r 1 B₂ = 0 := by
    have := e3 B₂; simp only [h23, h22] at this; linear_combination (-1 : K) * this
  have b3 : r 2 B₂ = 0 := by
    have := e2 B₂; simp only [h21, h22] at this; linear_combination this
  have c3 : r 2 B₃ = 0 := by
    have := e1 B₃; simp only [h31, h33] at this; linear_combination (-1 : K) * this
  have c2 : r 1 B₃ = r 0 B₂ := by
    have := e3 (B₂ + B₃)
    simp only [map_add, h22, h23, h32, h33] at this
    linear_combination (-1 : K) * this + c1 - b2
  have a3 : r 2 B₁ = -r 0 B₂ := by
    have := e2 (B₁ + B₂)
    simp only [map_add, h11, h12, h21, h22] at this
    linear_combination this - a1 - b3
  refine ⟨r 0 B₂, ?_⟩
  funext i
  ext B
  fin_cases i
  · simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    simp
    linear_combination hcomb 0 B + u B * a1 + t B * c1
  · simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    simp
    linear_combination hcomb 1 B + u B * a2 + s B * b2 + t B * c2
  · simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    simp
    linear_combination hcomb 2 B + u B * a3 + s B * b3 + t B * c3

/-- **Lemma 3.2 (columns).** -/
theorem alt3_col_syzygy (u s t : L →ₗ[K] K) (hind : LinearIndependent K ![u, s, t])
    (q : Fin 3 → L →ₗ[K] K)
    (hq : ∀ B, (alt3 (u B) (s B) (t B)).mulVec (fun i => q i B) = 0) :
    ∃ γ : K, q = γ • ![s, t, -u] := by
  refine alt3_row_syzygy u s t hind q fun B => ?_
  have := hq B
  rw [alt3_mulVec, neg_eq_zero] at this
  exact this

end PaperIII

end
