module

public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Generic points of a matrix space

Over an infinite field, finitely many rank conditions `rank φᵢ(B) ≥ kᵢ` (`φᵢ` linear), each satisfied by
some `B ∈ L`, are satisfied simultaneously by some `B ∈ L` (the paper's "nonempty Zariski-open
intersection").

* `exists_det_ne_zero_of_le_rank`, `le_rank_of_det_ne_zero` — `k ≤ rank M` iff `det (X M Y) ≠ 0` for
  some `X : k × p`, `Y : q × k`.
* `finite_bad` — on a line `B₀ + t B₁`, a rank condition holding at `B₀` or at `B₁` fails for only
  finitely many `t`.
* `RankCond`, `exists_common` — the common generic point.
-/

@[expose] public section

namespace PaperIII

open Matrix Polynomial Module

variable {K : Type*} [Field K]

theorem le_rank_of_det_ne_zero {p q : Type*} [Fintype p] [Fintype q] {k : ℕ} (M : Matrix p q K)
    (X : Matrix (Fin k) p K) (Y : Matrix q (Fin k) K) (h : (X * M * Y).det ≠ 0) : k ≤ M.rank := by
  have h1 := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  rw [Fintype.card_fin] at h1
  calc k = (X * M * Y).rank := h1.symm
    _ ≤ (X * M).rank := rank_mul_le_left _ _
    _ ≤ M.rank := rank_mul_le_right _ _

theorem exists_det_ne_zero_of_le_rank {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (M : Matrix p q K) {k : ℕ} (hk : k ≤ M.rank) :
    ∃ (X : Matrix (Fin k) p K) (Y : Matrix q (Fin k) K), (X * M * Y).det ≠ 0 := by
  set R := LinearMap.range M.mulVecLin with hR
  have hRk : finrank K R = M.rank := rfl
  let b : Basis (Fin (finrank K R)) K R := Module.finBasisOfFinrankEq K R rfl
  let w : Fin k → (p → K) := fun i => (b (Fin.castLE (hRk ▸ hk) i) : p → K)
  have hw : LinearIndependent K w := by
    have := (b.linearIndependent.comp _ (Fin.castLE_injective (hRk ▸ hk))).map' R.subtype
      (Submodule.ker_subtype R)
    exact this
  have hmem : ∀ i, w i ∈ R := fun i => (b (Fin.castLE (hRk ▸ hk) i)).2
  choose y hy using fun i => (LinearMap.mem_range.mp (hmem i))
  let Y : Matrix q (Fin k) K := Matrix.of fun a i => y i a
  have hcols : ∀ i, (fun a => (M * Y) a i) = w i := by
    intro i
    ext a
    rw [← hy i]
    simp [Y, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hrankMY : (M * Y).rank = k := by
    rw [rank_eq_finrank_span_cols]
    have hcol' : ∀ i, (M * Y).col i = w i := fun i => by
      ext a; exact congrFun (hcols i) a
    have : Set.range (M * Y).col = Set.range w := by
      ext v
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, (hcol' i).symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, hcol' i⟩
    rw [this, finrank_span_eq_card hw, Fintype.card_fin]
  -- `(M Y)ᵀ` is surjective, so it has a right inverse `Z`; `X := Zᵀ`
  set f := ((M * Y)ᵀ).mulVecLin with hf
  have hsurj : LinearMap.range f = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_fin_fun]
    show ((M * Y)ᵀ).rank = k
    rw [rank_transpose, hrankMY]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective f hsurj
  refine ⟨(LinearMap.toMatrix' g)ᵀ, Y, ?_⟩
  have hZ : (M * Y)ᵀ * LinearMap.toMatrix' g = 1 := by
    have hg' : Matrix.toLin' ((M * Y)ᵀ) ∘ₗ g = LinearMap.id := by
      rw [Matrix.toLin'_apply', ← hf]; exact hg
    have := congrArg LinearMap.toMatrix' hg'
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, LinearMap.toMatrix'_toLin'] at this
    exact this
  have hXMY : (LinearMap.toMatrix' g)ᵀ * M * Y = 1 := by
    rw [Matrix.mul_assoc]
    have := congrArg Matrix.transpose hZ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
    exact this
  rw [hXMY, det_one]
  exact one_ne_zero

/-- On a line `B₀ + t B₁`, a rank condition holding at `B₀` or `B₁` fails for finitely many `t`. -/
theorem finite_bad {m n p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (φ : Matrix m n K →ₗ[K] Matrix p q K) (k : ℕ) (B₀ B₁ : Matrix m n K)
    (h : k ≤ (φ B₀).rank ∨ k ≤ (φ B₁).rank) :
    {t : K | ¬ k ≤ (φ (B₀ + t • B₁)).rank}.Finite := by
  classical
  obtain ⟨X, Y, hXY⟩ : ∃ (X : Matrix (Fin k) p K) (Y : Matrix q (Fin k) K),
      (X * φ B₀ * Y).det ≠ 0 ∨ (X * φ B₁ * Y).det ≠ 0 := by
    rcases h with h | h
    · obtain ⟨X, Y, hd⟩ := exists_det_ne_zero_of_le_rank _ h; exact ⟨X, Y, Or.inl hd⟩
    · obtain ⟨X, Y, hd⟩ := exists_det_ne_zero_of_le_rank _ h; exact ⟨X, Y, Or.inr hd⟩
  set A := X * φ B₁ * Y
  set C₀ := X * φ B₀ * Y
  set P : K[X] := det ((Polynomial.X : K[X]) • A.map Polynomial.C + C₀.map Polynomial.C) with hP
  have hP0 : P ≠ 0 := by
    rcases hXY with h | h
    · intro hz
      have := coeff_det_X_add_C_zero A C₀
      rw [← hP, hz, coeff_zero] at this
      exact h this.symm
    · intro hz
      have := coeff_det_X_add_C_card A C₀
      rw [← hP, hz, coeff_zero] at this
      exact h this.symm
  have heval : ∀ t : K, P.eval t = (X * φ (B₀ + t • B₁) * Y).det := by
    intro t
    have hlin : X * φ (B₀ + t • B₁) * Y = C₀ + t • A := by
      rw [map_add, map_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hlin, hP, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    simp
    ring
  refine (P.roots.toFinset.finite_toSet).subset fun t ht => ?_
  have ht' : ¬ k ≤ (φ (B₀ + t • B₁)).rank := ht
  simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
  rw [heval]
  by_contra hne
  exact ht' (le_rank_of_det_ne_zero _ X Y hne)

/-- A rank condition `rank φ(B) ≥ k` on `Matrix m n K`. -/
structure RankCond (K : Type*) [Field K] (m n : Type*) where
  /-- row type of the target -/
  p : Type
  /-- column type of the target -/
  q : Type
  [fp : Fintype p]
  [fq : Fintype q]
  [dp : DecidableEq p]
  [dq : DecidableEq q]
  /-- the linear map -/
  φ : Matrix m n K →ₗ[K] Matrix p q K
  /-- the rank bound -/
  k : ℕ

attribute [instance] RankCond.fp RankCond.fq RankCond.dp RankCond.dq

/-- `B` satisfies the rank condition `c`. -/
def RankCond.Holds {m n : Type*} (c : RankCond K m n) (B : Matrix m n K) : Prop := c.k ≤ (c.φ B).rank

/-- **Common generic point.** -/
theorem exists_common [Infinite K] {m n : Type*} (L : Submodule K (Matrix m n K))
    (cs : List (RankCond K m n)) (h : ∀ c ∈ cs, ∃ B ∈ L, c.Holds B) :
    ∃ B ∈ L, ∀ c ∈ cs, c.Holds B := by
  induction cs with
  | nil => exact ⟨0, L.zero_mem, fun c hc => by simp at hc⟩
  | cons c cs ih =>
    obtain ⟨B₀, hB₀, h₀⟩ := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    obtain ⟨B₁, hB₁, h₁⟩ := h c List.mem_cons_self
    have hfin : (⋃ d ∈ c :: cs, {t : K | ¬ d.Holds (B₀ + t • B₁)}).Finite := by
      refine Set.Finite.biUnion (List.finite_toSet _) fun d hd => ?_
      refine finite_bad d.φ d.k B₀ B₁ ?_
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Or.inr h₁
      · exact Or.inl (h₀ d hd)
    obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
    refine ⟨B₀ + t • B₁, L.add_mem hB₀ (L.smul_mem t hB₁), fun d hd => ?_⟩
    by_contra hnot
    exact ht (Set.mem_biUnion hd hnot)

end PaperIII

end
