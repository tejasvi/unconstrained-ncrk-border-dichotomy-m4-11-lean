/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.Lower
import PaperVI.InstCert

/-!
# The `12 × 12` `δ = 2` counterexample (Paper VI, Theorem 1.3(3))

The three-dimensional space `L = span{A_t, A_x, A_y} ⊆ Mat_{12 × 12}(K)` of
`M(t, x, y) = [[P, B], [C, 0_{4 × 4}]]`, `P = [[t I₄, x I₄], [t C₂, x C₂]]`, `B = diag(B₀, B₀)`,
`C = diag(B₀ᵀ, B₀ᵀ)`, `B₀ = [[t, 0], [x, t], [y, x], [0, y]]` (`PaperVI.InstCert`), has `crk L = 10` and `ncrk L = 12`.

* `crk ≤ 10` (every field): for `t ≠ 0` the two vectors `κ = (x k, −t k, 0)`, with `k = (x² − t y, −t x, t², 0)`
  and `k = (x y, −t y, 0, t²)` (a basis of `ker B₀ᵀ`), are independent and killed by `M(t, x, y)`; for `t = 0` the
  vectors `e₁` and `(0, y², −x y, x², 0, …)` are. (The source bounds the rank via `ker C = ker B₀ᵀ ⊕ ker B₀ᵀ`.)
* `crk ≥ 10`: a `10 × 10` submatrix of `M(1, 0, 1)` has an integer inverse (`inst_S_mul`).
* `ncrk ≥ 12`: the blow-up bound `rank (∑_i A_i ⊗ T_i) ≤ k · ncrk L` (`rank_blowup_le`, an elementary form of Paper
  III Theorem 1.1(1)), with the `24 × 24` blow-up at `R_t, R_x, R_y`, which has an integer inverse (`inst_Z_mul`).

Not formalized: the constant-rank property of `B` and `C` on `ℙ²` (which places `L` in the setting of Theorem
1.3(1) and gives `δ = crk − (k_Q + k_R) = 2`), and parts (1)–(2) of Theorem 1.3. What is formalized is the rank
data `crk L = 10`, `ncrk L = 12` of the source's explicit space, over every field.

For a finite field `K`, `crk` here is the maximum rank over `K`-points, not the paper's generic rank over `F̄`; the
paper's statement is the instance `K = F̄`, since all coefficients are integers.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVI

variable {K : Type*} [Field K]

section Blowup

/-- The blow-up `∑_i A_i ⊗ T_i`, with rows `(a, r)` and columns `(j, c)`. -/
def blowupMat {ι m n k : Type*} [Fintype ι] (A : ι → Matrix m n K) (T : ι → Matrix k k K) :
    Matrix (m × k) (n × k) K :=
  fun p q => ∑ i, A i p.1 q.1 * T i p.2 q.2

/-- **Blow-up bound**: if every `A_i ∈ L`, then `rank (∑_i A_i ⊗ T_i) ≤ k · ncrk L`. (A compression `(U, Y)` of `L`
gives `Z(U^k) ⊆ Y^k`.) -/
theorem rank_blowup_le {ι m n k : Type*} [Fintype ι] [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (L : Submodule K (Matrix m n K)) (A : ι → Matrix m n K)
    (hA : ∀ i, A i ∈ L) (T : ι → Matrix k k K) :
    (blowupMat A T).rank ≤ Fintype.card k * ncrk L := by
  classical
  obtain ⟨U, Y, hc, hs⟩ := exists_compression_eq_ncrk L
  let col : k → (n × k → K) →ₗ[K] (n → K) := fun c => LinearMap.funLeft K K (fun j => (j, c))
  let row : k → (m × k → K) →ₗ[K] (m → K) := fun r => LinearMap.funLeft K K (fun a => (a, r))
  let W : Submodule K (n × k → K) := ⨅ c, U.comap (col c)
  let W' : Submodule K (m × k → K) := ⨅ r, Y.comap (row r)
  have hmemW : ∀ v, v ∈ W ↔ ∀ c, (fun j => v (j, c)) ∈ U := fun v =>
    (Submodule.mem_iInf _).trans (forall_congr' fun c => Iff.rfl)
  have hmemW' : ∀ w, w ∈ W' ↔ ∀ r, (fun a => w (a, r)) ∈ Y := fun w =>
    (Submodule.mem_iInf _).trans (forall_congr' fun r => Iff.rfl)
  -- `Z(W) ⊆ W'`
  have hZW : W.map (blowupMat A T).mulVecLin ≤ W' := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' := (hmemW v).mp hv
    refine (hmemW' _).mpr fun r => ?_
    have e : (fun a => ((blowupMat A T).mulVecLin v) (a, r)) =
        ∑ i, ∑ c, T i r c • (A i *ᵥ fun j => v (j, c)) := by
      funext a
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, blowupMat, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      ring
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun c _ =>
      Y.smul_mem _ (hc _ (hA i) _ (hv' c))
  -- `dim W ≥ k · dim U`
  have hWge : Fintype.card k * finrank K U ≤ finrank K W := by
    let φ : (k → U) →ₗ[K] (n × k → K) :=
      { toFun := fun f p => (f p.2 : n → K) p.1
        map_add' := fun f g => by
          funext p
          simp
        map_smul' := fun a f => by
          funext p
          simp }
    have hφ : Function.Injective φ := by
      intro f g h
      funext c
      apply Subtype.ext
      funext j
      have := congrFun h (j, c)
      simpa [φ] using this
    have hrange : LinearMap.range φ ≤ W := by
      rintro _ ⟨f, rfl⟩
      exact (hmemW _).mpr fun c => (f c).2
    have h1 := LinearMap.finrank_range_of_inj hφ
    have h2 : finrank K (k → U) = Fintype.card k * finrank K U := by
      rw [Module.finrank_pi_fintype]
      simp [Finset.sum_const, Finset.card_univ]
    have h3 := Submodule.finrank_mono hrange
    omega
  -- `dim W' ≤ k · dim Y`
  have hW'le : finrank K W' ≤ Fintype.card k * finrank K Y := by
    let ψ : W' →ₗ[K] (k → Y) :=
      { toFun := fun w r => ⟨fun a => (w : m × k → K) (a, r), (hmemW' _).mp w.2 r⟩
        map_add' := fun w w' => by
          funext r
          apply Subtype.ext
          funext a
          simp
        map_smul' := fun a w => by
          funext r
          apply Subtype.ext
          funext b
          simp }
    have hψ : Function.Injective ψ := by
      intro w w' h
      apply Subtype.ext
      funext p
      have := congrArg (fun f => (f p.2 : m → K) p.1) h
      simpa [ψ] using this
    have h1 := LinearMap.finrank_le_finrank_of_injective hψ
    have h2 : finrank K (k → Y) = Fintype.card k * finrank K Y := by
      rw [Module.finrank_pi_fintype]
      simp [Finset.sum_const, Finset.card_univ]
    omega
  -- `rank Z ≤ dim Z(W) + codim W`
  have hF1 := finrank_range_le_map_add (blowupMat A T).mulVecLin W
  have hmap := Submodule.finrank_mono hZW
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Nat.mul_comm] at hF1
  have hUle : finrank K U ≤ Fintype.card n :=
    (Submodule.finrank_le U).trans_eq (Module.finrank_fintype_fun_eq_card K)
  have hk := Nat.mul_le_mul_left (Fintype.card k) hUle
  have hr : (blowupMat A T).rank = finrank K (LinearMap.range (blowupMat A T).mulVecLin) := rfl
  rw [← hs, Nat.mul_add, mul_tsub]
  omega

end Blowup

section Inst

/-- The coefficient matrices `A_t, A_x, A_y` over `K`. -/
def instB (K : Type*) [Field K] : Fin 3 → Matrix (Fin 12) (Fin 12) K :=
  ![instAt.map (Int.castRingHom K), instAx.map (Int.castRingHom K), instAy.map (Int.castRingHom K)]

/-- The blow-up matrices `R_t, R_x, R_y` over `K`. -/
def instR (K : Type*) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K :=
  ![instRt.map (Int.castRingHom K), instRx.map (Int.castRingHom K), instRy.map (Int.castRingHom K)]

/-- **The `δ = 2` counterexample space** `L = span{A_t, A_x, A_y} ⊆ Mat_{12 × 12}(K)`. -/
def instSpace (K : Type*) [Field K] : Submodule K (Matrix (Fin 12) (Fin 12) K) :=
  Submodule.span K (Set.range (instB K))

/-- `c ↦ M(c₀, c₁, c₂) = c₀ A_t + c₁ A_x + c₂ A_y`. -/
def instFam (K : Type*) [Field K] : (Fin 3 → K) →ₗ[K] Matrix (Fin 12) (Fin 12) K where
  toFun c := ∑ i, c i • instB K i
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, smul_smul]

lemma mem_instSpace {A : Matrix (Fin 12) (Fin 12) K} : A ∈ instSpace K ↔ ∃ c, instFam K c = A :=
  Submodule.mem_span_range_iff_exists_fun K

/-- The kernel vectors `(x k, −t k, 0)`, for `k = (x² − t y, −t x, t², 0)` and `k = (x y, −t y, 0, t²)`. -/
def instKer (c : Fin 3 → K) : Matrix (Fin 12) (Fin 2) K :=
  Matrix.of ![![c 1 * (c 1 ^ 2 - c 0 * c 2), c 1 * (c 1 * c 2)],
    ![c 1 * (-(c 0 * c 1)), c 1 * (-(c 0 * c 2))],
    ![c 1 * c 0 ^ 2, 0],
    ![0, c 1 * c 0 ^ 2],
    ![-(c 0) * (c 1 ^ 2 - c 0 * c 2), -(c 0) * (c 1 * c 2)],
    ![-(c 0) * (-(c 0 * c 1)), -(c 0) * (-(c 0 * c 2))],
    ![-(c 0) * c 0 ^ 2, 0],
    ![0, -(c 0) * c 0 ^ 2],
    ![0, 0], ![0, 0], ![0, 0], ![0, 0]]

lemma instFam_mul_ker (c : Fin 3 → K) : instFam K c * instKer c = 0 := by
  ext a j
  fin_cases a <;> fin_cases j <;>
    simp [instFam, instB, instKer, instAt, instAx, instAy, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The kernel vectors for `t = 0`: `e₁` and `(0, y², −x y, x², 0, …)`. -/
def instKer0 (c : Fin 3 → K) : Matrix (Fin 12) (Fin 2) K :=
  Matrix.of ![![1, 0], ![0, c 2 ^ 2], ![0, -(c 1 * c 2)], ![0, c 1 ^ 2], ![0, 0], ![0, 0], ![0, 0],
    ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]]

lemma instFam_mul_ker0 (c : Fin 3 → K) (h0 : c 0 = 0) : instFam K c * instKer0 c = 0 := by
  ext a j
  fin_cases a <;> fin_cases j <;>
    simp [instFam, instB, instKer0, instAt, instAx, instAy, Matrix.mul_apply, Fin.sum_univ_succ, h0] <;> ring

/-- `rank M(t, x, y) ≤ 10` at every point, over every field. -/
theorem rank_instFam_le (c : Fin 3 → K) : (instFam K c).rank ≤ 10 := by
  classical
  have hker : ∀ (Kc : Matrix (Fin 12) (Fin 2) K) (I : Fin 2 → Fin 12), instFam K c * Kc = 0 →
      (Kc.submatrix I id).det ≠ 0 → (instFam K c).rank ≤ 10 := by
    intro Kc I hmul hdet
    have h1 := rank_add_rank_le_of_mul_eq_zero hmul
    have h2 := card_le_rank_of_submatrix_det_ne_zero Kc I id hdet
    simp only [Fintype.card_fin] at h1 h2
    omega
  by_cases ht : c 0 = 0
  · by_cases hx : c 1 = 0
    · by_cases hy : c 2 = 0
      · have h0 : instFam K c = 0 := by
          ext a b
          simp [instFam, ht, hx, hy, Fin.sum_univ_succ]
        rw [h0, Matrix.rank_zero]
        omega
      · refine hker (instKer0 c) ![0, 1] (instFam_mul_ker0 c ht) ?_
        have hsub : (instKer0 c).submatrix ![0, 1] id = !![1, 0; 0, c 2 ^ 2] := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [instKer0]
        rw [hsub, Matrix.det_fin_two_of]
        ring_nf
        exact pow_ne_zero 2 hy
    · refine hker (instKer0 c) ![0, 3] (instFam_mul_ker0 c ht) ?_
      have hsub : (instKer0 c).submatrix ![0, 3] id = !![1, 0; 0, c 1 ^ 2] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [instKer0]
      rw [hsub, Matrix.det_fin_two_of]
      ring_nf
      exact pow_ne_zero 2 hx
  · refine hker (instKer c) ![6, 7] (instFam_mul_ker c) ?_
    have hsub : (instKer c).submatrix ![6, 7] id = !![-(c 0) * c 0 ^ 2, 0; 0, -(c 0) * c 0 ^ 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [instKer]
    rw [hsub, Matrix.det_fin_two_of]
    ring_nf
    exact pow_ne_zero 6 ht

/-- **`crk L ≤ 10`** (over every field). -/
theorem crk_inst_le : crk (instSpace K) ≤ 10 :=
  crk_le_of_forall fun A hA => by
    obtain ⟨c, rfl⟩ := mem_instSpace.mp hA
    exact rank_instFam_le c

/-- **`crk L ≥ 10`** (over every field): a `10 × 10` submatrix of `M(1, 0, 1)` is invertible. -/
theorem ten_le_crk_inst : 10 ≤ crk (instSpace K) := by
  classical
  have hmem : instFam K ![1, 0, 1] ∈ instSpace K := mem_instSpace.mpr ⟨_, rfl⟩
  have heq : instFam K ![1, 0, 1] = (instAt + instAy).map (Int.castRingHom K) := by
    ext a b
    simp [instFam, instB, Fin.sum_univ_succ]
  have hS : ((instAt + instAy).map (Int.castRingHom K)).submatrix instRows instCols *
      instSinv.map (Int.castRingHom K) = 1 := by
    rw [Matrix.submatrix_map, ← Matrix.map_mul, inst_S_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hdet : (((instAt + instAy).map (Int.castRingHom K)).submatrix instRows instCols).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hS
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have := card_le_rank_of_submatrix_det_ne_zero _ instRows instCols hdet
  rw [Fintype.card_fin, ← heq] at this
  exact this.trans (rank_le_crk hmem)

/-- The re-indexing `Fin 24 ≃ Fin 12 × Fin 2`, `I ↦ (⌊I/2⌋, I mod 2)`. -/
def instE : Fin 24 ≃ Fin 12 × Fin 2 where
  toFun I := (instHi I, instLo I)
  invFun p := ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  left_inv I := by
    apply Fin.ext
    simp only [instHi, instLo]
    omega
  right_inv p := by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    ext
    · simp only [instHi]
      omega
    · simp only [instLo]
      omega

/-- **`ncrk L = 12`** (over every field): `ncrk L ≥ rank Z / 2 = 24 / 2` by the blow-up bound. -/
theorem ncrk_inst : ncrk (instSpace K) = 12 := by
  classical
  refine le_antisymm ((ncrk_le_card_width _).trans_eq (Fintype.card_fin 12)) ?_
  have hb := rank_blowup_le (instSpace K) (instB K) (fun i => Submodule.subset_span ⟨i, rfl⟩) (instR K)
  have hZ : (blowupMat (instB K) (instR K)).submatrix instE instE = instZ.map (Int.castRingHom K) := by
    ext I J
    simp [blowupMat, instZ, instE, instB, instR, Fin.sum_univ_succ]
    ring
  have hrank : 24 ≤ (blowupMat (instB K) (instR K)).rank := by
    rw [← Matrix.rank_submatrix _ instE instE, hZ]
    have h1 : instZ.map (Int.castRingHom K) * instZinv.map (Int.castRingHom K) = 1 := by
      rw [← Matrix.map_mul, inst_Z_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    have hdet : (instZ.map (Int.castRingHom K)).det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det h1
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    have := card_le_rank_of_submatrix_det_ne_zero (instZ.map (Int.castRingHom K)) id id
      (by simpa using hdet)
    simpa using this
  rw [Fintype.card_fin] at hb
  omega

/-- **Theorem 1.3(3)** (Paper VI): the `12 × 12` three-dimensional space `L` has `crk L = 10`
and `ncrk L = 12`, over every field `K`. -/
theorem inst_counterexample : crk (instSpace K) = 10 ∧ ncrk (instSpace K) = 12 :=
  ⟨le_antisymm crk_inst_le ten_le_crk_inst, ncrk_inst⟩

end Inst

end PaperVI
