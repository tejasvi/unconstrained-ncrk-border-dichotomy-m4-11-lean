/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.MasterBlk

/-!
# The pointwise core of Proposition 2.2(2)

`N` is the block `Q₀,₁₂(X)` of one member `X`. Its rows are `(C_unc ⊕ (C₁ ⊕ C₂)) ⊕ R_cov` and its columns are
`C_unc ⊕ (J₁' ⊕ J₂')`. It satisfies `N(R_cov, J) = 0` and `Q_c,₂₂ = N(C₂, J₂') = 0`. Further:
* `E = Q₀,₁₂(diag(I_k, 0))` is the identity on `C_unc × C_unc`.
* `A₀ = E + ΛN` and `A₁ = (1 − Λ) N`, where `Λ` keeps the rows outside `C_unc`.
* `rank A₀ ≥ |C_unc| + rank Q_c`, because `ker A₀ ⊆ {(0, z) : Q_c z = 0}` (`rank_A0_ge`).

Let `K₀ = ker Q_c` and `φ'(z) = [A₁(0, z)] ∈ K^{rows}/im A₀` for `z ∈ K₀`; its rank is at most
`indRank A₀ A₁` (`finrank_range_phi_le`). The main inequality, `bhat_core`, is
`rank B̂' + rank Q_Q ≤ |C_unc| + rank Q_c + rank φ' + rank Q_c,₂₁`. Its proof is the paper's rank-nullity count:
for `z ∈ ker φ'`, the vector `(Q_u z, v'_{J₁'})` lies in `ker B̂'`.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV

namespace PaperVII

variable {K : Type*} [Field K]

section Pt

variable {Cu C1 C2 Rc J1 J2 : Type*} [Fintype Cu] [Fintype C1] [Fintype C2] [Fintype Rc] [Fintype J1]
  [Fintype J2] [DecidableEq Cu]

/-- The rows of `C_unc`. -/
def isCuB : (Cu ⊕ (C1 ⊕ C2)) ⊕ Rc → Bool
  | Sum.inl (Sum.inl _) => true
  | _ => false

/-- `E = Q₀,₁₂(diag(I_k, 0))`: the identity on `C_unc × C_unc`. -/
def Emat : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K :=
  Matrix.of fun i j => match i, j with
    | Sum.inl (Sum.inl a), Sum.inl b => if a = b then 1 else 0
    | _, _ => 0

/-- `A₀ = E + ΛN`. -/
def A0m (N : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K) :
    Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K :=
  Matrix.of fun i j => if isCuB i then Emat i j else N i j

/-- `A₁ = (1 − Λ) N`. -/
def A1m (N : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K) :
    Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K :=
  Matrix.of fun i j => if isCuB i then N i j else 0

/-- `Q_Q`, `Q_u`, `Q_c`, `Q_c,₂₁` and `B̂'` as blocks of `N`. -/
def QQm (N : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K) :
    Matrix (Cu ⊕ (C1 ⊕ C2)) (J1 ⊕ J2) K := N.submatrix Sum.inl Sum.inr
def Qum (N : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K) : Matrix Cu (J1 ⊕ J2) K :=
  N.submatrix (fun a => Sum.inl (Sum.inl a)) Sum.inr
def Qcm (N : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K) : Matrix (C1 ⊕ C2) (J1 ⊕ J2) K :=
  N.submatrix (fun c => Sum.inl (Sum.inr c)) Sum.inr
def Qc21m (N : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K) : Matrix C2 J1 K :=
  N.submatrix (fun c => Sum.inl (Sum.inr (Sum.inr c))) (fun j => Sum.inr (Sum.inl j))
def Bhm (N : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K) : Matrix (C2 ⊕ Rc) (Cu ⊕ J1) K :=
  N.submatrix (Sum.elim (fun c => Sum.inl (Sum.inr (Sum.inr c))) Sum.inr)
    (Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j)))

/-- `z ↦ (0, z)`. -/
def embJ : (J1 ⊕ J2 → K) →ₗ[K] (Cu ⊕ (J1 ⊕ J2) → K) where
  toFun z := Sum.elim 0 z
  map_add' z z' := by ext i; cases i <;> simp
  map_smul' c z := by ext i; cases i <;> simp

omit [Fintype Cu] [Fintype J1] [Fintype J2] [DecidableEq Cu] in
lemma embJ_injective : Function.Injective (embJ (K := K) (Cu := Cu) (J1 := J1) (J2 := J2)) := by
  intro z z' h
  funext j
  have := congrFun h (Sum.inr j)
  simpa [embJ] using this

omit [Fintype C1] [Fintype C2] [Fintype Rc] in
lemma Emat_mulVec_cu (v : Cu ⊕ (J1 ⊕ J2) → K) (a : Cu) :
    (Emat (K := K) (C1 := C1) (C2 := C2) (Rc := Rc) *ᵥ v) (Sum.inl (Sum.inl a)) = v (Sum.inl a) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Emat]

omit [Fintype C1] [Fintype C2] [Fintype Rc] in
lemma A0m_mulVec (N : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K) (v : Cu ⊕ (J1 ⊕ J2) → K)
    (i : (Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) :
    (A0m N *ᵥ v) i = if isCuB i then (Emat *ᵥ v) i else (N *ᵥ v) i := by
  by_cases h : isCuB i <;> simp [A0m, Matrix.mulVec, dotProduct, h]

omit [Fintype C1] [Fintype C2] [Fintype Rc] [DecidableEq Cu] in
lemma A1m_mulVec (N : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K) (v : Cu ⊕ (J1 ⊕ J2) → K)
    (i : (Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) :
    (A1m N *ᵥ v) i = if isCuB i then (N *ᵥ v) i else 0 := by
  by_cases h : isCuB i <;> simp [A1m, Matrix.mulVec, dotProduct, h]

omit [Fintype C1] [Fintype C2] [Fintype Rc] [DecidableEq Cu] in
lemma N_mulVec_embJ (N : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K) (z : J1 ⊕ J2 → K)
    (i : (Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) :
    (N *ᵥ embJ z) i = ∑ j, N i (Sum.inr j) * z j := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, embJ]

omit [Fintype C1] [Fintype C2] [Fintype Rc] in
/-- `ker A₀ ⊆ (0, ker Q_c)`, hence `rank A₀ ≥ |C_unc| + rank Q_c`. -/
theorem rank_A0_ge (N : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K) :
    Fintype.card Cu + (Qcm N).rank ≤ (A0m N).rank := by
  classical
  have hker : LinearMap.ker (A0m N).mulVecLin ≤ (LinearMap.ker (Qcm N).mulVecLin).map embJ := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hcu : ∀ a, v (Sum.inl a) = 0 := fun a => by
      have := congrFun hv (Sum.inl (Sum.inl a))
      simpa [A0m_mulVec, isCuB, Emat_mulVec_cu] using this
    have hv' : v = embJ (v ∘ Sum.inr) := by
      funext i; cases i with
      | inl a => simp [embJ, hcu a]
      | inr j => simp [embJ]
    refine ⟨v ∘ Sum.inr, ?_, hv'.symm⟩
    show v ∘ Sum.inr ∈ LinearMap.ker (Qcm N).mulVecLin
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext c
    have := congrFun hv (Sum.inl (Sum.inr c))
    have hnc : isCuB (Sum.inl (Sum.inr c) : (Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) = false := rfl
    rw [A0m_mulVec, hnc] at this
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    rw [hv', N_mulVec_embJ] at this
    simpa [Qcm, Matrix.mulVec, dotProduct] using this
  have h1 := Submodule.finrank_mono hker
  have h2 : finrank K ((LinearMap.ker (Qcm N).mulVecLin).map (embJ (K := K) (Cu := Cu))) =
      finrank K (LinearMap.ker (Qcm N).mulVecLin) :=
    (Submodule.equivMapOfInjective _ (embJ_injective (K := K) (Cu := Cu)) _).finrank_eq.symm
  have h3 := LinearMap.finrank_range_add_finrank_ker (A0m N).mulVecLin
  have h4 := LinearMap.finrank_range_add_finrank_ker (Qcm N).mulVecLin
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h3 h4
  unfold Matrix.rank
  omega

/-- `z₁ ↦ (0, z₁)` into `C_unc ⊕ J₁'`. -/
def embJ1 : (J1 → K) →ₗ[K] (Cu ⊕ J1 → K) where
  toFun z := Sum.elim 0 z
  map_add' z z' := by ext i; cases i <;> simp
  map_smul' c z := by ext i; cases i <;> simp

omit [Fintype Cu] [Fintype J1] [Fintype J2] [DecidableEq Cu] in
lemma embJ1_injective : Function.Injective (embJ1 (K := K) (Cu := Cu) (J1 := J1)) := by
  intro z z' h
  funext j
  have := congrFun h (Sum.inr j)
  simpa [embJ1] using this

/-- `w ↦ (w, 0)` from `C_unc` into `C_unc ⊕ C_cov`. -/
def embCu : (Cu → K) →ₗ[K] (Cu ⊕ (C1 ⊕ C2) → K) where
  toFun w := Sum.elim w 0
  map_add' w w' := by ext i; cases i <;> simp
  map_smul' c w := by ext i; cases i <;> simp

omit [Fintype Rc] in
/-- **The rank-nullity count of Proposition 2.2(2)** at one member. -/
theorem bhat_core (N : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K)
    (hRJ : ∀ r j, N (Sum.inr r) (Sum.inr j) = 0)
    (hCJ : ∀ c j, N (Sum.inl (Sum.inr (Sum.inr c))) (Sum.inr (Sum.inr j)) = 0) :
    (Bhm N).rank + (QQm N).rank ≤
      Fintype.card Cu + (Qcm N).rank + indRank (A0m N) (A1m N) + (Qc21m N).rank := by
  classical
  set K0 := LinearMap.ker (Qcm N).mulVecLin with hK0
  have hA0emb : ∀ z ∈ K0, embJ (Cu := Cu) z ∈ LinearMap.ker (A0m N).mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    rw [A0m_mulVec]
    rcases i with (a | c) | r
    · simp [isCuB, Emat_mulVec_cu, embJ]
    · simp only [isCuB, Bool.false_eq_true, ↓reduceIte, N_mulVec_embJ]
      have := congrFun (LinearMap.mem_ker.mp hz) c
      simpa [Qcm, Matrix.mulVec, dotProduct] using this
    · simp [isCuB, N_mulVec_embJ, hRJ]
  let ψ : K0 →ₗ[K] LinearMap.ker (A0m N).mulVecLin :=
    (embJ.comp K0.subtype).codRestrict _ (fun z => hA0emb z z.2)
  let φ := indMap (A0m N) (A1m N) ∘ₗ ψ
  have hφ : finrank K (LinearMap.range φ) ≤ indRank (A0m N) (A1m N) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  -- (a)
  have ha : (QQm N).rank ≤ finrank K (K0.map (Qum N).mulVecLin) + (Qcm N).rank := by
    have h1 := finrank_range_le_map_add (QQm N).mulVecLin K0
    have h2 := LinearMap.finrank_range_add_finrank_ker (Qcm N).mulVecLin
    have hle : K0.map (QQm N).mulVecLin ≤ (K0.map (Qum N).mulVecLin).map embCu := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨(Qum N).mulVecLin z, ⟨z, hz, rfl⟩, ?_⟩
      funext i
      rcases i with a | c
      · simp [embCu, QQm, Qum, Matrix.mulVec, dotProduct]
      · have := congrFun (LinearMap.mem_ker.mp hz) c
        simp only [Matrix.mulVecLin_apply] at this
        simp [embCu, QQm, Matrix.mulVec, dotProduct]
        simpa [Qcm, Matrix.mulVec, dotProduct] using this.symm
    have h3 := Submodule.finrank_mono hle
    have h4 := Submodule.finrank_map_le (embCu (K := K) (C1 := C1) (C2 := C2)) (K0.map (Qum N).mulVecLin)
    rw [← hK0] at h2
    simp only [Module.finrank_fintype_fun_eq_card] at h1 h2
    unfold Matrix.rank
    omega
  -- (b)
  set f := (Qum N).mulVecLin ∘ₗ K0.subtype with hf
  have hb : finrank K (K0.map (Qum N).mulVecLin) ≤
      finrank K ((LinearMap.ker φ).map f) + finrank K (LinearMap.range φ) := by
    have h1 := finrank_range_le_map_add f (LinearMap.ker φ)
    have h2 := LinearMap.finrank_range_add_finrank_ker φ
    have h3 : LinearMap.range f = K0.map (Qum N).mulVecLin := by
      rw [hf, LinearMap.range_comp, Submodule.range_subtype]
    rw [h3] at h1
    omega
  -- (c)
  set π1 : (Cu ⊕ J1 → K) →ₗ[K] (Cu → K) := LinearMap.funLeft K K Sum.inl with hπ1
  have hc : (LinearMap.ker φ).map f ≤ (LinearMap.ker (Bhm N).mulVecLin).map π1 := by
    rintro _ ⟨z, hz, rfl⟩
    have hz2 : φ z = 0 := hz
    have hz' : A1m N *ᵥ embJ (z : J1 ⊕ J2 → K) ∈ LinearMap.range (A0m N).mulVecLin :=
      (Submodule.Quotient.mk_eq_zero _).mp hz2
    obtain ⟨v', hv'⟩ := hz'
    rw [Matrix.mulVecLin_apply] at hv'
    have hcu : ∀ a, v' (Sum.inl a) = (Qum N *ᵥ (z : J1 ⊕ J2 → K)) a := fun a => by
      have := congrFun hv' (Sum.inl (Sum.inl a))
      rw [A0m_mulVec, A1m_mulVec] at this
      simp only [isCuB, ↓reduceIte] at this
      rw [Emat_mulVec_cu, N_mulVec_embJ] at this
      rw [this]
      simp [Qum, Matrix.mulVec, dotProduct]
    have hcc : ∀ c, (N *ᵥ v') (Sum.inl (Sum.inr c)) = 0 := fun c => by
      have := congrFun hv' (Sum.inl (Sum.inr c))
      rw [A0m_mulVec, A1m_mulVec] at this
      simpa [isCuB] using this
    have hrc : ∀ r, (N *ᵥ v') (Sum.inr r) = 0 := fun r => by
      have := congrFun hv' (Sum.inr r)
      rw [A0m_mulVec, A1m_mulVec] at this
      simpa [isCuB] using this
    refine ⟨Sum.elim (fun a => v' (Sum.inl a)) (fun j => v' (Sum.inr (Sum.inl j))), ?_, ?_⟩
    · show _ ∈ LinearMap.ker (Bhm N).mulVecLin
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext i
      rcases i with c | r
      · have h := hcc (Sum.inr c)
        rw [mulVec_sum_apply] at h
        simp only [Fintype.sum_sum_type, hCJ, zero_mul, Finset.sum_const_zero, add_zero] at h
        rw [mulVec_sum_apply]
        simpa [Bhm] using h
      · have h := hrc r
        rw [mulVec_sum_apply] at h
        simp only [hRJ, zero_mul, Finset.sum_const_zero, add_zero] at h
        rw [mulVec_sum_apply]
        simpa [Bhm, hRJ] using h
    · funext a
      simp [hπ1, LinearMap.funLeft_apply, hf, hcu]
  -- (d)
  set W := LinearMap.ker (Bhm N).mulVecLin with hW
  set Z := (LinearMap.ker (Qc21m N).mulVecLin).map (embJ1 (Cu := Cu)) with hZ
  have hZW : Z ≤ W := by
    rintro _ ⟨z1, hz1, rfl⟩
    rw [hW, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    rcases i with c | r
    · have hz1' : Qc21m N *ᵥ z1 = 0 := hz1
      have := congrFun hz1' c
      simpa [Bhm, Qc21m, embJ1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using this
    · simp [Bhm, embJ1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hRJ]
  have hZπ : ∀ x ∈ Z, π1 x = 0 := by
    rintro _ ⟨z1, -, rfl⟩
    funext a
    simp [hπ1, LinearMap.funLeft_apply, embJ1]
  have hd : finrank K (W.map π1) + finrank K (LinearMap.ker (Qc21m N).mulVecLin) ≤ finrank K W := by
    set g := π1 ∘ₗ W.subtype with hg
    set S := Z.comap W.subtype with hS
    have h1 := finrank_range_le_map_add g S
    have h2 : LinearMap.range g = W.map π1 := by
      rw [hg, LinearMap.range_comp, Submodule.range_subtype]
    have h3 : S.map g = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      rw [Submodule.mem_bot, hg, LinearMap.comp_apply]
      exact hZπ _ hx
    have h4 : finrank K S = finrank K Z := (Submodule.comapSubtypeEquivOfLe hZW).finrank_eq
    have h5 : finrank K Z = finrank K (LinearMap.ker (Qc21m N).mulVecLin) :=
      (Submodule.equivMapOfInjective _ (embJ1_injective (K := K) (Cu := Cu)) _).finrank_eq.symm
    have h6 := Submodule.finrank_le S
    rw [h2, h3, finrank_bot] at h1
    omega
  -- (e) rank-nullity
  have e1 := LinearMap.finrank_range_add_finrank_ker (Bhm N).mulVecLin
  have e2 := LinearMap.finrank_range_add_finrank_ker (Qc21m N).mulVecLin
  have hcm := Submodule.finrank_mono hc
  rw [← hW] at e1
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at e1 e2
  unfold Matrix.rank at ha ⊢
  omega

end Pt

end PaperVII
