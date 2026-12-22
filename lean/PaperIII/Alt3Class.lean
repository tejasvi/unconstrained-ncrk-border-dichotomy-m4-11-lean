module

public import PaperIII.MFour

/-!
# The classification of matrix spaces of commutative rank 2 and non-commutative rank 3

Over every infinite field `K`: a matrix space `X` with `crk X = 2` and `ncrk X = 3` is, after changes of basis,
the full space `Alt₃` in a `3 × 3` block (`alt3Classification : Alt3Classification K`). This is the input that
Paper III takes from the classification of matrix spaces of rank at most 2; the proof follows the
self-contained proof of that classification in the earlier paper, with the compression arguments of this
development in place of its coordinate case analysis.

* `Alt3Type.of_map`, `exists_normal_form_mat` — `Alt3Type` is invariant under changes of basis; a normal form
  `diag(I_r, 0) ∈ Φ(X)` with explicit changes of basis.
* `koszul2` — if `f₀ g₀ + f₁ g₁ ≡ 0` with `g₀, g₁` independent, then `(f₀, f₁) = c (g₁, −g₀)`.
* `ncrk_le_two_of_kill_line`, `ncrk_le_two_of_Q_line` — in a normal form with `crk = 2` and `crk Q = crk R = 1`,
  if every `R(B)` kills a fixed line, or every `Q(B)` maps into a fixed line, then `ncrk ≤ 2`.
* `alt3_normal_core` — the remaining case: `Q(B)` vanishes on a fixed hyperplane and `R(B)` maps into a fixed
  line, so the space lives in a `3 × 3` block, and an explicit change of basis gives `Alt₃`.
* `alt3_normal`, `alt3Classification`.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

variable {K : Type*} [Field K]

section Transport

/-- `Alt3Type` transported along `A = E_W Φ(A) E_V`, with `E_W` injective and `E_V` surjective. -/
theorem Alt3Type.of_map {p q p' q' : Type} [Fintype p] [Fintype q] [Fintype p'] [Fintype q']
    (X : Submodule K (Matrix p q K)) (Φ : Matrix p q K →ₗ[K] Matrix p' q' K)
    (EW : Matrix p p' K) (EV : Matrix q' q K) (hEW : Function.Injective EW.mulVecLin)
    (hEV : Function.Surjective EV.mulVecLin) (hΦ : ∀ A ∈ X, A = EW * Φ A * EV)
    (h : Alt3Type (X.map Φ)) : Alt3Type X := by
  obtain ⟨ι, π, u, s, t, hι, hπ, hind, hf⟩ := Alt3Type.pull X Φ h
  refine ⟨EW * ι, π * EV, u, s, t, ?_, ?_, hind, fun A hA => ?_⟩
  · have h : (EW * ι).rank = ι.rank := by
      unfold Matrix.rank
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
      exact finrank_map_of_injective _ hEW _
    exact h.trans hι
  · have h : (π * EV).rank = π.rank := by
      unfold Matrix.rank
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_eq_top.mpr hEV, Submodule.map_top]
    exact h.trans hπ
  · calc A = EW * Φ A * EV := hΦ A hA
      _ = EW * ι * alt3 (u A) (s A) (t A) * (π * EV) := by
        rw [hf A hA]; simp only [Matrix.mul_assoc]

/-- **Normal form with explicit changes of basis:** `A = E_W Φ(A) E_V` for all `A`, with `E_W` injective,
`E_V` surjective, `diag(I_r, 0) ∈ Φ(X)`, and `Φ(X)` with the same `crk` and `ncrk` as `X`. -/
theorem exists_normal_form_mat {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) :
    ∃ (a b : ℕ) (Φ : Matrix p q K →ₗ[K] Matrix (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a) K)
      (EW : Matrix p (Fin (crk X) ⊕ Fin b) K) (EV : Matrix (Fin (crk X) ⊕ Fin a) q K),
      Function.Injective EW.mulVecLin ∧ Function.Surjective EV.mulVecLin ∧ (∀ A, A = EW * Φ A * EV) ∧
      Matrix.fromBlocks 1 0 0 0 ∈ X.map Φ ∧ crk (X.map Φ) = crk X ∧ ncrk (X.map Φ) = ncrk X := by
  obtain ⟨a, b, eV, eW, hmem⟩ := exists_normal_form_lin (toLinSp X) (crk X) (crk_eq_lcrk X).symm
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix p q K →ₗ[K] Matrix (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a) K,
      Φ = (Matrix.toLin' : Matrix (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a) K ≃ₗ[K] _).symm.toLinearMap ∘ₗ
        (conj eV.symm eW).toLinearMap ∘ₗ (Matrix.toLin' : Matrix p q K ≃ₗ[K] _).toLinearMap := ⟨_, rfl⟩
  have hmap : X.map Φ = ((toLinSp X).map (conj eV.symm eW).toLinearMap).map
      (Matrix.toLin' : Matrix (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a) K ≃ₗ[K] _).symm.toLinearMap := by
    rw [hΦ, Submodule.map_comp, Submodule.map_comp]
  refine ⟨a, b, Φ, LinearMap.toMatrix' (eW.symm : (Fin (crk X) ⊕ Fin b → K) →ₗ[K] (p → K)),
    LinearMap.toMatrix' (eV.symm : (q → K) →ₗ[K] (Fin (crk X) ⊕ Fin a → K)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']; exact eW.symm.injective
  · rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']; exact eV.symm.surjective
  · intro A
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    refine LinearMap.ext fun x => ?_
    simp [hΦ]
  · rw [hmap]; exact ⟨_, hmem, by simp⟩
  · rw [hmap, crk_eq_lcrk, toLinSp_map_toLin'_symm, lcrk_map_arrowCongr, ← crk_eq_lcrk]
  · rw [hmap, ncrk_eq_lncrk, toLinSp_map_toLin'_symm, lncrk_map_arrowCongr, ← ncrk_eq_lncrk]

end Transport

section Koszul

/-- **A two-term syzygy:** if `f₀ g₀ + f₁ g₁ = 0` on `L` and `g = (g₀, g₁)` takes the values `(1, 0)` and `(0, 1)`
on `L`, then `(f₀, f₁) = c (g₁, −g₀)` on `L`. -/
theorem koszul2 {E : Type*} [AddCommGroup E] [Module K E] (L : Submodule K E) (g₀ g₁ f₀ f₁ : E →ₗ[K] K)
    (B₁ B₂ : E) (hB₁ : B₁ ∈ L) (hB₂ : B₂ ∈ L) (h10 : g₀ B₁ = 1) (h11 : g₁ B₁ = 0) (h20 : g₀ B₂ = 0)
    (h21 : g₁ B₂ = 1) (h : ∀ B ∈ L, f₀ B * g₀ B + f₁ B * g₁ B = 0) :
    ∃ c : K, ∀ B ∈ L, f₀ B = c * g₁ B ∧ f₁ B = -(c * g₀ B) := by
  have hker : ∀ C ∈ L, g₀ C = 0 → g₁ C = 0 → f₀ C = 0 ∧ f₁ C = 0 := by
    intro C hC h0 h1
    have k : ∀ D ∈ L, f₀ C * g₀ D + f₁ C * g₁ D = 0 := fun D hD => by
      have e1 := h (D + C) (L.add_mem hD hC)
      have e2 := h D hD
      simp only [map_add, h0, h1, add_zero] at e1
      linear_combination e1 - e2
    have k1 := k B₁ hB₁
    have k2 := k B₂ hB₂
    rw [h10, h11] at k1
    rw [h20, h21] at k2
    exact ⟨by linear_combination k1, by linear_combination k2⟩
  have e1 := h B₁ hB₁
  have e2 := h B₂ hB₂
  have e3 := h (B₁ + B₂) (L.add_mem hB₁ hB₂)
  rw [h10, h11] at e1
  rw [h20, h21] at e2
  simp only [map_add, h10, h11, h20, h21] at e3
  refine ⟨f₀ B₂, fun B hB => ?_⟩
  have hCL : B - g₀ B • B₁ - g₁ B • B₂ ∈ L := L.sub_mem (L.sub_mem hB (L.smul_mem _ hB₁)) (L.smul_mem _ hB₂)
  obtain ⟨c0, c1⟩ := hker _ hCL (by simp [h10, h20]) (by simp [h11, h21])
  simp only [map_sub, map_smul, smul_eq_mul] at c0 c1
  constructor
  · linear_combination c0 + g₀ B * e1
  · linear_combination c1 + g₀ B * (e3 - e1 - e2) + g₁ B * e2

end Koszul

section Lines

variable [Infinite K] {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
/-- **`R` killing a line:** in a normal form with `crk L = 2` and `crk Q = crk R = 1`, if every `R(B)` kills a
fixed line `ℓ`, then `Q(L)` maps into `ℓ`, `P(B) ℓ ⊆ ℓ`, and `L` has a compression of size `2`. -/
theorem ncrk_le_two_of_kill_line (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hr : r = 2)
    (hQ1 : crk (L.map blkQ) = 1) (hR1 : crk (L.map blkR) = 1) (ℓ : Submodule K (Fin r → K))
    (hℓ : finrank K ℓ = 1) (hkill : ∀ B ∈ L, ∀ v ∈ ℓ, B.toBlocks₂₁ *ᵥ v = 0) : ncrk L ≤ 2 := by
  classical
  have hRQ : ∀ B ∈ L, ∀ x, Rlin B (Qlin B x) = 0 := fun B hB x => by
    have h := (higher_id L hA hcrk hB).2 0
    rw [pow_zero, Matrix.mul_one] at h
    rw [Rlin_apply, Qlin_apply, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have hRPQ : ∀ B ∈ L, ∀ x, Rlin B (Plin B (Qlin B x)) = 0 := fun B hB x => by
    have h := (higher_id L hA hcrk hB).2 1
    rw [pow_one] at h
    rw [Rlin_apply, Plin_apply, Qlin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h,
      Matrix.zero_mulVec]
  obtain ⟨C, hℓC⟩ := Submodule.exists_isCompl ℓ
  have hdimC : finrank K ℓ + finrank K C = r := by
    have := Submodule.finrank_add_eq_of_isCompl hℓC
    rwa [Module.finrank_fin_fun] at this
  obtain ⟨projC, hprojC⟩ : ∃ f : (Fin r → K) →ₗ[K] C, f = Submodule.projectionOnto C ℓ hℓC.symm :=
    ⟨_, rfl⟩
  obtain ⟨πℓ, hπℓ⟩ : ∃ f : (Fin r → K) →ₗ[K] ℓ, f = Submodule.projectionOnto ℓ C hℓC := ⟨_, rfl⟩
  have hdec : ∀ v, ((πℓ v : ℓ) : Fin r → K) + ((projC v : C) : Fin r → K) = v := fun v => by
    have := Submodule.projection_add_projection_eq_self hℓC v
    rwa [Submodule.projection_apply, Submodule.projection_apply, ← hprojC, ← hπℓ] at this
  have hkerC : ∀ v, projC v = 0 ↔ v ∈ ℓ := fun v => by
    rw [← LinearMap.mem_ker, hprojC, Submodule.ker_projectionOnto]
  -- `R̄ : C → K^m`, with `R(B) = R̄(B) ∘ projC`
  obtain ⟨Rbar, hRbar⟩ : ∃ φ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] (C →ₗ[K] (m → K)),
      ∀ B c, φ B c = Rlin B c := ⟨sandw LinearMap.id C.subtype Rlin, fun B c => rfl⟩
  have hRbarC : ∀ B ∈ L, ∀ v, Rbar B (projC v) = Rlin B v := fun B hB v => by
    rw [hRbar]
    conv_rhs => rw [← hdec v, map_add]
    rw [Rlin_apply B (πℓ v : Fin r → K), hkill B hB _ (πℓ v).2, zero_add]
  have hRbar1 : lcrk (L.map Rbar) = 1 := by
    have h : lcrk (L.map Rbar) = lcrk (L.map Rlin) := lcrk_map_eq_of_range L Rbar Rlin fun B hB => by
      ext y
      constructor
      · rintro ⟨c, rfl⟩; exact ⟨c, (hRbar B c).symm⟩
      · rintro ⟨v, rfl⟩; exact ⟨projC v, hRbarC B hB v⟩
    rw [h, show lcrk (L.map Rlin) = crk (L.map blkR) by rw [crk_eq_lcrk, toLinSp_map_blkR], hR1]
  have hC1 : finrank K C = 1 := by omega
  -- `Q(L)` maps into `ℓ`
  obtain ⟨Qbar, hQbar⟩ : ∃ φ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] ((n → K) →ₗ[K] C),
      ∀ B x, φ B x = projC (Qlin B x) := ⟨sandw projC LinearMap.id Qlin, fun B x => rfl⟩
  have hRQbar : ∀ B ∈ L, ∀ x, Rbar B (Qbar B x) = 0 := fun B hB x => by
    rw [hQbar, hRbarC B hB, hRQ B hB]
  have hQbar0 : lcrk (L.map Qbar) = 0 := by
    obtain ⟨B, hB, e1, e2⟩ := exists_generic_lin2 L Qbar Rbar
    have := rank_add_rank_le_of_comp_eq_zero (Qbar B) (Rbar B) (hRQbar B hB)
    omega
  have hQℓ : ∀ B ∈ L, ∀ x, Qlin B x ∈ ℓ := fun B hB x => by
    have := eq_zero_of_lcrk_eq_zero hQbar0 (Submodule.mem_map_of_mem (f := Qbar) hB)
    have hx : projC (Qlin B x) = 0 := by rw [← hQbar, this, LinearMap.zero_apply]
    exact (hkerC _).mp hx
  -- `P(B) ℓ ⊆ ℓ`
  obtain ⟨Pbar, hPbar⟩ : ∃ φ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] (ℓ →ₗ[K] C),
      ∀ B u, φ B u = projC (Plin B u) := ⟨sandw projC ℓ.subtype Plin, fun B u => rfl⟩
  have hPbar0 : lcrk (L.map Pbar) = 0 := by
    obtain ⟨B, hB, e1, e2, e3⟩ := exists_generic_lin3 L Qlin Rbar Pbar
    rw [lcrk_Qlin, hQ1] at e1
    have hinj : ∀ c, Rbar B c = 0 → c = 0 := fun c hc => by
      have h := LinearMap.finrank_range_add_finrank_ker (Rbar B)
      have hk : LinearMap.ker (Rbar B) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have : c ∈ LinearMap.ker (Rbar B) := hc
      rwa [hk, Submodule.mem_bot] at this
    have hrange : LinearMap.range (Qlin B) = ℓ := by
      have hle : LinearMap.range (Qlin B) ≤ ℓ := by rintro _ ⟨x, rfl⟩; exact hQℓ B hB x
      exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hP0 : Pbar B = 0 := by
      refine LinearMap.ext fun u => ?_
      obtain ⟨x, hx⟩ : (u : Fin r → K) ∈ LinearMap.range (Qlin B) := by rw [hrange]; exact u.2
      rw [hPbar, LinearMap.zero_apply]
      apply hinj
      rw [hRbarC B hB, ← hx, hRPQ B hB]
    rw [hP0, LinearMap.range_zero, finrank_bot] at e3
    omega
  have hPℓ : ∀ B ∈ L, ∀ u ∈ ℓ, Plin B u ∈ ℓ := fun B hB u hu => by
    have := eq_zero_of_lcrk_eq_zero hPbar0 (Submodule.mem_map_of_mem (f := Pbar) hB)
    have hx : projC (Plin B u) = 0 := by
      rw [← hPbar B ⟨u, hu⟩, this, LinearMap.zero_apply]
    exact (hkerC _).mp hx
  -- the compression `(ℓ ⊕ K^n, ℓ ⊕ 0)` of `L`, of size `2`
  have hcomp : IsCompression L (ℓ.comap (LinearMap.funLeft K K (Sum.inl : Fin r → Fin r ⊕ n)))
      (ℓ.map (inlExt K r m)) := by
    intro B hB v hv
    have hS := (higher_id L hA hcrk hB).1
    have hv' : v ∘ Sum.inl ∈ ℓ := hv
    rw [mulVec_blocks B hS v]
    refine ⟨B.toBlocks₁₁ *ᵥ (v ∘ Sum.inl) + B.toBlocks₁₂ *ᵥ (v ∘ Sum.inr), ℓ.add_mem ?_ ?_, ?_⟩
    · have := hPℓ B hB _ hv'; rwa [Plin_apply] at this
    · have := hQℓ B hB (v ∘ Sum.inr); rwa [Qlin_apply] at this
    · have h0 : B.toBlocks₂₁ *ᵥ (v ∘ Sum.inl) = 0 := hkill B hB _ hv'
      funext i
      rcases i with i | i
      · rfl
      · simp [inlExt, h0]
  have key : ncrk L ≤ finrank K (ℓ.map (inlExt K r m)) + (Fintype.card (Fin r ⊕ n) -
      finrank K (ℓ.comap (LinearMap.funLeft K K (Sum.inl : Fin r → Fin r ⊕ n)))) :=
    Nat.sInf_le ⟨_, _, hcomp, rfl⟩
  rw [finrank_map_of_injective _ inlExt_injective, finrank_comap_inl] at key
  simp only [Fintype.card_sum, Fintype.card_fin] at key
  omega

omit [DecidableEq m] in
/-- **`Q` mapping into a line:** in a normal form with `crk L = 2` and `crk Q = crk R = 1`, if every `Q(B)` maps
into a fixed line, then `ncrk L ≤ 2` (by transposition from `ncrk_le_two_of_kill_line`). -/
theorem ncrk_le_two_of_Q_line (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hr : r = 2)
    (hQ1 : crk (L.map blkQ) = 1) (hR1 : crk (L.map blkR) = 1) (ℓ : Submodule K (Fin r → K))
    (hℓ : finrank K ℓ = 1) (hmap : ∀ B ∈ L, ∀ x, B.toBlocks₁₂ *ᵥ x ∈ ℓ) : ncrk L ≤ 2 := by
  classical
  have hAt : Matrix.fromBlocks 1 0 0 0 ∈ L.map (tr (Fin r ⊕ m) (Fin r ⊕ n)) :=
    ⟨_, hA, fromBlocks_one_tr⟩
  have hcrkt : crk (L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))) = r := by rw [crk_map_tr, hcrk]
  have hperp : finrank K (perp ℓ) = 1 := by
    have := finrank_perp ℓ
    rw [Fintype.card_fin] at this
    omega
  have h := ncrk_le_two_of_kill_line (L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))) hAt hcrkt hr
    (by rw [map_blkQ_transpose, crk_map_tr, hR1]) (by rw [map_blkR_transpose, crk_map_tr, hQ1])
    (perp ℓ) hperp (by
      rintro _ ⟨B, hB, rfl⟩ v hv
      show (Bᵀ).toBlocks₂₁ *ᵥ v = 0
      rw [show (Bᵀ).toBlocks₂₁ = (B.toBlocks₁₂)ᵀ from Matrix.ext fun _ _ => rfl,
        Matrix.mulVec_transpose]
      funext x
      have := (mem_perp.mp hv) _ (hmap B hB (Pi.single x 1))
      rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
      exact this)
  rwa [ncrk_map_tr] at h

end Lines

section Core

variable [Infinite K] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
/-- **The remaining case:** in a normal form with `crk L = 2` and `crk R = 1`, suppose that every `Q(B)`
vanishes on `ker φ` (with `φ w = 1`), every `R(B)` maps into `K v₀` (with `ψ v₀ = 1`), and `B ↦ Q(B) w`
is onto `K²` on `L`. Then `L` is of type `Alt₃`. -/
theorem alt3_normal_core (L : Submodule K (Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = 2) (hR1 : crk (L.map blkR) = 1)
    (φ : (n → K) →ₗ[K] K) (w : n → K) (hφw : φ w = 1)
    (hQφ : ∀ B ∈ L, ∀ x, φ x = 0 → B.toBlocks₁₂ *ᵥ x = 0)
    (v₀ : m → K) (ψ : (m → K) →ₗ[K] K) (hψ : ψ v₀ = 1)
    (hRv : ∀ B ∈ L, ∀ v, ∃ c : K, B.toBlocks₂₁ *ᵥ v = c • v₀)
    (hsurj : ∀ a : Fin 2 → K, ∃ B ∈ L, B.toBlocks₁₂ *ᵥ w = a) : Alt3Type L := by
  classical
  -- the linear forms `q_i(B) = (Q(B) w)_i`, `ρ_j(B) = ψ(R(B) e_j)`, `p_{ij}(B) = P(B)_{ij}`
  obtain ⟨q, hq⟩ : ∃ q : Fin 2 → (Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ n) K →ₗ[K] K),
      ∀ i B, q i B = (B.toBlocks₁₂ *ᵥ w) i :=
    ⟨fun i => LinearMap.proj i ∘ₗ evalAt Qlin w, fun i B => by
      show (Qlin B w) i = _
      rw [Qlin_apply]⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin 2 → (Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ n) K →ₗ[K] K),
      ∀ j B, ρ j B = ψ (B.toBlocks₂₁ *ᵥ Pi.single j 1) :=
    ⟨fun j => ψ ∘ₗ evalAt Rlin (Pi.single j 1), fun j B => by
      show ψ (Rlin B (Pi.single j 1)) = _
      rw [Rlin_apply]⟩
  obtain ⟨pe, hpe⟩ : ∃ pe : Fin 2 → Fin 2 → (Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ n) K →ₗ[K] K),
      ∀ i j B, pe i j B = B (Sum.inl i) (Sum.inl j) :=
    ⟨fun i j => ⟨⟨fun B => B (Sum.inl i) (Sum.inl j), fun _ _ => rfl⟩, fun _ _ => rfl⟩,
      fun _ _ _ => rfl⟩
  -- the shapes of `Q(B)` and `R(B)`
  have hQform : ∀ B ∈ L, ∀ x, B.toBlocks₁₂ *ᵥ x = φ x • (B.toBlocks₁₂ *ᵥ w) := fun B hB x => by
    have h0 := hQφ B hB (x - φ x • w) (by rw [map_sub, map_smul, hφw, smul_eq_mul, mul_one, sub_self])
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at h0
    exact h0
  have hRform : ∀ B ∈ L, ∀ v, B.toBlocks₂₁ *ᵥ v = ψ (B.toBlocks₂₁ *ᵥ v) • v₀ := fun B hB v => by
    obtain ⟨c, hc⟩ := hRv B hB v
    rw [hc, map_smul, hψ, smul_eq_mul, mul_one]
  have hψR : ∀ B (z : Fin 2 → K), ψ (B.toBlocks₂₁ *ᵥ z) = ρ 0 B * z 0 + ρ 1 B * z 1 := fun B z => by
    have hz : z = z 0 • Pi.single 0 1 + z 1 • Pi.single 1 1 := by
      funext i; fin_cases i <;> simp
    conv_lhs => rw [hz]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, map_add, map_smul, map_smul,
      hρ 0 B, hρ 1 B, smul_eq_mul, smul_eq_mul]
    ring
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    have := (higher_id L hA hcrk hB).2 0
    simpa using this
  have hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    have := (higher_id L hA hcrk hB).2 1
    simpa using this
  -- `ρ(B) · q(B) = 0`
  have hρq : ∀ B ∈ L, ρ 0 B * q 0 B + ρ 1 B * q 1 B = 0 := fun B hB => by
    have h := congrArg (fun M => ψ (M *ᵥ w)) (hRQ B hB)
    simp only [Matrix.zero_mulVec, map_zero] at h
    rw [← Matrix.mulVec_mulVec, hψR, ← hq 0 B, ← hq 1 B] at h
    exact h
  -- `B₁`, `B₂` with `q(B₁) = e₀`, `q(B₂) = e₁`
  obtain ⟨B₁, hB₁, e₁⟩ := hsurj (Pi.single 0 1)
  obtain ⟨B₂, hB₂, e₂⟩ := hsurj (Pi.single 1 1)
  have hq10 : q 0 B₁ = 1 := by rw [hq, e₁]; simp
  have hq11 : q 1 B₁ = 0 := by rw [hq, e₁]; simp
  have hq20 : q 0 B₂ = 0 := by rw [hq, e₂]; simp
  have hq21 : q 1 B₂ = 1 := by rw [hq, e₂]; simp
  -- `ρ = c (q₁, −q₀)`, with `c ≠ 0`
  obtain ⟨c, hc⟩ := koszul2 L (q 0) (q 1) (ρ 0) (ρ 1) B₁ B₂ hB₁ hB₂ hq10 hq11 hq20 hq21 hρq
  have hc0 : c ≠ 0 := by
    intro hc0
    obtain ⟨B, hB, hrk⟩ := exists_rank_eq_crk_map L blkR
    rw [hR1] at hrk
    have h0 : blkR B = 0 := by
      ext y j
      have h1 := hRform B hB (Pi.single j 1)
      have h2 : ψ (B.toBlocks₂₁ *ᵥ Pi.single j 1) = 0 := by
        rw [← hρ]
        fin_cases j <;> simp [(hc B hB).1, (hc B hB).2, hc0]
      rw [h2, zero_smul] at h1
      have := congrFun h1 y
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, blkR] using this
    rw [h0, Matrix.rank_zero] at hrk
    exact absurd hrk (by norm_num)
  -- the cubic identity `p₀₁ q₁² + (p₀₀ − p₁₁) q₀ q₁ − p₁₀ q₀² = 0`
  have hF : ∀ B ∈ L, pe 0 1 B * q 1 B ^ 2 + (pe 0 0 B - pe 1 1 B) * q 0 B * q 1 B -
      pe 1 0 B * q 0 B ^ 2 = 0 := by
    intro B hB
    have h := congrArg (fun M => ψ (M *ᵥ w)) (hRPQ B hB)
    simp only [Matrix.zero_mulVec, map_zero] at h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hψR] at h
    have hPq : ∀ i, (B.toBlocks₁₁ *ᵥ (B.toBlocks₁₂ *ᵥ w)) i = pe i 0 B * q 0 B + pe i 1 B * q 1 B :=
      fun i => by
        rw [hpe, hpe, hq, hq]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.toBlocks₁₁]
    rw [hPq 0, hPq 1, (hc B hB).1, (hc B hB).2] at h
    have h' : c * (pe 0 1 B * q 1 B ^ 2 + (pe 0 0 B - pe 1 1 B) * q 0 B * q 1 B -
        pe 1 0 B * q 0 B ^ 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' hc0
    · exact h''
  -- members with `q = 0` have `p₀₁ = p₁₀ = 0` and `p₀₀ = p₁₁`
  have hL0 : ∀ C ∈ L, q 0 C = 0 → q 1 C = 0 →
      pe 0 1 C = 0 ∧ pe 1 0 C = 0 ∧ pe 0 0 C - pe 1 1 C = 0 := by
    intro C hC h0 h1
    have key : ∀ D ∈ L, pe 0 1 C * q 1 D ^ 2 + (pe 0 0 C - pe 1 1 C) * q 0 D * q 1 D -
        pe 1 0 C * q 0 D ^ 2 = 0 := by
      intro D hD
      have e1 := hF (D + C) (L.add_mem hD hC)
      have e2 := hF D hD
      simp only [map_add, h0, h1, add_zero] at e1
      linear_combination e1 - e2
    have k1 := key B₂ hB₂
    have k2 := key B₁ hB₁
    have k3 := key (B₁ + B₂) (L.add_mem hB₁ hB₂)
    rw [hq20, hq21] at k1
    rw [hq10, hq11] at k2
    simp only [map_add, hq10, hq11, hq20, hq21] at k3
    exact ⟨by linear_combination k1, by linear_combination -k2, by linear_combination k3 - k1 - k2⟩
  -- relations at `B₁`, `B₂`
  have r1 : pe 1 0 B₁ = 0 := by
    have := hF B₁ hB₁
    rw [hq10, hq11] at this
    linear_combination -this
  have r2 : pe 0 1 B₂ = 0 := by
    have := hF B₂ hB₂
    rw [hq20, hq21] at this
    linear_combination this
  obtain ⟨τ, hτ0, hτ1⟩ : ∃ τ : K, τ ≠ 0 ∧ τ ≠ 1 := by
    obtain ⟨τ, hτ⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    exact ⟨τ, fun h => hτ (by simp [h]), fun h => hτ (by simp [h])⟩
  have hFt : ∀ t : K, t ^ 2 * (pe 0 1 B₁ + (pe 0 0 B₂ - pe 1 1 B₂)) +
      t * ((pe 0 0 B₁ - pe 1 1 B₁) - pe 1 0 B₂) = 0 := by
    intro t
    have := hF (B₁ + t • B₂) (L.add_mem hB₁ (L.smul_mem t hB₂))
    simp only [map_add, map_smul, smul_eq_mul, hq10, hq11, hq20, hq21] at this
    linear_combination this - t ^ 3 * r2 + r1
  have hX : pe 0 1 B₁ + (pe 0 0 B₂ - pe 1 1 B₂) = 0 := by
    have h1 := hFt 1
    have h2 := hFt τ
    have h3 : τ * (τ - 1) * (pe 0 1 B₁ + (pe 0 0 B₂ - pe 1 1 B₂)) = 0 := by
      linear_combination h2 - τ * h1
    rcases mul_eq_zero.mp h3 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hτ0
      · exact absurd (sub_eq_zero.mp h) hτ1
    · exact h
  have hY : (pe 0 0 B₁ - pe 1 1 B₁) - pe 1 0 B₂ = 0 := by
    have := hFt 1
    linear_combination this - hX
  -- the entries of every member
  obtain ⟨α, hα⟩ : ∃ α : K, α = pe 0 0 B₁ - pe 1 1 B₁ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : K, β = pe 1 1 B₂ - pe 0 0 B₂ := ⟨_, rfl⟩
  have hent : ∀ B ∈ L, pe 0 1 B = β * q 0 B ∧ pe 1 0 B = α * q 1 B ∧
      pe 0 0 B - pe 1 1 B = α * q 0 B - β * q 1 B := by
    intro B hB
    have hCL : B - q 0 B • B₁ - q 1 B • B₂ ∈ L :=
      L.sub_mem (L.sub_mem hB (L.smul_mem _ hB₁)) (L.smul_mem _ hB₂)
    obtain ⟨k1, k2, k3⟩ := hL0 _ hCL (by simp [hq10, hq20]) (by simp [hq11, hq21])
    simp only [map_sub, map_smul, smul_eq_mul] at k1 k2 k3
    refine ⟨?_, ?_, ?_⟩
    · rw [hβ]; linear_combination k1 + q 0 B * hX + q 1 B * r2
    · rw [hα]; linear_combination k2 + q 0 B * r1 - q 1 B * hY
    · rw [hα, hβ]; linear_combination k3
  -- the linear form `u = p₀₀ − α q₀`
  obtain ⟨u, hu⟩ : ∃ u : Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ n) K →ₗ[K] K, ∀ B, u B = pe 0 0 B - α * q 0 B :=
    ⟨pe 0 0 - α • q 0, fun B => by simp⟩
  -- the witnesses
  obtain ⟨y₀, hy₀⟩ : ∃ y, v₀ y ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have : v₀ = 0 := funext h
    rw [this, map_zero] at hψ
    exact zero_ne_one hψ
  obtain ⟨φ', hφ'⟩ : ∃ φ' : n → K, ∀ x, φ' x = φ (fun j => if x = j then 1 else 0) := ⟨_, fun _ => rfl⟩
  have hφsum : ∀ v : n → K, ∑ x, φ' x * v x = φ v := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ φ v]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hφ', smul_eq_mul, mul_comm]
  let ι : Matrix (Fin 2 ⊕ m) (Fin 3) K := Matrix.of fun i k =>
    Sum.elim (fun i' : Fin 2 => (![![0, -1, 0], ![1, 0, 0]] : Fin 2 → Fin 3 → K) i' k)
      (fun y => (![0, 0, -(c * v₀ y)] : Fin 3 → K) k) i
  let π : Matrix (Fin 3) (Fin 2 ⊕ n) K := Matrix.of fun k j =>
    Sum.elim (fun j' : Fin 2 => (![![1, 0], ![0, 1], ![α, β]] : Fin 3 → Fin 2 → K) k j')
      (fun x => (![0, 0, φ' x] : Fin 3 → K) k) j
  have hιr : ι.rank = 3 := by
    have hinj : Function.Injective ι.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      have h0 := congrFun hz (Sum.inl 0)
      have h1 := congrFun hz (Sum.inl 1)
      have h2 := congrFun hz (Sum.inr y₀)
      simp [ι, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc0, hy₀] at h0 h1 h2
      funext k
      fin_cases k <;> simp [h0, h1, h2]
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj hinj]
    simp
  have hπr : π.rank = 3 := by
    have hπv : ∀ (v : Fin 2 ⊕ n → K) (k : Fin 3), (π *ᵥ v) k = (![v (Sum.inl 0), v (Sum.inl 1),
        α * v (Sum.inl 0) + β * v (Sum.inl 1) + φ (fun x => v (Sum.inr x))] : Fin 3 → K) k := by
      intro v k
      rw [← hφsum]
      fin_cases k <;> simp [π, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    have hsurjπ : Function.Surjective π.mulVecLin := by
      intro z
      refine ⟨Sum.elim ![z 0, z 1] ((z 2 - α * z 0 - β * z 1) • w), ?_⟩
      funext k
      rw [Matrix.mulVecLin_apply, hπv]
      have hw : φ (fun x => (Sum.elim ![z 0, z 1] ((z 2 - α * z 0 - β * z 1) • w) : Fin 2 ⊕ n → K)
          (Sum.inr x)) = z 2 - α * z 0 - β * z 1 := by
        show φ ((z 2 - α * z 0 - β * z 1) • w) = _
        rw [map_smul, hφw, smul_eq_mul, mul_one]
      fin_cases k
      · simp
      · simp
      · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one] at hw ⊢
        rw [hw]; ring
    unfold Matrix.rank
    rw [LinearMap.range_eq_top.mpr hsurjπ, finrank_top]
    simp
  have hind : LinearIndependent K ![u.domRestrict L, (q 0).domRestrict L, (q 1).domRestrict L] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have key : ∀ B ∈ L, g 0 * u B + g 1 * q 0 B + g 2 * q 1 B = 0 := fun B hB => by
      have := LinearMap.congr_fun hg ⟨B, hB⟩
      simpa [Fin.sum_univ_three] using this
    have hqA : ∀ i, q i (Matrix.fromBlocks 1 0 0 0) = 0 := fun i => by
      rw [hq]; simp
    have huA : u (Matrix.fromBlocks 1 0 0 0) = 1 := by
      rw [hu, hpe, hqA]; simp
    have k0 := key _ hA
    have k1 := key B₁ hB₁
    have k2 := key B₂ hB₂
    rw [huA, hqA, hqA] at k0
    rw [hq10, hq11] at k1
    rw [hq20, hq21] at k2
    have g0 : g 0 = 0 := by linear_combination k0
    have g2 : g 2 = 0 := by rw [g0] at k2; linear_combination k2
    have g1 : g 1 = 0 := by rw [g0] at k1; linear_combination k1
    intro i
    fin_cases i
    · exact g0
    · exact g1
    · exact g2
  refine ⟨ι, π, u, q 0, q 1, hιr, hπr, hind, fun B hB => ?_⟩
  -- every member is `ι Alt₃(u, q₀, q₁) π`
  obtain ⟨e01, e10, e00⟩ := hent B hB
  have hS := (higher_id L hA hcrk hB).1
  have eQ : ∀ i x, B (Sum.inl i) (Sum.inr x) = q i B * φ' x := fun i x => by
    have h := congrFun (hQform B hB (fun j => if x = j then 1 else 0)) i
    have e : (B.toBlocks₁₂ *ᵥ fun j => if x = j then (1 : K) else 0) i = B (Sum.inl i) (Sum.inr x) := by
      simp [Matrix.mulVec, dotProduct, Matrix.toBlocks₁₂]
    rw [hq, hφ', mul_comm, ← e, h, Pi.smul_apply, smul_eq_mul]
  have eR : ∀ y j, B (Sum.inr y) (Sum.inl j) = ρ j B * v₀ y := fun y j => by
    have h := congrFun (hRform B hB (Pi.single j 1)) y
    rw [hρ]
    simpa [Matrix.mulVec_single_one, Matrix.toBlocks₂₁] using h
  have eS : ∀ y x, B (Sum.inr y) (Sum.inr x) = 0 := fun y x => by
    have := congrFun (congrFun hS y) x
    simpa [Matrix.toBlocks₂₂] using this
  have p00 : B (Sum.inl 0) (Sum.inl 0) = u B + α * q 0 B := by rw [hu, hpe]; ring
  have p01 : B (Sum.inl 0) (Sum.inl 1) = β * q 0 B := by rw [← hpe 0 1 B]; exact e01
  have p10 : B (Sum.inl 1) (Sum.inl 0) = α * q 1 B := by rw [← hpe 1 0 B]; exact e10
  have p11 : B (Sum.inl 1) (Sum.inl 1) = u B + β * q 1 B := by
    rw [← hpe 1 1 B, hu]; linear_combination -e00
  have hP : ∀ i j, B (Sum.inl i) (Sum.inl j) = (![![u B + α * q 0 B, β * q 0 B],
      ![α * q 1 B, u B + β * q 1 B]] : Fin 2 → Fin 2 → K) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p00, p01, p10, p11]
  have r0 : ρ 0 B = c * q 1 B := (hc B hB).1
  have r1' : ρ 1 B = -(c * q 0 B) := (hc B hB).2
  ext (i | y) (j | x)
  · rw [hP]
    fin_cases i <;> fin_cases j <;> simp [ι, π, Matrix.mul_apply, Fin.sum_univ_three, alt3] <;> ring
  · rw [eQ]
    fin_cases i <;> simp [ι, π, Matrix.mul_apply, Fin.sum_univ_three, alt3]
  · rw [eR]
    fin_cases j <;> simp [ι, π, Matrix.mul_apply, Fin.sum_univ_three, alt3, r0, r1'] <;> ring
  · rw [eS]; simp [ι, π, Matrix.mul_apply, Fin.sum_univ_three, alt3]

end Core

section Main

variable [Infinite K] {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
/-- **The classification in normal form:** `L ∋ diag(I₂, 0)` with `crk L = 2` and `ncrk L = 3` is of type
`Alt₃`. -/
theorem alt3_normal (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hr : r = 2) (hn : ncrk L = 3) :
    Alt3Type L := by
  classical
  -- `crk Q = crk R = 1`, `ncrk Q = ncrk R = 1`
  have hsum := crk_blkQ_add_crk_blkR_le L hA hcrk
  have hnQ := ncrk_le_add_ncrk_blkQ L hA hcrk
  have hnR := ncrk_le_add_ncrk_blkR L hA hcrk
  have hoQ := spaceBound_one (K := K) _ _ (L.map blkQ)
  have hoR := spaceBound_one (K := K) _ _ (L.map blkR)
  have hzQ := ncrk_eq_zero_of_crk_eq_zero (L.map blkQ)
  have hzR := ncrk_eq_zero_of_crk_eq_zero (L.map blkR)
  have h1Q : 1 ≤ crk (L.map blkQ) := by
    by_contra h
    have := hzQ (by omega)
    omega
  have h1R : 1 ≤ crk (L.map blkR) := by
    by_contra h
    have := hzR (by omega)
    omega
  have hoQ' := hoQ h1Q
  have hoR' := hoR h1R
  have hQ1 : crk (L.map blkQ) = 1 := by omega
  have hR1 : crk (L.map blkR) = 1 := by omega
  -- the minimal compressions of `Q(L)` and `R(L)` have size `1`
  obtain ⟨UQ, YQ, hcQ, hsQ⟩ := exists_min_comp (L.map Qlin)
  rw [lncrk_Qlin] at hsQ
  obtain ⟨UR, YR, hcR, hsR⟩ := exists_min_comp (L.map Rlin)
  rw [lncrk_Rlin, Module.finrank_fin_fun] at hsR
  have hUQ : finrank K UQ ≤ finrank K (n → K) := Submodule.finrank_le UQ
  have hUR : finrank K UR ≤ r := by
    have := Submodule.finrank_le UR; rwa [Module.finrank_fin_fun] at this
  -- `R` cannot kill a line
  rcases Nat.eq_zero_or_pos (finrank K YR) with hYR0 | hYR
  · exfalso
    have hY0 : YR = ⊥ := Submodule.finrank_eq_zero.mp hYR0
    have := ncrk_le_two_of_kill_line L hA hcrk hr hQ1 hR1 UR (by omega) fun B hB v hv => by
      have h := hcR _ (Submodule.mem_map_of_mem hB) v hv
      rwa [hY0, Submodule.mem_bot, Rlin_apply] at h
    omega
  -- so `R` maps into the line `YR`
  have hURtop : UR = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
  have hYR1 : finrank K YR = 1 := by omega
  -- `Q` cannot map into a line
  have hnoline : ∀ ℓ : Submodule K (Fin r → K), finrank K ℓ = 1 →
      ¬ ∀ B ∈ L, ∀ x, B.toBlocks₁₂ *ᵥ x ∈ ℓ := fun ℓ hℓ h => by
    have := ncrk_le_two_of_Q_line L hA hcrk hr hQ1 hR1 ℓ hℓ h
    omega
  rcases Nat.eq_zero_or_pos (finrank K YQ) with hYQ0 | hYQ
  swap
  · exfalso
    have hUQtop : UQ = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    exact hnoline YQ (by omega) fun B hB x => by
      have h := hcQ _ (Submodule.mem_map_of_mem hB) x (by rw [hUQtop]; trivial)
      rwa [Qlin_apply] at h
  -- so `Q` vanishes on the hyperplane `UQ`: a linear form `φ` with `ker φ = UQ`, and `φ w = 1`
  have hUQne : UQ ≠ ⊤ := fun h => by
    rw [h, finrank_top] at hsQ; omega
  obtain ⟨φ, hφ0, hφU⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hUQne) inferInstance
  have hUQker : UQ ≤ LinearMap.ker φ := fun x hx => by
    have : φ x ∈ UQ.map φ := Submodule.mem_map_of_mem hx
    rwa [hφU, Submodule.mem_bot] at this
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, φ w₀ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hφ0 (LinearMap.ext h)
  obtain ⟨w, hφw⟩ : ∃ w, φ w = 1 := ⟨(φ w₀)⁻¹ • w₀, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀]⟩
  have hkerUQ : LinearMap.ker φ ≤ UQ := by
    have hrange : LinearMap.range φ = ⊤ :=
      LinearMap.range_eq_top.mpr fun c => ⟨c • w, by rw [map_smul, hφw, smul_eq_mul, mul_one]⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self] at h1
    exact le_of_eq (Submodule.eq_of_le_of_finrank_le hUQker (by omega)).symm
  have hQφ : ∀ B ∈ L, ∀ x, φ x = 0 → B.toBlocks₁₂ *ᵥ x = 0 := fun B hB x hx => by
    have h := hcQ _ (Submodule.mem_map_of_mem hB) x (hkerUQ hx)
    rwa [Submodule.finrank_eq_zero.mp hYQ0, Submodule.mem_bot, Qlin_apply] at h
  -- `v₀` spanning `YR`, and `ψ v₀ = 1`
  obtain ⟨v₀, hv₀Y, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => by rw [h, finrank_bot] at hYR1; omega : YR ≠ ⊥)
  have hYspan : YR = K ∙ v₀ := by
    refine (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₀Y) ?_).symm
    rw [finrank_span_singleton hv₀, hYR1]
  obtain ⟨ψ₀, hψ₀⟩ : ∃ f : Module.Dual K (m → K), f v₀ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hv₀ ((Module.forall_dual_apply_eq_zero_iff K v₀).mp h)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (m → K) →ₗ[K] K, ψ v₀ = 1 :=
    ⟨(ψ₀ v₀)⁻¹ • ψ₀, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hψ₀]⟩
  have hRv : ∀ B ∈ L, ∀ v, ∃ c : K, B.toBlocks₂₁ *ᵥ v = c • v₀ := fun B hB v => by
    have h := hcR _ (Submodule.mem_map_of_mem hB) v (by rw [hURtop]; trivial)
    rw [hYspan, Rlin_apply, Submodule.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, hc.symm⟩
  -- `B ↦ Q(B) w` is onto `K²`
  have hQform : ∀ B ∈ L, ∀ x, B.toBlocks₁₂ *ᵥ x = φ x • (B.toBlocks₁₂ *ᵥ w) := fun B hB x => by
    have h0 := hQφ B hB (x - φ x • w) (by rw [map_sub, map_smul, hφw, smul_eq_mul, mul_one, sub_self])
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at h0
    exact h0
  have hsurj : ∀ a : Fin r → K, ∃ B ∈ L, B.toBlocks₁₂ *ᵥ w = a := by
    by_contra hcon
    simp only [not_forall, not_exists, not_and] at hcon
    obtain ⟨a, ha⟩ := hcon
    set S : Submodule K (Fin r → K) := L.map (evalAt Qlin w) with hS
    have hSne : S ≠ ⊤ := fun h => by
      have : a ∈ S := by rw [h]; trivial
      obtain ⟨B, hB, hBa⟩ := this
      exact ha B hB (by rw [← hBa]; show _ = Qlin B w; rw [Qlin_apply])
    obtain ⟨f, hf0, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hSne)
      inferInstance
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, f a₀ ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hf0 (LinearMap.ext h)
    have hfr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr fun c =>
      ⟨(c / f a₀) • a₀, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c ha₀]⟩
    have hk := LinearMap.finrank_range_add_finrank_ker f
    rw [hfr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hk
    refine hnoline (LinearMap.ker f) (by omega) fun B hB x => ?_
    rw [hQform B hB x]
    refine Submodule.smul_mem _ _ ?_
    have : B.toBlocks₁₂ *ᵥ w ∈ S := ⟨B, hB, by show Qlin B w = _; rw [Qlin_apply]⟩
    have h2 : f (B.toBlocks₁₂ *ᵥ w) ∈ S.map f := Submodule.mem_map_of_mem this
    rwa [hfS, Submodule.mem_bot] at h2
  subst hr
  exact alt3_normal_core L hA hcrk hR1 φ w hφw hQφ v₀ ψ hψ hRv hsurj

end Main

/-- **The classification of matrix spaces of commutative rank 2 and non-commutative rank 3** over every
infinite field: such a space is, after changes of basis, the full space `Alt₃` in a `3 × 3` block. -/
theorem alt3Classification [Infinite K] : Alt3Classification K := by
  intro p q _ _ _ _ X hc hn
  obtain ⟨a, b, Φ, EW, EV, hEW, hEV, hΦ, hA, hcrk, hncrk⟩ := exists_normal_form_mat X
  refine Alt3Type.of_map X Φ EW EV hEW hEV (fun A _ => hΦ A) ?_
  exact alt3_normal (X.map Φ) hA hcrk hc (by rw [hncrk, hn])

end PaperIII

end
