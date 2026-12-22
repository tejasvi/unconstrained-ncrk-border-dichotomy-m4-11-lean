module

public import PaperIII.LinSpace
public import PaperIII.Lemma41Two

/-!
# Blocks of a matrix space in normal form

For `L ∋ diag(I_r, 0)` with `crk L = r` over an infinite field, so that `S ≡ 0` (Lemma 3.1 (1)):
* `ncrk_le_add_ncrk_blkQ`, `ncrk_le_add_ncrk_blkR` — `ncrk L ≤ r + ncrk Q(L)` and `ncrk L ≤ r + ncrk R(L)`
  (the `ncrk` half of Lemma 3.1 (2));
* `finrank_lcol_le` — if every `R(B)` maps into a subspace `Y`, then the images of all `B ∈ L` span at most
  `r + dim Y` dimensions.

Also: the linear maps `Qlin`, `Rlin` (`B ↦ Q(B)`, `B ↦ R(B)` as linear maps), the extensions by zero
`inlExt`, `inrExt`, and dimension counts for preimages under restriction maps.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

section Ext

variable (K : Type*) [Field K] (r : ℕ) (m : Type)

/-- `v ↦ (v, 0)`. -/
def inlExt : (Fin r → K) →ₗ[K] (Fin r ⊕ m → K) where
  toFun v := Sum.elim v 0
  map_add' v w := by ext (i | i) <;> simp
  map_smul' c v := by ext (i | i) <;> simp

/-- `v ↦ (0, v)`. -/
def inrExt : (m → K) →ₗ[K] (Fin r ⊕ m → K) where
  toFun v := Sum.elim 0 v
  map_add' v w := by ext (i | i) <;> simp
  map_smul' c v := by ext (i | i) <;> simp

variable {K r m}

theorem inlExt_injective : Function.Injective (inlExt K r m) := fun v w h => by
  funext i
  have := congrFun h (Sum.inl i)
  simpa [inlExt] using this

theorem inrExt_injective : Function.Injective (inrExt K r m) := fun v w h => by
  funext i
  have := congrFun h (Sum.inr i)
  simpa [inrExt] using this

end Ext

section Dim

variable {K : Type*} [Field K]

theorem finrank_map_of_injective {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) (U : Submodule K V) :
    finrank K (U.map f) = finrank K U :=
  (Submodule.equivMapOfInjective f hf U).finrank_eq.symm

theorem finrank_comap_of_surjective {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (hf : Function.Surjective f) (Y : Submodule K W) :
    finrank K (Y.comap f) = finrank K Y + finrank K (LinearMap.ker f) := by
  have h := finrank_map_add_of_ker_le f (Y.comap f) (LinearMap.ker_le_comap f)
  rw [Submodule.map_comap_eq_of_surjective hf] at h
  omega

variable {r : ℕ} {m : Type} [Fintype m]

theorem finrank_comap_inr (Y : Submodule K (m → K)) :
    finrank K (Y.comap (LinearMap.funLeft K K (Sum.inr : m → Fin r ⊕ m))) = finrank K Y + r := by
  have hs := LinearMap.funLeft_surjective_of_injective K K (Sum.inr : m → Fin r ⊕ m) Sum.inr_injective
  rw [finrank_comap_of_surjective _ hs]
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft K K (Sum.inr : m → Fin r ⊕ m))
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h
  omega

theorem finrank_comap_inl (U : Submodule K (Fin r → K)) :
    finrank K (U.comap (LinearMap.funLeft K K (Sum.inl : Fin r → Fin r ⊕ m))) =
      finrank K U + Fintype.card m := by
  have hs := LinearMap.funLeft_surjective_of_injective K K (Sum.inl : Fin r → Fin r ⊕ m) Sum.inl_injective
  rw [finrank_comap_of_surjective _ hs]
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft K K (Sum.inl : Fin r → Fin r ⊕ m))
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h
  omega

end Dim

section Blocks

variable {K : Type*} [Field K] {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- `B ↦ Q(B)` as a linear map `(n → K) → (Fin r → K)`. -/
noncomputable def Qlin : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] ((n → K) →ₗ[K] (Fin r → K)) :=
  (Matrix.toLin' : Matrix (Fin r) n K ≃ₗ[K] _).toLinearMap ∘ₗ blkQ

/-- `B ↦ R(B)` as a linear map `(Fin r → K) → (m → K)`. -/
noncomputable def Rlin : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] ((Fin r → K) →ₗ[K] (m → K)) :=
  (Matrix.toLin' : Matrix m (Fin r) K ≃ₗ[K] _).toLinearMap ∘ₗ blkR

omit [Fintype m] [DecidableEq m] in
@[simp] theorem Qlin_apply (B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) (v : n → K) :
    Qlin B v = B.toBlocks₁₂ *ᵥ v := by
  simp [Qlin, blkQ, Matrix.toLin'_apply]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
@[simp] theorem Rlin_apply (B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) (v : Fin r → K) :
    Rlin B v = B.toBlocks₂₁ *ᵥ v := by
  simp [Rlin, blkR, Matrix.toLin'_apply]

omit [Fintype m] [DecidableEq m] in
theorem toLinSp_map_blkQ (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) :
    toLinSp (L.map blkQ) = L.map Qlin := by
  unfold toLinSp Qlin; rw [Submodule.map_comp]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem toLinSp_map_blkR (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) :
    toLinSp (L.map blkR) = L.map Rlin := by
  unfold toLinSp Rlin; rw [Submodule.map_comp]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- `B *ᵥ x` in blocks, when `S(B) = 0`. -/
theorem mulVec_blocks (B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) (hS : B.toBlocks₂₂ = 0)
    (x : Fin r ⊕ n → K) :
    B *ᵥ x = Sum.elim (B.toBlocks₁₁ *ᵥ (x ∘ Sum.inl) + B.toBlocks₁₂ *ᵥ (x ∘ Sum.inr))
      (B.toBlocks₂₁ *ᵥ (x ∘ Sum.inl)) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
  rw [Matrix.fromBlocks_mulVec, hS, Matrix.zero_mulVec, add_zero]

variable [Infinite K]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- **`ncrk L ≤ r + ncrk Q(L)`** (the `ncrk` half of Lemma 3.1 (2), first block). -/
theorem ncrk_le_add_ncrk_blkQ (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) :
    ncrk L ≤ r + ncrk (L.map blkQ) := by
  obtain ⟨U, Y, hc, hsize⟩ := Nat.sInf_mem (s := {k | ∃ U Y, IsCompression (L.map blkQ) U Y ∧
      finrank K Y + (Fintype.card n - finrank K U) = k}) ⟨_, ⊤, ⊤, fun _ _ _ _ => trivial, rfl⟩
  have hcomp : IsCompression L (U.map (inrExt K r n)) (Y.map (inlExt K r m)) := by
    rintro B hB _ ⟨u, hu, rfl⟩
    have hS := (higher_id L hA hcrk hB).1
    refine ⟨B.toBlocks₁₂ *ᵥ u, hc _ (Submodule.mem_map_of_mem hB) u hu, ?_⟩
    rw [mulVec_blocks B hS]
    ext (i | i) <;> simp [inlExt, inrExt]
  have key : ncrk L ≤ finrank K (Y.map (inlExt K r m)) +
      (Fintype.card (Fin r ⊕ n) - finrank K (U.map (inrExt K r n))) := Nat.sInf_le ⟨_, _, hcomp, rfl⟩
  rw [finrank_map_of_injective _ inlExt_injective, finrank_map_of_injective _ inrExt_injective,
    Fintype.card_sum, Fintype.card_fin] at key
  have hU : finrank K U ≤ Fintype.card n := by
    have := Submodule.finrank_le U; simpa using this
  have hn : ncrk (L.map blkQ) = finrank K Y + (Fintype.card n - finrank K U) := hsize.symm
  omega

omit [DecidableEq m] [DecidableEq n] in
/-- **`ncrk L ≤ r + ncrk R(L)`** (the `ncrk` half of Lemma 3.1 (2), second block). -/
theorem ncrk_le_add_ncrk_blkR (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) :
    ncrk L ≤ r + ncrk (L.map blkR) := by
  obtain ⟨U, Y, hc, hsize⟩ := Nat.sInf_mem (s := {k | ∃ U Y, IsCompression (L.map blkR) U Y ∧
      finrank K Y + (Fintype.card (Fin r) - finrank K U) = k}) ⟨_, ⊤, ⊤, fun _ _ _ _ => trivial, rfl⟩
  have hcomp : IsCompression L (U.comap (LinearMap.funLeft K K (Sum.inl : Fin r → Fin r ⊕ n)))
      (Y.comap (LinearMap.funLeft K K (Sum.inr : m → Fin r ⊕ m))) := by
    intro B hB x hx
    have hS := (higher_id L hA hcrk hB).1
    rw [Submodule.mem_comap] at hx ⊢
    have h := hc _ (Submodule.mem_map_of_mem hB) _ hx
    have e : LinearMap.funLeft K K (Sum.inr : m → Fin r ⊕ m) (B *ᵥ x) =
        B.toBlocks₂₁ *ᵥ (x ∘ Sum.inl) := by
      rw [mulVec_blocks B hS]; ext i; simp
    rw [e]; exact h
  have key : ncrk L ≤ finrank K (Y.comap (LinearMap.funLeft K K (Sum.inr : m → Fin r ⊕ m))) +
      (Fintype.card (Fin r ⊕ n) - finrank K (U.comap (LinearMap.funLeft K K (Sum.inl : Fin r → Fin r ⊕ n)))) :=
    Nat.sInf_le ⟨_, _, hcomp, rfl⟩
  rw [finrank_comap_inr, finrank_comap_inl, Fintype.card_sum, Fintype.card_fin] at key
  have hU : finrank K U ≤ r := by
    have := Submodule.finrank_le U; simpa using this
  have hn : ncrk (L.map blkR) = finrank K Y + (Fintype.card (Fin r) - finrank K U) := hsize.symm
  rw [Fintype.card_fin] at hn
  omega

omit [DecidableEq m] in
/-- If every `R(B)`, `B ∈ L`, maps into `Y`, the images of the members of `L` span at most `r + dim Y`
dimensions. -/
theorem finrank_lcol_le (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (Y : Submodule K (m → K))
    (hY : ∀ B ∈ L, ∀ v, B.toBlocks₂₁ *ᵥ v ∈ Y) :
    finrank K (lcol (toLinSp L)) ≤ r + finrank K Y := by
  have hle : lcol (toLinSp L) ≤ Y.comap (LinearMap.funLeft K K (Sum.inr : m → Fin r ⊕ m)) := by
    refine iSup₂_le fun f hf => ?_
    obtain ⟨B, hB, rfl⟩ := hf
    rintro _ ⟨x, rfl⟩
    have hS := (higher_id L hA hcrk hB).1
    rw [Submodule.mem_comap]
    have e : LinearMap.funLeft K K (Sum.inr : m → Fin r ⊕ m)
        ((Matrix.toLin' : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K ≃ₗ[K] _).toLinearMap B x) =
        B.toBlocks₂₁ *ᵥ (x ∘ Sum.inl) := by
      simp only [LinearEquiv.coe_coe, Matrix.toLin'_apply]
      rw [mulVec_blocks B hS]; ext i; simp
    rw [e]; exact hY B hB _
  have := Submodule.finrank_mono hle
  rw [finrank_comap_inr] at this
  omega

end Blocks

end PaperIII

end
