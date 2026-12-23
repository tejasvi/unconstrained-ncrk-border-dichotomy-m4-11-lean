/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.AnyFieldSR
import PaperVI.Lower
import PaperVI.H17

/-!
# The exact values of Theorem 1.2(1) over every field (`main.tex` lines 64, 69, 71–75, 103–112)

The paper works over an arbitrary field `F` with algebraic closure `F̄` (line 64): for `L ⊆ Mat_{c×b}(F)`, `crk(L)` is the
maximal rank over `L_{F̄}` and `ncrk(L) = ncrk_F(L)`; "every value and bound for `M(r)` … holds over every such `F`"
(line 69); and (lines 71–75) `M(r)` is the largest `ncrk(L)` over such `L` with `crk(L) = r`. Theorem 1.2(1)
(lines 110–112) states that over every field `F` the exact values of `M(0), …, M(13)` are
`0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16, 17, 20, 21`. In Lean, `ncrk L` is the minimal compression size over `F`
(`TensorRanksII.ncrk`); by Paper III, Lemma 2.1 (`PaperIII.ncrk_bc_eq`) it equals the minimal compression size over `F̄`.

* `MF F r`: this `M(r)` over the field `F`, for index types in `Type`: the supremum of `ncrk L` over
  `L ⊆ Mat_{m×n}(F)` with `crk (L_{F̄}) = r` (`PaperIII.bc (AlgebraicClosure F) L`).
* `bc_span`, `bc_dsum`: base change of a span, and of a direct sum in independent variables.
* `crk_bc_spanM`: for an `ℳ₁`-matrix `M` over `F`, the base change to `F̄` of the span of its coefficient matrices
  has `crk = CR(M)` (`MLNCBridge.crk_span_eq`).
* `wit_dim3`, `crk_bc_Xsp`: the three-generator spaces `L_r` (`crk = r`, `ncrk = ⌊3r/2⌋`) and `X(2, 5)`
  (`crk = 6`) over every field `F`, defined over `F` itself.
* `MF_values` (**Theorem 1.2(1), the list over every field**): `MF F r` for `r = 0, …, 13`, for every field
  `F : Type`, finite or infinite. The upper bounds are `ncrk_le_H17s_anyField`; the lower bounds are the spaces
  `L_r` (`r ≤ 5`), `X(2, 5) ⊕ L_{r−6}` (`6 ≤ r ≤ 11`), `X(2, 5) ⊕ X(2, 5)` and `X(2, 5) ⊕ X(2, 5) ⊕ L₁`, all over `F`.
-/

open TensorRanksII

namespace PaperVI

/-! ### Base change of spans and direct sums -/

section BC

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- Base change of a span: `(span_F S)_K = span_K (S mapped into K)`. -/
theorem bc_span {m n : Type} (S : Set (Matrix m n F)) :
    PaperIII.bc K (Submodule.span F S) =
      Submodule.span K ((fun A : Matrix m n F => A.map (algebraMap F K)) '' S) := by
  apply le_antisymm
  · rw [PaperIII.bc, Submodule.span_le]
    rintro _ ⟨A, hA, rfl⟩
    show A.map (algebraMap F K) ∈ Submodule.span K ((fun A : Matrix m n F => A.map (algebraMap F K)) '' S)
    have hA' : A ∈ Submodule.span F S := hA
    clear hA
    induction hA' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero =>
      rw [Matrix.map_zero _ (map_zero _)]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [Matrix.map_add _ (map_add _)]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have h1 : (a • x).map (algebraMap F K) = algebraMap F K a • x.map (algebraMap F K) := by
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
      rw [h1]
      exact Submodule.smul_mem _ _ hx
  · rw [Submodule.span_le]
    rintro _ ⟨A, hA, rfl⟩
    exact PaperIII.map_mem_bc K (Submodule.subset_span hA)

/-- Base change of a direct sum: `(L₁ ⊕ L₂)_K = (L₁)_K ⊕ (L₂)_K`. -/
theorem bc_dsum {m₁ n₁ m₂ n₂ : Type} (L₁ : Submodule F (Matrix m₁ n₁ F)) (L₂ : Submodule F (Matrix m₂ n₂ F)) :
    PaperIII.bc K (dsum L₁ L₂) = dsum (PaperIII.bc K L₁) (PaperIII.bc K L₂) := by
  apply le_antisymm
  · rw [PaperIII.bc, Submodule.span_le]
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨⟨A₁, A₂⟩, hAA, rfl⟩ := Submodule.mem_map.mp hA
    rw [Submodule.mem_prod] at hAA
    refine Submodule.mem_map.mpr ⟨(A₁.map (algebraMap F K), A₂.map (algebraMap F K)),
      Submodule.mem_prod.mpr ⟨PaperIII.map_mem_bc K hAA.1, PaperIII.map_mem_bc K hAA.2⟩, ?_⟩
    ext (i | i) (j | j) <;> simp [blkDiagLin]
  · have h1 : (PaperIII.bc K L₁).map ((blkDiagLin (K := K)).comp (LinearMap.inl K _ (Matrix m₂ n₂ K))) ≤
        PaperIII.bc K (dsum L₁ L₂) := by
      rw [show PaperIII.bc K L₁ = Submodule.span K
          ((fun A : Matrix m₁ n₁ F => A.map (algebraMap F K)) '' (L₁ : Set (Matrix m₁ n₁ F))) from rfl,
        Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      have e : ((blkDiagLin (K := K)).comp (LinearMap.inl K _ (Matrix m₂ n₂ K))) (A.map (algebraMap F K)) =
          (blkDiagLin (K := F) (A, (0 : Matrix m₂ n₂ F))).map (algebraMap F K) := by
        ext (i | i) (j | j) <;> simp [blkDiagLin]
      rw [e]
      exact PaperIII.map_mem_bc K (Submodule.mem_map.mpr ⟨(A, 0),
        Submodule.mem_prod.mpr ⟨hA, Submodule.zero_mem _⟩, rfl⟩)
    have h2 : (PaperIII.bc K L₂).map ((blkDiagLin (K := K)).comp (LinearMap.inr K (Matrix m₁ n₁ K) _)) ≤
        PaperIII.bc K (dsum L₁ L₂) := by
      rw [show PaperIII.bc K L₂ = Submodule.span K
          ((fun A : Matrix m₂ n₂ F => A.map (algebraMap F K)) '' (L₂ : Set (Matrix m₂ n₂ F))) from rfl,
        Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      have e : ((blkDiagLin (K := K)).comp (LinearMap.inr K (Matrix m₁ n₁ K) _)) (A.map (algebraMap F K)) =
          (blkDiagLin (K := F) ((0 : Matrix m₁ n₁ F), A)).map (algebraMap F K) := by
        ext (i | i) (j | j) <;> simp [blkDiagLin]
      rw [e]
      exact PaperIII.map_mem_bc K (Submodule.mem_map.mpr ⟨(0, A),
        Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, hA⟩, rfl⟩)
    intro x hx
    obtain ⟨⟨B₁, B₂⟩, hB, rfl⟩ := Submodule.mem_map.mp hx
    rw [Submodule.mem_prod] at hB
    have e : blkDiagLin (K := K) (B₁, B₂) =
        ((blkDiagLin (K := K)).comp (LinearMap.inl K _ (Matrix m₂ n₂ K))) B₁ +
          ((blkDiagLin (K := K)).comp (LinearMap.inr K (Matrix m₁ n₁ K) _)) B₂ := by
      ext (i | i) (j | j) <;> simp [blkDiagLin]
    rw [e]
    exact Submodule.add_mem _ (h1 (Submodule.mem_map_of_mem hB.1)) (h2 (Submodule.mem_map_of_mem hB.2))

end BC

/-! ### The witness spaces over every field -/

section Witness

variable (F : Type) [Field F]

/-- For an `ℳ₁`-matrix `M` over `F`, the span of its coefficient matrices has `crk = CR(M)` over `F̄`. -/
theorem crk_bc_spanM {n : Fin 1 → ℕ} {c b : ℕ} (M : MLNC.MdMatrix F n (Fin c) (Fin b)) :
    crk (PaperIII.bc (AlgebraicClosure F) (spanM M)) = MLNC.commRank M := by
  rw [spanM, bc_span]
  have h : (fun A : Matrix (Fin c) (Fin b) F => A.map (algebraMap F (AlgebraicClosure F))) ''
      Set.range (fun k => (MLNC.coeffMats M k).map (algebraMap F F)) =
      Set.range (fun k => (MLNC.coeffMats M k).map (algebraMap F (AlgebraicClosure F))) := by
    rw [← Set.range_comp]
    congr 1
  rw [h]
  exact MLNCBridge.crk_span_eq M

/-- **The spaces `L_r` over every field**: a space over `F` with `crk = r` over `F̄` and `ncrk = ⌊3r/2⌋`. -/
theorem wit_dim3 (r : ℕ) :
    ∃ (c b : ℕ) (L : Submodule F (Matrix (Fin c) (Fin b) F)),
      crk (PaperIII.bc (AlgebraicClosure F) L) = r ∧ ncrk L = 3 * r / 2 := by
  obtain ⟨n, c, b, M, -, hc, hn⟩ := MLNC.thm_dim3_exact F r
  obtain ⟨h1, h2⟩ := MLNC.lem_field_invariance F n c b M
  refine ⟨c, b, spanM M, by rw [crk_bc_spanM, hc], ?_⟩
  rw [ncrk_spanM, h1, h2]
  exact hn

/-- **`X(2, 5)` over every field**: `crk = 6` over `F̄` (and `ncrk = 10`, `ncrk_Xsp`). -/
theorem crk_bc_Xsp : crk (PaperIII.bc (AlgebraicClosure F) (Xsp F)) = 6 := by
  rw [Xsp, crk_bc_spanM, commRank_reidxM, (MLNC.thm_tight_ranks F 2 1 (by norm_num) (by norm_num)).2.1]
  decide

end Witness

/-! ### `M(r)` over a field and Theorem 1.2(1) over every field -/

/-- The paper's `M(r)` over a field `F` (`main.tex` lines 64, 71–75): the largest `ncrk_F(L)` over matrix spaces
`L ⊆ Mat_{m×n}(F)` (index types in `Type`) whose commutative rank over `F̄` is `r`. -/
noncomputable def MF (F : Type) [Field F] (r : ℕ) : ℕ :=
  sSup {s | ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule F (Matrix m n F)),
    crk (PaperIII.bc (AlgebraicClosure F) L) = r ∧ ncrk L = s}

/-- `MF F r = s` from an upper bound for every space and a witness. -/
theorem MF_eq (F : Type) [Field F] (r s : ℕ)
    (hub : ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule F (Matrix m n F)),
      crk (PaperIII.bc (AlgebraicClosure F) L) = r → ncrk L ≤ s)
    (hw : ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule F (Matrix m n F)),
      crk (PaperIII.bc (AlgebraicClosure F) L) = r ∧ ncrk L = s) : MF F r = s := by
  apply le_antisymm
  · apply csSup_le
    · obtain ⟨m, n, hm, hn, L, hc, hs⟩ := hw
      exact ⟨s, m, n, hm, hn, L, hc, hs⟩
    · rintro _ ⟨m, n, hm, hn, L, hc, rfl⟩
      exact hub m n L hc
  · apply le_csSup
    · refine ⟨s, ?_⟩
      rintro _ ⟨m, n, hm, hn, L, hc, rfl⟩
      exact hub m n L hc
    · exact hw

/-- The upper bound `ncrk_F(L) ≤ H*_17(crk(L_{F̄}))` over every field. -/
theorem MF_ub (F : Type) [Field F] (r : ℕ) (m n : Type) [Fintype m] [Fintype n]
    (L : Submodule F (Matrix m n F)) (hc : crk (PaperIII.bc (AlgebraicClosure F) L) = r) : ncrk L ≤ H17s r := by
  classical
  have h := ncrk_le_H17s_anyField F L
  rwa [hc] at h

/-- **Theorem 1.2(1), the list over every field** (`main.tex` lines 110–112): for every field `F : Type`, finite or
infinite, `M(0), …, M(13)` over `F` are `0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16, 17, 20, 21`. -/
theorem MF_values (F : Type) [Field F] :
    MF F 0 = 0 ∧ MF F 1 = 1 ∧ MF F 2 = 3 ∧ MF F 3 = 4 ∧ MF F 4 = 6 ∧ MF F 5 = 7 ∧ MF F 6 = 10 ∧
      MF F 7 = 11 ∧ MF F 8 = 13 ∧ MF F 9 = 14 ∧ MF F 10 = 16 ∧ MF F 11 = 17 ∧ MF F 12 = 20 ∧
      MF F 13 = 21 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := H17s_values_1_25
  have h0 : H17s 0 = 0 := H17s_base.1
  have key : ∀ r s, H17s r = s →
      (∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule F (Matrix m n F)),
        crk (PaperIII.bc (AlgebraicClosure F) L) = r ∧ ncrk L = s) → MF F r = s :=
    fun r s hs hw => MF_eq F r s (fun m n _ _ L hc => (MF_ub F r m n L hc).trans_eq hs) hw
  have wd : ∀ r, ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule F (Matrix m n F)),
      crk (PaperIII.bc (AlgebraicClosure F) L) = r ∧ ncrk L = 3 * r / 2 := fun r => by
    obtain ⟨c, b, L, hc, hn⟩ := wit_dim3 F r
    exact ⟨_, _, inferInstance, inferInstance, L, hc, hn⟩
  have wX : ∀ k, ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule F (Matrix m n F)),
      crk (PaperIII.bc (AlgebraicClosure F) L) = 6 + k ∧ ncrk L = 10 + 3 * k / 2 := fun k => by
    obtain ⟨c, b, L, hc, hn⟩ := wit_dim3 F k
    exact ⟨_, _, inferInstance, inferInstance, dsum (Xsp F) L,
      by rw [bc_dsum, crk_dsum, crk_bc_Xsp, hc], by rw [ncrk_dsum, ncrk_Xsp, hn]⟩
  have w12 : ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule F (Matrix m n F)),
      crk (PaperIII.bc (AlgebraicClosure F) L) = 12 ∧ ncrk L = 20 :=
    ⟨_, _, inferInstance, inferInstance, dsum (Xsp F) (Xsp F),
      by rw [bc_dsum, crk_dsum, crk_bc_Xsp], by rw [ncrk_dsum, ncrk_Xsp]⟩
  have w13 : ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule F (Matrix m n F)),
      crk (PaperIII.bc (AlgebraicClosure F) L) = 13 ∧ ncrk L = 21 := by
    obtain ⟨c, b, L, hc, hn⟩ := wit_dim3 F 1
    exact ⟨_, _, inferInstance, inferInstance, dsum (dsum (Xsp F) (Xsp F)) L,
      by rw [bc_dsum, bc_dsum, crk_dsum, crk_dsum, crk_bc_Xsp, hc],
      by rw [ncrk_dsum, ncrk_dsum, ncrk_Xsp, hn]⟩
  exact ⟨key 0 0 h0 (by simpa using wd 0), key 1 1 h1 (by simpa using wd 1), key 2 3 h2 (by simpa using wd 2),
    key 3 4 h3 (by simpa using wd 3), key 4 6 h4 (by simpa using wd 4), key 5 7 h5 (by simpa using wd 5),
    key 6 10 h6 (by simpa using wX 0), key 7 11 h7 (by simpa using wX 1), key 8 13 h8 (by simpa using wX 2),
    key 9 14 h9 (by simpa using wX 3), key 10 16 h10 (by simpa using wX 4), key 11 17 h11 (by simpa using wX 5),
    key 12 20 h12 w12, key 13 21 h13 w13⟩

end PaperVI
