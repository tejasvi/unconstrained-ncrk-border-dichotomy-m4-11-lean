module

public import PaperIII.Prop35Eight

/-!
# The base case `r = 4`: `M(4) ≤ 6`, from the classification

Over an infinite field `K`, from the classification of matrix spaces of commutative rank at most 2
(`Alt3Classification K`):

* `alt3_blocks_false` — for `L ∋ diag(I_r, 0)` with `crk L = r ≤ 5`, the blocks `Q(L)` and `R(L)` cannot both be
  of type `Alt₃`. This is the argument of Proposition 3.3, case `(crk Q, crk R) = (2, 2)` (`prop33_case1`), for
  every `r ≤ 5`: the fixed matrix `T = π' ι` is nonzero because `im ι` (dimension 3) is not inside `ker π'`
  (dimension `r − 3`).
* `ncrkBound_four` — **`M(4) ≤ 6`**: every matrix space with `crk = 4` has `ncrk ≤ 6`. If `ncrk = 7`, then
  `ncrk Q, ncrk R ≥ 3`, so `crk Q = crk R = 2` and `ncrk Q = ncrk R = 3`, and both blocks are of type `Alt₃`.
  The paper takes this bound from the earlier paper.
* `ncrk_le_H12_classif`, `ncrk_le_two_mul_sub_three_classif`, `ncrk_log_bound_classif` — Theorem 1.2 (1)–(2)
  for matrix spaces over an infinite field, with all four base cases `r = 4, 5, 8, 12` derived from the
  classification: the only input is `Alt3Classification K`.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

variable {K : Type*} [Field K] [Infinite K] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

omit [DecidableEq m] in
/-- **Both blocks of type `Alt₃` is impossible** when `crk L = r ≤ 5` (the argument of Proposition 3.3, case
`(2, 2)`, for every `r ≤ 5`). -/
theorem alt3_blocks_false {r : ℕ} (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hr : r ≤ 5) (hQ : Alt3Type (L.map blkQ))
    (hR : Alt3Type (L.map blkR)) : False := by
  obtain ⟨ι, π, uQ, sQ, tQ, hι, hπ, hindQ, hQf⟩ := Alt3Type.pull L blkQ hQ
  obtain ⟨ι', π', uR, sR, tR, hι', hπ', hindR, hRf⟩ := Alt3Type.pull L blkR hR
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin 3) (Fin 3) K, T = π' * ι := ⟨_, rfl⟩
  -- `Alt₃'(B) T Alt₃(B) = 0`
  have hkey : ∀ B ∈ L, alt3 (uR B) (sR B) (tR B) * (T * alt3 (uQ B) (sQ B) (tQ B)) = 0 := by
    intro B hB
    have h0 : B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := by
      have := (higher_id L hA hcrk hB).2 0
      simpa using this
    have e1 : B.toBlocks₂₁ = ι' * alt3 (uR B) (sR B) (tR B) * π' := hRf B hB
    have e2 : B.toBlocks₁₂ = ι * alt3 (uQ B) (sQ B) (tQ B) * π := hQf B hB
    rw [e1, e2] at h0
    refine eq_zero_of_mul_mul_eq_zero ι' π hι' hπ _ ?_
    rw [hT]
    simpa [Matrix.mul_assoc] using h0
  -- `T ≠ 0`, since `im ι` (dimension 3) is not inside `ker π'` (dimension `r − 3 ≤ 2`)
  have hTne : T ≠ 0 := by
    intro h0
    have hle : LinearMap.range (Matrix.toLin' ι) ≤ LinearMap.ker (Matrix.toLin' π') := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← hT, h0]
      simp
    have h1 := Submodule.finrank_mono hle
    have h2 : finrank K (LinearMap.range (Matrix.toLin' ι)) = 3 := by
      rw [Matrix.toLin'_apply']; exact hι
    have h3 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' π')
    have h4 : finrank K (LinearMap.range (Matrix.toLin' π')) = 3 := by
      rw [Matrix.toLin'_apply']; exact hπ'
    rw [Module.finrank_fin_fun] at h3
    omega
  -- the columns of `T Alt₃(B)` are multiples of `(s', t', −u')(B)`
  have hcol : ∀ j : Fin 3, ∃ γ : K, ∀ B ∈ L, ∀ i,
      (T * alt3 (uQ B) (sQ B) (tQ B)) i j = γ * (![sR, tR, -uR] i B) := by
    intro j
    obtain ⟨γ, hγ⟩ := alt3_col_syzygy (uR.domRestrict L) (sR.domRestrict L) (tR.domRestrict L) hindR
      (fun i => (entryL T i j (alt3Lin uQ sQ tQ)).domRestrict L) (fun B => by
        funext i'
        have := congrFun (congrFun (hkey B B.2) i') j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, entryL_apply, alt3Lin_apply] using this)
    refine ⟨γ, fun B hB i => ?_⟩
    have := LinearMap.congr_fun (congrFun hγ i) ⟨B, hB⟩
    fin_cases i <;> simpa [entryL_apply, alt3Lin_apply] using this
  choose γ hγ using hcol
  by_cases hall : ∀ j, γ j = 0
  · -- then `T Alt₃(B) = 0` on `L`, so `T = 0`
    obtain ⟨B₁, B₂, B₃, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ :=
      exists_dual_points (uQ.domRestrict L) (sQ.domRestrict L) (tQ.domRestrict L) hindQ
    simp only [LinearMap.domRestrict_apply] at h11 h12 h13 h21 h22 h23
    apply hTne
    refine eq_zero_of_mul_alt3 T (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · have := hγ 0 B₁ B₁.2 i; rwa [h11, h12, h13, hall, zero_mul] at this
    · have := hγ 1 B₁ B₁.2 i; rwa [h11, h12, h13, hall, zero_mul] at this
    · have := hγ 1 B₂ B₂.2 i; rwa [h21, h22, h23, hall, zero_mul] at this
  · -- otherwise `u', s', t'` lie in the span of the two nonzero entries of a column of `Alt₃`
    simp only [not_forall] at hall
    obtain ⟨j, hj⟩ := hall
    set e : Fin 3 → (L →ₗ[K] K) := fun k => (entryL 1 k j (alt3Lin uQ sQ tQ)).domRestrict L with he
    have he0 : e j = 0 := by
      refine LinearMap.ext fun B => ?_
      fin_cases j <;> simp [he, entryL_apply, alt3Lin_apply, alt3]
    have hS : finrank K (Submodule.span K (Set.range e)) ≤ 2 := by
      show Set.finrank K (Set.range e) ≤ 2
      have hnli : ¬ LinearIndependent K e := fun h => h.ne_zero j he0
      rw [linearIndependent_iff_card_eq_finrank_span] at hnli
      have := finrank_range_le_card (R := K) e
      simp only [Fintype.card_fin] at hnli this
      omega
    have hmem : ∀ i, (![sR, tR, -uR] i).domRestrict L ∈ Submodule.span K (Set.range e) := by
      intro i
      have hrepr : (![sR, tR, -uR] i).domRestrict L = ∑ k, ((γ j)⁻¹ * T i k) • e k := by
        refine LinearMap.ext fun B => ?_
        have := hγ j B B.2 i
        rw [LinearMap.sum_apply]
        simp only [LinearMap.domRestrict_apply, LinearMap.smul_apply, he, entryL_apply, alt3Lin_apply,
          Matrix.one_mul, smul_eq_mul]
        rw [Matrix.mul_apply] at this
        have hσ : ![sR, tR, -uR] i ↑B =
            (γ j)⁻¹ * ∑ k, T i k * alt3 (uQ ↑B) (sQ ↑B) (tQ ↑B) k j := by
          rw [this]; field_simp
        rw [hσ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hrepr]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hu : uR.domRestrict L ∈ Submodule.span K (Set.range e) := by
      have h2 := Submodule.neg_mem _ (hmem 2)
      convert h2 using 1
      refine LinearMap.ext fun B => ?_
      simp
    have h3 := three_le_finrank_of_li hindR (Submodule.span K (Set.range e)) (fun i => by
      fin_cases i
      · simpa using hu
      · simpa using hmem 0
      · simpa using hmem 1)
    omega

/-- **`M(4) ≤ 6`** over an infinite field, from the classification of matrix spaces of commutative rank at
most 2 (`Alt3Classification K`): every matrix space with `crk = 4` has `ncrk ≤ 6`. -/
theorem ncrkBound_four (hcl : Alt3Classification K) : NcrkBound K 4 6 := by
  intro p q _ _ _ _ X hX
  by_contra hcon
  obtain ⟨a, b, L, hA, hcrk, hncrk, -⟩ := exists_normal_form X
  have hn7 : 7 ≤ ncrk L := by rw [hncrk]; omega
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
  -- `crk Q = crk R = 2` and `ncrk Q = ncrk R = 3`: both blocks are of type `Alt₃`
  have hQt := hcl _ _ (L.map blkQ) (by omega) (by omega)
  have hRt := hcl _ _ (L.map blkR) (by omega) (by omega)
  exact alt3_blocks_false L hA hcrk (by omega) hQt hRt

/-- **Theorem 1.2 (1) for matrix spaces over an infinite field** from the classification of spaces of
commutative rank at most 2 only: all four base cases `r = 4, 5, 8, 12` are derived from it. -/
theorem ncrk_le_H12_classif (hcl : Alt3Classification K) : ∀ r, NcrkBound K r (H12 r) :=
  ncrk_le_H12_cls hcl (ncrkBound_four hcl)

/-- **Theorem 1.2 (1), `Δ(r) ≥ 3` for `r ≥ 7`**, for matrix spaces over an infinite field, from the
classification only. -/
theorem ncrk_le_two_mul_sub_three_classif (hcl : Alt3Classification K) {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (L : Submodule K (Matrix m n K)) (hL : 7 ≤ crk L) :
    ncrk L + 3 ≤ 2 * crk L :=
  ncrk_le_two_mul_sub_three_cls hcl (ncrkBound_four hcl) L hL

/-- **Theorem 1.2 (2) for matrix spaces over an infinite field**, from the classification only. -/
theorem ncrk_log_bound_classif (hcl : Alt3Classification K) {p q : Type} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K)) (hX : 1 ≤ crk X) :
    ncrk X + (Nat.log 2 (crk X) / 3 + 1 + if 7 ≤ crk X then 1 else 0) ≤ 2 * crk X :=
  ncrk_log_bound_cls hcl (ncrkBound_four hcl) X hX

end PaperIII

end
