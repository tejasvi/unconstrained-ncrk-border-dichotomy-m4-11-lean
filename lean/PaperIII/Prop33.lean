module

public import PaperIII.Transpose
public import PaperIII.NormalForm
public import PaperIII.Alt3
public import PaperIII.Lemma41Three
public import PaperIII.LogGap
public import Mathlib.Tactic.Module

/-!
# Proposition 3.3: `M(5) ≤ 7`

The classification of matrix spaces of commutative rank at most 2 that the paper cites is taken as a named
input, in the form the proof uses (`Alt3Classification K`): a matrix space over `K` with `crk = 2` and
`ncrk = 3` is, after changes of basis, the full space `Alt₃` in a `3 × 3` block (`Alt3Type`).

* `Alt3Type X` — there are `ι` (rank 3), `π` (rank 3) and linear forms `u, s, t`, linearly independent on `X`,
  with `A = ι · Alt₃(u(A), s(A), t(A)) · π` for every `A ∈ X`.
* `alt3_left_outer` — from Lemma 3.2: if `∑ᵢ Alt₃(B)ᵢⱼ Fᵢ(B) = 0` for vector-valued linear `Fᵢ`, then
  `Fᵢ(B) = (s, t, −u)ᵢ(B) · γ` for a fixed vector `γ`.
* `bilin_vanish_of_generic` — an identity `g(B) h(B) = 0`, quadratic in `B`, that holds wherever a rank
  condition holds, holds on all of `L`.
* `prop33_case1`, `prop33_case2` — the cases `(crk Q, crk R) = (2, 2)` and `(2, 3)`; the case `(3, 2)` is the
  transpose of `(2, 3)`.
* `ncrkBound_five` — **Proposition 3.3** over an infinite field, from `Alt3Classification K`.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

section Gen

variable {K : Type*} [Field K]

/-- `B ↦ Alt₃(u B, s B, t B)`. -/
def alt3Lin {E : Type*} [AddCommGroup E] [Module K E] (u s t : E →ₗ[K] K) :
    E →ₗ[K] Matrix (Fin 3) (Fin 3) K where
  toFun B := alt3 (u B) (s B) (t B)
  map_add' B C := by ext i j; fin_cases i <;> fin_cases j <;> simp [alt3] <;> ring
  map_smul' c B := by ext i j; fin_cases i <;> fin_cases j <;> simp [alt3]

theorem alt3Lin_apply {E : Type*} [AddCommGroup E] [Module K E] (u s t : E →ₗ[K] K) (B : E) :
    alt3Lin u s t B = alt3 (u B) (s B) (t B) := rfl

/-- `B ↦ (M · φ(B))ᵢⱼ`. -/
def entryL {E : Type*} [AddCommGroup E] [Module K E] (M : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3)
    (φ : E →ₗ[K] Matrix (Fin 3) (Fin 3) K) : E →ₗ[K] K where
  toFun B := (M * φ B) i j
  map_add' B C := by simp [Matrix.mul_add]
  map_smul' c B := by simp

theorem entryL_apply {E : Type*} [AddCommGroup E] [Module K E] (M : Matrix (Fin 3) (Fin 3) K)
    (i j : Fin 3) (φ : E →ₗ[K] Matrix (Fin 3) (Fin 3) K) (B : E) : entryL M i j φ B = (M * φ B) i j := rfl

/-- **From Lemma 3.2:** if `∑ᵢ Alt₃(B)ᵢⱼ Fᵢ(B) = 0` for all `B` and `j`, then `Fᵢ(B) = (s, t, −u)ᵢ(B) γ`. -/
theorem alt3_left_outer {L₀ W : Type*} [AddCommGroup L₀] [Module K L₀] [AddCommGroup W] [Module K W]
    (u s t : L₀ →ₗ[K] K) (hind : LinearIndependent K ![u, s, t]) (F : Fin 3 → L₀ →ₗ[K] W)
    (hF : ∀ B j, ∑ i, alt3 (u B) (s B) (t B) i j • F i B = 0) :
    ∃ γ : W, ∀ i B, F i B = (![s, t, -u] i B) • γ := by
  obtain ⟨B₁, B₂, B₃, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := exists_dual_points u s t hind
  refine ⟨F 0 B₂, fun i B => ?_⟩
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K _).mp fun φ => ?_
  obtain ⟨γ, hγ⟩ := alt3_row_syzygy u s t hind (fun i => φ ∘ₗ F i) (fun B => by
    funext j
    have := congrArg φ (hF B j)
    rw [map_sum, map_zero] at this
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, LinearMap.comp_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    rw [map_smul, smul_eq_mul, mul_comm])
  have e : ∀ i B, φ (F i B) = γ * (![s, t, -u] i B) := fun i B => by
    have := LinearMap.congr_fun (congrFun hγ i) B
    simpa using this
  have e0 := e 0 B₂
  simp only [Matrix.cons_val_zero, h22, mul_one] at e0
  rw [map_sub, map_smul, smul_eq_mul, e i B, e0]
  ring

/-- A vector `a + t b + t² c` that vanishes for infinitely many `t` has `c = 0`. -/
theorem quad_vanish {W : Type*} [AddCommGroup W] [Module K W] (a b c : W) {S : Set K}
    (hS : S.Infinite) (h : ∀ t ∈ S, a + t • b + (t * t) • c = 0) : c = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K c).mp fun φ => ?_
  have hp : (Polynomial.C (φ a) + Polynomial.C (φ b) * Polynomial.X +
      Polynomial.C (φ c) * Polynomial.X ^ 2 : Polynomial K) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hS.mono fun t ht => ?_
    have := congrArg φ (h t ht)
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at this
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    linear_combination this
  have := congrArg (fun p => Polynomial.coeff p 2) hp
  simpa [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow] using this

/-- **Generic vanishing:** if `g(B) (h(B) x) = 0` whenever the rank condition `c` holds at `B ∈ L`, and `c`
holds somewhere in `L`, then `g(B) (h(B) x) = 0` on all of `L`. -/
theorem bilin_vanish_of_generic [Infinite K] {a b : Type*} (L : Submodule K (Matrix a b K))
    {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (g : Matrix a b K →ₗ[K] (V →ₗ[K] W)) (h : Matrix a b K →ₗ[K] (U →ₗ[K] V))
    (c : RankCond K a b) (hc : ∃ B₀ ∈ L, c.Holds B₀)
    (hzero : ∀ B ∈ L, c.Holds B → ∀ x, g B (h B x) = 0) : ∀ B ∈ L, ∀ x, g B (h B x) = 0 := by
  obtain ⟨B₀, hB₀, hc₀⟩ := hc
  intro B hB x
  have hfin := finite_bad c.φ c.k B₀ B (Or.inl hc₀)
  refine quad_vanish (g B₀ (h B₀ x)) (g B₀ (h B x) + g B (h B₀ x)) (g B (h B x))
    hfin.infinite_compl fun t ht => ?_
  have hX := hzero (B₀ + t • B) (L.add_mem hB₀ (L.smul_mem t hB)) (by simpa [RankCond.Holds] using ht) x
  rw [← hX]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  module

theorem injective_of_rank_eq {p : Type*} [Fintype p] (ι : Matrix p (Fin 3) K) (h : ι.rank = 3) :
    Function.Injective (Matrix.toLin' ι) := by
  rw [← LinearMap.ker_eq_bot]
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' ι)
  have h2 : finrank K (LinearMap.range (Matrix.toLin' ι)) = 3 := by
    rw [Matrix.toLin'_apply']; exact h
  rw [Module.finrank_fin_fun] at h1
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem surjective_of_rank_eq {q : Type*} [Fintype q] [DecidableEq q] (π : Matrix (Fin 3) q K)
    (h : π.rank = 3) : Function.Surjective (Matrix.toLin' π) := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun, Matrix.toLin'_apply']; exact h

/-- Three linearly independent vectors in a subspace force it to have dimension at least 3. -/
theorem three_le_finrank_of_li {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f : Fin 3 → V} (hf : LinearIndependent K f) (S : Submodule K V) (hS : ∀ i, f i ∈ S) :
    3 ≤ finrank K S := by
  have hg : LinearIndependent K (fun i => (⟨f i, hS i⟩ : S)) :=
    LinearIndependent.of_comp S.subtype hf
  simpa using hg.fintype_card_le_finrank

end Gen

section Def

variable {K : Type*} [Field K] {p q : Type*} [Fintype p] [Fintype q]

/-- `X` is, after changes of basis, the full space `Alt₃` in a `3 × 3` block. -/
def Alt3Type (X : Submodule K (Matrix p q K)) : Prop :=
  ∃ (ι : Matrix p (Fin 3) K) (π : Matrix (Fin 3) q K) (u s t : Matrix p q K →ₗ[K] K),
    ι.rank = 3 ∧ π.rank = 3 ∧
    LinearIndependent K ![u.domRestrict X, s.domRestrict X, t.domRestrict X] ∧
    ∀ A ∈ X, A = ι * alt3 (u A) (s A) (t A) * π

/-- **The cited classification of matrix spaces of commutative rank at most 2**, in the form used in
Proposition 3.3: over `K`, every matrix space with `crk = 2` and `ncrk = 3` is of type `Alt₃`. -/
def Alt3Classification (K : Type*) [Field K] : Prop :=
  ∀ (p q : Type) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)), crk X = 2 → ncrk X = 3 → Alt3Type X

omit [Fintype p] [Fintype q] in
/-- The entry `A ↦ A i j`. -/
def entryMap (i j : Fin 3) : Matrix (Fin 3) (Fin 3) K →ₗ[K] K where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype p] [Fintype q] in
theorem entryMap_apply (i j : Fin 3) (A : Matrix (Fin 3) (Fin 3) K) : entryMap i j A = A i j := rfl

omit [Fintype p] [Fintype q] in
/-- **Sanity check of the encoding:** the full space `Alt₃ ⊆ Mat₃(K)` is of type `Alt₃` (with
`ι = π = 1`). `Alt3Classification K` itself is proved over every infinite field in `Alt3Class.lean`
(`alt3Classification`). -/
theorem alt3Type_full :
    Alt3Type (LinearMap.range (alt3Lin (LinearMap.proj (R := K) (φ := fun _ : Fin 3 => K) 0)
      (LinearMap.proj 1) (LinearMap.proj 2))) := by
  refine ⟨1, 1, entryMap 0 1, -entryMap 1 2, entryMap 0 2, by simp [Matrix.rank_one],
    by simp [Matrix.rank_one], ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have key : ∀ v : Fin 3 → K, g 0 * v 0 + g 1 * v 1 + g 2 * v 2 = 0 := fun v => by
      have := LinearMap.congr_fun hg ⟨_, v, rfl⟩
      simpa [Fin.sum_univ_three, alt3Lin_apply, entryMap_apply, alt3] using this
    have h0 := key (Pi.single 0 1)
    have h1 := key (Pi.single 1 1)
    have h2 := key (Pi.single 2 1)
    simp at h0 h1 h2
    fin_cases i <;> assumption
  · rintro _ ⟨v, rfl⟩
    simp [alt3Lin_apply, entryMap_apply, alt3]

omit [Fintype p] in
/-- An `Alt₃` structure on `φ(L)`, pulled back to `L`. -/
theorem Alt3Type.pull {E : Type*} [AddCommGroup E] [Module K E] (L : Submodule K E)
    (φ : E →ₗ[K] Matrix p q K) (h : Alt3Type (L.map φ)) :
    ∃ (ι : Matrix p (Fin 3) K) (π : Matrix (Fin 3) q K) (u s t : E →ₗ[K] K),
      ι.rank = 3 ∧ π.rank = 3 ∧
      LinearIndependent K ![u.domRestrict L, s.domRestrict L, t.domRestrict L] ∧
      ∀ B ∈ L, φ B = ι * alt3 (u B) (s B) (t B) * π := by
  obtain ⟨ι, π, u, s, t, hι, hπ, hind, hform⟩ := h
  refine ⟨ι, π, u ∘ₗ φ, s ∘ₗ φ, t ∘ₗ φ, hι, hπ, ?_,
    fun B hB => hform _ (Submodule.mem_map_of_mem hB)⟩
  have hinj : LinearMap.ker (LinearMap.dualMap (φ.submoduleMap L)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (LinearMap.dualMap_injective_of_surjective (φ.submoduleMap_surjective L))
  have := hind.map' _ hinj
  convert this using 1
  funext i
  fin_cases i <;> exact LinearMap.ext fun x => rfl

end Def

variable {K : Type*} [Field K] [Infinite K] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

omit [Infinite K] in
/-- If `ι` is injective and `π` surjective, then `ι M π = 0` forces `M = 0`. -/
theorem eq_zero_of_mul_mul_eq_zero {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (ι : Matrix p (Fin 3) K) (π : Matrix (Fin 3) q K) (hι : ι.rank = 3) (hπ : π.rank = 3)
    (M : Matrix (Fin 3) (Fin 3) K) (h : ι * M * π = 0) : M = 0 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun w => ?_
  obtain ⟨x, rfl⟩ := surjective_of_rank_eq π hπ w
  apply injective_of_rank_eq ι hι
  have := congrArg (fun A => Matrix.toLin' A x) h
  simpa [Matrix.toLin'_mul] using this

omit [Infinite K] in
/-- `Alt₃(1, 0, 0)`, `Alt₃(0, 1, 0)` determine `T`: if `T Alt₃(1,0,0)` has zero columns `0, 1` and
`T Alt₃(0,1,0)` has zero column `1`, then `T = 0`. -/
theorem eq_zero_of_mul_alt3 (T : Matrix (Fin 3) (Fin 3) K)
    (h1 : ∀ i, (T * alt3 (1 : K) 0 0) i 0 = 0) (h2 : ∀ i, (T * alt3 (1 : K) 0 0) i 1 = 0)
    (h3 : ∀ i, (T * alt3 (0 : K) 1 0) i 1 = 0) : T = 0 := by
  ext i k
  have e1 := h1 i
  have e2 := h2 i
  have e3 := h3 i
  simp [Matrix.mul_apply, Fin.sum_univ_three, alt3] at e1 e2 e3
  fin_cases k <;> simp_all

omit [DecidableEq m] in
/-- **Proposition 3.3, case `(crk Q, crk R) = (2, 2)`:** both blocks of type `Alt₃` is impossible. -/
theorem prop33_case1 (L : Submodule K (Matrix (Fin 5 ⊕ m) (Fin 5 ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = 5) (hQ : Alt3Type (L.map blkQ))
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
  -- `T ≠ 0`, since `im ι` (dimension 3) is not inside `ker π'` (dimension 2)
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

/-! ### Case `(crk Q, crk R) = (2, 3)` -/

section Case2

omit [Infinite K] in
theorem sum_smul_single (c : Fin 3 → K) : ∑ i, c i • (Pi.single i (1 : K) : Fin 3 → K) = c := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

/-- `B ↦ φ(B) v`. -/
def evalAt {E V W : Type*} [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (φ : E →ₗ[K] (V →ₗ[K] W)) (v : V) : E →ₗ[K] W where
  toFun B := φ B v
  map_add' B C := by simp
  map_smul' c B := by simp

/-- The block `P(B)` (top left) as a linear map. -/
def blkP {r : ℕ} : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] Matrix (Fin r) (Fin r) K where
  toFun B := B.toBlocks₁₁
  map_add' _ _ := Matrix.ext fun _ _ => rfl
  map_smul' _ _ := Matrix.ext fun _ _ => rfl

/-- `B ↦ P(B)` as a linear map on `K^r`. -/
noncomputable def Plin {r : ℕ} :
    Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] ((Fin r → K) →ₗ[K] (Fin r → K)) :=
  (Matrix.toLin' : Matrix (Fin r) (Fin r) K ≃ₗ[K] _).toLinearMap ∘ₗ blkP

omit [Infinite K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem Plin_apply {r : ℕ} (B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) (v : Fin r → K) :
    Plin B v = B.toBlocks₁₁ *ᵥ v := by
  simp [Plin, blkP, Matrix.toLin'_apply]

omit [Fintype m] [DecidableEq m] in
/-- Case 2, first step: `R(B) P(B) ι Alt₃(B) = 0`, and `R(B) ι a = λ(a, B) γ` for a fixed `γ`. -/
theorem case2_outer_R (L : Submodule K (Matrix (Fin 5 ⊕ m) (Fin 5 ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = 5) (ι : Matrix (Fin 5) (Fin 3) K)
    (π : Matrix (Fin 3) n K) (u s t : Matrix (Fin 5 ⊕ m) (Fin 5 ⊕ n) K →ₗ[K] K) (hπ : π.rank = 3)
    (hind : LinearIndependent K ![u.domRestrict L, s.domRestrict L, t.domRestrict L])
    (hQf : ∀ B ∈ L, B.toBlocks₁₂ = ι * alt3 (u B) (s B) (t B) * π) :
    (∀ B ∈ L, ∀ w, Rlin B (Plin B (Matrix.toLin' ι (alt3 (u B) (s B) (t B) *ᵥ w))) = 0) ∧
    ∃ γ : m → K, ∀ B ∈ L, ∀ a : Fin 3 → K,
      Rlin B (Matrix.toLin' ι a) = (∑ i, a i * ![s, t, -u] i B) • γ := by
  have hk : ∀ B ∈ L, ∀ k, B.toBlocks₂₁ * B.toBlocks₁₁ ^ k * (ι * alt3 (u B) (s B) (t B) * π) = 0 :=
    fun B hB k => by rw [← hQf B hB]; exact (higher_id L hA hcrk hB).2 k
  have hRQw : ∀ B ∈ L, ∀ w, Rlin B (Matrix.toLin' ι (alt3 (u B) (s B) (t B) *ᵥ w)) = 0 := by
    intro B hB w
    obtain ⟨x, rfl⟩ := surjective_of_rank_eq π hπ w
    have := congrArg (· *ᵥ x) (hk B hB 0)
    simpa [Rlin_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc] using this
  refine ⟨fun B hB w => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := surjective_of_rank_eq π hπ w
    have := congrArg (· *ᵥ x) (hk B hB 1)
    simpa [Rlin_apply, Plin_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      using this
  obtain ⟨γ, hγ⟩ := alt3_left_outer (u.domRestrict L) (s.domRestrict L) (t.domRestrict L) hind
    (fun i => (evalAt Rlin (Matrix.toLin' ι (Pi.single i 1))).domRestrict L) (fun B j => by
      have h0 := hRQw B B.2 (Pi.single j 1)
      have hv : alt3 (u B) (s B) (t B) *ᵥ Pi.single j 1 =
          ∑ i, alt3 (u B) (s B) (t B) i j • (Pi.single i (1 : K) : Fin 3 → K) := by
        rw [sum_smul_single]; ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hv, map_sum, map_sum] at h0
      simpa [evalAt, map_smul] using h0)
  refine ⟨γ, fun B hB a => ?_⟩
  have ha : Matrix.toLin' ι a = ∑ i, a i • Matrix.toLin' ι (Pi.single i 1) := by
    conv_lhs => rw [← sum_smul_single a]
    rw [map_sum]; simp only [map_smul]
  rw [ha, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hγ i ⟨B, hB⟩
  simp only [LinearMap.domRestrict_apply, evalAt, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [map_smul, this, smul_smul]
  fin_cases i <;> simp

omit [Infinite K] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- Case 2, second step: the block `R₂₂(B) : V₂ → M'` has `crk = 2`, else `ncrk R ≤ 2`. -/
theorem case2_R22 (L : Submodule K (Matrix (Fin 5 ⊕ m) (Fin 5 ⊕ n) K))
    (ι : Matrix (Fin 5) (Fin 3) K) (hι : ι.rank = 3) (γ : m → K)
    (hγ : ∀ B ∈ L, ∀ a, Rlin B (Matrix.toLin' ι a) ∈ K ∙ γ)
    (V₂ : Submodule K (Fin 5 → K)) (hV : IsCompl (LinearMap.range (Matrix.toLin' ι)) V₂)
    (M' : Submodule K (m → K)) (hM : IsCompl (K ∙ γ) M') (hR3 : 3 ≤ ncrk (L.map blkR))
    (hone : SpaceBound K 1 1) :
    2 ≤ lcrk (L.map (sandw (Submodule.projectionOnto M' (K ∙ γ) hM.symm) V₂.subtype Rlin)) := by
  set R22 := sandw (Submodule.projectionOnto M' (K ∙ γ) hM.symm) V₂.subtype
    (Rlin : Matrix (Fin 5 ⊕ m) (Fin 5 ⊕ n) K →ₗ[K] _) with hR22
  by_contra hlt
  have hle1 : lncrk (L.map R22) ≤ 1 := by
    rcases Nat.eq_zero_or_pos (lcrk (L.map R22)) with h0 | h0
    · rw [lncrk_eq_zero_of_lcrk_eq_zero h0]; omega
    · have := hone.lin (L.map R22) h0; omega
  obtain ⟨U₂, Y₂, hc₂, hs₂⟩ := exists_min_comp (L.map R22)
  have hdimV : finrank K (LinearMap.range (Matrix.toLin' ι)) + finrank K V₂ = 5 := by
    have := Submodule.finrank_add_eq_of_isCompl hV; rwa [Module.finrank_fin_fun] at this
  have h3 : finrank K (LinearMap.range (Matrix.toLin' ι)) = 3 := by rw [Matrix.toLin'_apply']; exact hι
  have hcomp : LIsComp (L.map Rlin) (LinearMap.range (Matrix.toLin' ι) ⊔ U₂.map V₂.subtype)
      ((K ∙ γ) ⊔ Y₂.map M'.subtype) := by
    rintro _ ⟨B, hB, rfl⟩ v hv
    obtain ⟨v₃, hv₃, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a, rfl⟩ := hv₃
    obtain ⟨w₂, hw₂, rfl⟩ := hw
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (hγ B hB a)) ?_
    have hdec := Submodule.projection_add_projection_eq_self hM (Rlin B (V₂.subtype w₂))
    rw [Submodule.projection_apply, Submodule.projection_apply] at hdec
    rw [← hdec]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.coe_mem _)) (Submodule.mem_sup_right ?_)
    exact ⟨_, hc₂ _ (Submodule.mem_map_of_mem hB) w₂ hw₂, rfl⟩
  have hle := lncrk_le hcomp
  have hY : finrank K ↥((K ∙ γ) ⊔ Y₂.map M'.subtype) ≤ 1 + finrank K Y₂ := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ γ) (Y₂.map M'.subtype)
    have h2 : finrank K (K ∙ γ) ≤ 1 := by
      have := finrank_span_le_card (R := K) ({γ} : Set (m → K)); simpa using this
    rw [Submodule.finrank_map_subtype_eq] at h1
    omega
  have hU : finrank K ↥(LinearMap.range (Matrix.toLin' ι) ⊔ U₂.map V₂.subtype) = 3 + finrank K U₂ := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (Matrix.toLin' ι))
      (U₂.map V₂.subtype)
    have hinf : LinearMap.range (Matrix.toLin' ι) ⊓ U₂.map V₂.subtype = ⊥ :=
      eq_bot_iff.mpr fun x hx => by
        obtain ⟨hx1, y, -, rfl⟩ := Submodule.mem_inf.mp hx
        have : (y : Fin 5 → K) ∈ LinearMap.range (Matrix.toLin' ι) ⊓ V₂ :=
          Submodule.mem_inf.mpr ⟨hx1, y.2⟩
        rw [hV.inf_eq_bot, Submodule.mem_bot] at this
        rw [Submodule.mem_bot]; exact this
    rw [hinf, finrank_bot, Submodule.finrank_map_subtype_eq, h3] at h1
    omega
  rw [hU, Module.finrank_fin_fun] at hle
  have hUV : finrank K U₂ ≤ finrank K V₂ := Submodule.finrank_le U₂
  have hR : lncrk (L.map Rlin) = ncrk (L.map blkR) := lncrk_Rlin L
  omega

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- Case 2, third step: `P₂₁(B) Alt₃(B) = 0` on `L`, hence `P₂₁(B) a = λ(a, B) c₀` for a fixed `c₀`. -/
theorem case2_P21 (L : Submodule K (Matrix (Fin 5 ⊕ m) (Fin 5 ⊕ n) K))
    (ι : Matrix (Fin 5) (Fin 3) K) (u s t : Matrix (Fin 5 ⊕ m) (Fin 5 ⊕ n) K →ₗ[K] K)
    (hind : LinearIndependent K ![u.domRestrict L, s.domRestrict L, t.domRestrict L]) (γ : m → K)
    (hγ : ∀ B ∈ L, ∀ a, Rlin B (Matrix.toLin' ι a) ∈ K ∙ γ)
    (V₂ : Submodule K (Fin 5 → K)) (hV : IsCompl (LinearMap.range (Matrix.toLin' ι)) V₂)
    (hV₂ : finrank K V₂ = 2) (M' : Submodule K (m → K)) (hM : IsCompl (K ∙ γ) M')
    (hRPQ : ∀ B ∈ L, ∀ w, Rlin B (Plin B (Matrix.toLin' ι (alt3 (u B) (s B) (t B) *ᵥ w))) = 0)
    (h2 : 2 ≤ lcrk (L.map (sandw (Submodule.projectionOnto M' (K ∙ γ) hM.symm) V₂.subtype Rlin))) :
    ∃ c₀ : V₂, ∀ B ∈ L, ∀ a : Fin 3 → K,
      Submodule.projectionOnto V₂ _ hV.symm (Plin B (Matrix.toLin' ι a)) =
        (∑ i, a i * ![s, t, -u] i B) • c₀ := by
  set R22 := sandw (Submodule.projectionOnto M' (K ∙ γ) hM.symm) V₂.subtype
    (Rlin : Matrix (Fin 5 ⊕ m) (Fin 5 ⊕ n) K →ₗ[K] _) with hR22
  set P21 := sandw (Submodule.projectionOnto V₂ _ hV.symm) (Matrix.toLin' ι)
    (Plin : Matrix (Fin 5 ⊕ m) (Fin 5 ⊕ n) K →ₗ[K] _) with hP21
  set A3 := (Matrix.toLin' : Matrix (Fin 3) (Fin 3) K ≃ₗ[K] _).toLinearMap ∘ₗ alt3Lin u s t with hA3
  have hA3B : ∀ B w, A3 B w = alt3 (u B) (s B) (t B) *ᵥ w := fun B w => by
    simp [hA3, alt3Lin_apply, Matrix.toLin'_apply]
  -- `R₂₂(B) P₂₁(B) Alt₃(B) = 0` on `L`
  have hzero3 : ∀ B ∈ L, ∀ w, R22 B (P21 B (A3 B w)) = 0 := by
    intro B hB w
    set v := Plin B (Matrix.toLin' ι (alt3 (u B) (s B) (t B) *ᵥ w)) with hv
    have hdec := Submodule.projection_add_projection_eq_self hV v
    rw [Submodule.projection_apply, Submodule.projection_apply] at hdec
    have hRv : Rlin B v = 0 := hRPQ B hB w
    have h1 : Submodule.projectionOnto M' (K ∙ γ) hM.symm
        (Rlin B ↑(Submodule.projectionOnto (LinearMap.range (Matrix.toLin' ι)) V₂ hV v)) = 0 := by
      rw [Submodule.projectionOnto_apply_eq_zero_iff]
      obtain ⟨a, ha⟩ := (Submodule.projectionOnto (LinearMap.range (Matrix.toLin' ι)) V₂ hV v).2
      rw [← ha]; exact hγ B hB a
    have e1 : R22 B (P21 B (A3 B w)) = Submodule.projectionOnto M' (K ∙ γ) hM.symm
        (Rlin B ↑(Submodule.projectionOnto V₂ _ hV.symm v)) := by
      rw [hR22, hP21, sandw_apply, sandw_apply, hA3B]; rfl
    have e2 : Submodule.projectionOnto M' (K ∙ γ) hM.symm (Rlin B v) =
        Submodule.projectionOnto M' (K ∙ γ) hM.symm
          (Rlin B ↑(Submodule.projectionOnto (LinearMap.range (Matrix.toLin' ι)) V₂ hV v)) +
        Submodule.projectionOnto M' (K ∙ γ) hM.symm
          (Rlin B ↑(Submodule.projectionOnto V₂ _ hV.symm v)) := by
      rw [← map_add, ← map_add, hdec]
    rw [hRv, map_zero, h1, zero_add] at e2
    rw [e1]; exact e2.symm
  -- generic injectivity of `R₂₂`
  obtain ⟨B₀, hB₀, hrk₀⟩ := exists_rank_eq_lcrk_map L R22
  have hgen := bilin_vanish_of_generic L P21 A3 (RankCond.ofLin R22 2)
    ⟨B₀, hB₀, (RankCond.ofLin_holds _ _ _).mpr (by omega)⟩ (fun B hB hc w => by
      rw [RankCond.ofLin_holds] at hc
      have hinj : Function.Injective (R22 B) := by
        rw [← LinearMap.ker_eq_bot]
        have := LinearMap.finrank_range_add_finrank_ker (R22 B)
        have hle : finrank K (LinearMap.range (R22 B)) ≤ finrank K V₂ :=
          LinearMap.finrank_range_le _
        exact Submodule.finrank_eq_zero.mp (by omega)
      exact hinj (by rw [hzero3 B hB w, map_zero]))
  -- `P₂₁(B) eᵢ = (s, t, −u)ᵢ(B) c₀`
  obtain ⟨c₀, hc₀⟩ := alt3_left_outer (u.domRestrict L) (s.domRestrict L) (t.domRestrict L) hind
    (fun i => (evalAt P21 (Pi.single i 1)).domRestrict L) (fun B j => by
      have h0 := hgen B B.2 (Pi.single j 1)
      have hv : A3 B (Pi.single j 1) =
          ∑ i, alt3 (u B) (s B) (t B) i j • (Pi.single i (1 : K) : Fin 3 → K) := by
        rw [hA3B, sum_smul_single]; ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hv, map_sum] at h0
      simpa [evalAt, map_smul] using h0)
  refine ⟨c₀, fun B hB a => ?_⟩
  have hP : Submodule.projectionOnto V₂ _ hV.symm (Plin B (Matrix.toLin' ι a)) = P21 B a := by
    rw [hP21, sandw_apply]
  rw [hP]
  conv_lhs => rw [← sum_smul_single a]
  rw [map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hc₀ i ⟨B, hB⟩
  simp only [LinearMap.domRestrict_apply, evalAt, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [map_smul, this, smul_smul]
  fin_cases i <;> simp

omit [Infinite K] [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- Case 2, last step: the compression `(U, Y)` with `U = {x : x|_{K⁵} ∈ im ι}` (codimension 2) and
`Y = im ι ⊕ 0 + K (c₀, γ)` (dimension at most 4) gives `ncrk L ≤ 6`. -/
theorem case2_compression (L : Submodule K (Matrix (Fin 5 ⊕ m) (Fin 5 ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = 5) [Infinite K] (ι : Matrix (Fin 5) (Fin 3) K)
    (hι : ι.rank = 3) (π : Matrix (Fin 3) n K) (u s t : Matrix (Fin 5 ⊕ m) (Fin 5 ⊕ n) K →ₗ[K] K)
    (hQf : ∀ B ∈ L, B.toBlocks₁₂ = ι * alt3 (u B) (s B) (t B) * π) (γ : m → K)
    (hγ : ∀ B ∈ L, ∀ a : Fin 3 → K,
      Rlin B (Matrix.toLin' ι a) = (∑ i, a i * ![s, t, -u] i B) • γ)
    (V₂ : Submodule K (Fin 5 → K)) (hV : IsCompl (LinearMap.range (Matrix.toLin' ι)) V₂) (c₀ : V₂)
    (hc₀ : ∀ B ∈ L, ∀ a : Fin 3 → K,
      Submodule.projectionOnto V₂ _ hV.symm (Plin B (Matrix.toLin' ι a)) =
        (∑ i, a i * ![s, t, -u] i B) • c₀) :
    ncrk L ≤ 6 := by
  set π₂ := Submodule.projectionOnto V₂ _ hV.symm with hπ₂
  set f : (Fin 5 ⊕ n → K) →ₗ[K] V₂ := π₂ ∘ₗ LinearMap.funLeft K K (Sum.inl : Fin 5 → Fin 5 ⊕ n) with hf
  set U := LinearMap.ker f with hU
  set w : Fin 5 ⊕ m → K := Sum.elim (c₀ : Fin 5 → K) γ with hw
  set Y := (LinearMap.range (Matrix.toLin' ι)).map (inlExt K 5 m) ⊔ (K ∙ w) with hY
  have hcomp : IsCompression L U Y := by
    intro B hB x hx
    have hS := (higher_id L hA hcrk hB).1
    have hv : x ∘ Sum.inl ∈ LinearMap.range (Matrix.toLin' ι) := by
      rw [← Submodule.ker_projectionOnto hV.symm, LinearMap.mem_ker]
      exact hx
    obtain ⟨a, ha⟩ := hv
    set lam := ∑ i, a i * ![s, t, -u] i B with hlam
    have hR : B.toBlocks₂₁ *ᵥ (x ∘ Sum.inl) = lam • γ := by
      rw [← ha, ← Rlin_apply]; exact hγ B hB a
    have h2 : π₂ (B.toBlocks₁₁ *ᵥ (x ∘ Sum.inl)) = lam • c₀ := by
      rw [← ha, ← Plin_apply]; exact hc₀ B hB a
    have hd := Submodule.projection_add_projection_eq_self hV (B.toBlocks₁₁ *ᵥ (x ∘ Sum.inl))
    rw [Submodule.projection_apply, Submodule.projection_apply, ← hπ₂, h2] at hd
    have hQ : B.toBlocks₁₂ *ᵥ (x ∘ Sum.inr) ∈ LinearMap.range (Matrix.toLin' ι) :=
      ⟨alt3 (u B) (s B) (t B) *ᵥ (π *ᵥ (x ∘ Sum.inr)), by
        rw [hQf B hB]; simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
    set p3 := Submodule.projectionOnto _ V₂ hV (B.toBlocks₁₁ *ᵥ (x ∘ Sum.inl)) with hp3
    have e : B *ᵥ x = inlExt K 5 m ((p3 : Fin 5 → K) + B.toBlocks₁₂ *ᵥ (x ∘ Sum.inr)) + lam • w := by
      rw [mulVec_blocks B hS, ← hd, hR]
      ext (i | i)
      · simp [inlExt, hw]; ring
      · simp [inlExt, hw]
    rw [e]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left ⟨_, Submodule.add_mem _ p3.2 hQ, rfl⟩)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)))
  have key : ncrk L ≤ finrank K Y + (Fintype.card (Fin 5 ⊕ n) - finrank K U) :=
    Nat.sInf_le ⟨U, Y, hcomp, rfl⟩
  have h3 : finrank K (LinearMap.range (Matrix.toLin' ι)) = 3 := by
    rw [Matrix.toLin'_apply']; exact hι
  have hV2 : finrank K V₂ = 2 := by
    have := Submodule.finrank_add_eq_of_isCompl hV
    rw [Module.finrank_fin_fun, h3] at this; omega
  have hYd : finrank K Y ≤ 4 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      ((LinearMap.range (Matrix.toLin' ι)).map (inlExt K 5 m)) (K ∙ w)
    have h2 : finrank K ((LinearMap.range (Matrix.toLin' ι)).map (inlExt K 5 m)) = 3 := by
      rw [finrank_map_of_injective _ inlExt_injective, h3]
    have h4 : finrank K (K ∙ w) ≤ 1 := by
      have := finrank_span_le_card (R := K) ({w} : Set (Fin 5 ⊕ m → K)); simpa using this
    rw [← hY] at h1
    omega
  have hUd : finrank K U + 2 = 5 + Fintype.card n := by
    have hsurj : Function.Surjective f := by
      rw [hf, LinearMap.coe_comp]
      exact (Submodule.projectionOnto_surjective hV.symm).comp
        (LinearMap.funLeft_surjective_of_injective K K _ Sum.inl_injective)
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hV2] at h1
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h1
    rw [hU]
    omega
  simp only [Fintype.card_sum, Fintype.card_fin] at key
  omega

omit [DecidableEq m] in
/-- **Proposition 3.3, case `(crk Q, crk R) = (2, 3)`:** `Q` of type `Alt₃` and `ncrk R ≥ 3` give
`ncrk L ≤ 6`. -/
theorem prop33_case2 (L : Submodule K (Matrix (Fin 5 ⊕ m) (Fin 5 ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = 5) (hQ : Alt3Type (L.map blkQ))
    (hR3 : 3 ≤ ncrk (L.map blkR)) : ncrk L ≤ 6 := by
  obtain ⟨ι, π, u, s, t, hι, hπ, hind, hQf⟩ := Alt3Type.pull L blkQ hQ
  have hQf' : ∀ B ∈ L, B.toBlocks₁₂ = ι * alt3 (u B) (s B) (t B) * π := hQf
  obtain ⟨hRPQ, γ, hγ⟩ := case2_outer_R L hA hcrk ι π u s t hπ hind hQf'
  obtain ⟨V₂, hV⟩ := Submodule.exists_isCompl (LinearMap.range (Matrix.toLin' ι))
  obtain ⟨M', hM⟩ := Submodule.exists_isCompl (K ∙ γ)
  have hγs : ∀ B ∈ L, ∀ a, Rlin B (Matrix.toLin' ι a) ∈ K ∙ γ := fun B hB a => by
    rw [hγ B hB a]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self γ)
  have hV₂ : finrank K V₂ = 2 := by
    have h3 : finrank K (LinearMap.range (Matrix.toLin' ι)) = 3 := by
      rw [Matrix.toLin'_apply']; exact hι
    have := Submodule.finrank_add_eq_of_isCompl hV
    rw [Module.finrank_fin_fun, h3] at this; omega
  have h2 := case2_R22 L ι hι γ hγs V₂ hV M' hM hR3 spaceBound_one
  obtain ⟨c₀, hc₀⟩ := case2_P21 L ι u s t hind γ hγs V₂ hV hV₂ M' hM hRPQ h2
  exact case2_compression L hA hcrk ι hι π u s t hQf' γ hγ V₂ hV c₀ hc₀

end Case2

/-! ### Proposition 3.3 -/

omit [DecidableEq m] in
theorem prop33_case1' {r : ℕ} (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) (hr : r = 5)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hQ : Alt3Type (L.map blkQ))
    (hR : Alt3Type (L.map blkR)) : False := by
  subst hr; exact prop33_case1 L hA hcrk hQ hR

omit [DecidableEq m] in
theorem prop33_case2' {r : ℕ} (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) (hr : r = 5)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hQ : Alt3Type (L.map blkQ))
    (hR3 : 3 ≤ ncrk (L.map blkR)) : ncrk L ≤ 6 := by
  subst hr; exact prop33_case2 L hA hcrk hQ hR3

/-- **Proposition 3.3** over an infinite field, from the classification of matrix spaces of commutative
rank at most 2 (`Alt3Classification K`): every matrix space with `crk = 5` has `ncrk ≤ 7`. -/
theorem ncrkBound_five (hcl : Alt3Classification K) : NcrkBound K 5 7 := by
  intro p q _ _ _ _ X hX
  by_contra hcon
  obtain ⟨a, b, L, hA, hcrk, hncrk, -⟩ := exists_normal_form X
  have hn8 : 8 ≤ ncrk L := by rw [hncrk]; omega
  have hsum := crk_blkQ_add_crk_blkR_le L hA hcrk
  have hnQ := ncrk_le_add_ncrk_blkQ L hA hcrk
  have hnR := ncrk_le_add_ncrk_blkR L hA hcrk
  have hoQ := spaceBound_one _ _ (L.map blkQ)
  have hoR := spaceBound_one _ _ (L.map blkR)
  have hzQ := ncrk_eq_zero_of_crk_eq_zero (L.map blkQ)
  have hzR := ncrk_eq_zero_of_crk_eq_zero (L.map blkR)
  have hQ2 : 2 ≤ crk (L.map blkQ) := by
    rcases Nat.lt_or_ge (crk (L.map blkQ)) 1 with h | h
    · have := hzQ (by omega); omega
    · rcases Nat.lt_or_ge (crk (L.map blkQ)) 2 with h' | h'
      · have := hoQ h; omega
      · exact h'
  have hR2 : 2 ≤ crk (L.map blkR) := by
    rcases Nat.lt_or_ge (crk (L.map blkR)) 1 with h | h
    · have := hzR (by omega); omega
    · rcases Nat.lt_or_ge (crk (L.map blkR)) 2 with h' | h'
      · have := hoR h; omega
      · exact h'
  have hoQ' := hoQ (by omega)
  have hoR' := hoR (by omega)
  rcases Nat.lt_or_ge (crk (L.map blkQ)) 3 with hQ3 | hQ3
  · -- `crk Q = 2`, so `ncrk Q = 3` and `Q` is of type `Alt₃`
    have hQt := hcl _ _ (L.map blkQ) (by omega) (by omega)
    rcases Nat.lt_or_ge (crk (L.map blkR)) 3 with hR3 | hR3
    · exact prop33_case1' L hX hA hcrk hQt (hcl _ _ (L.map blkR) (by omega) (by omega))
    · have := prop33_case2' L hX hA hcrk hQt (by omega)
      omega
  · -- `crk Q = 3`, `crk R = 2`: transpose
    have hT := map_blkQ_transpose L
    have hT' := map_blkR_transpose L
    have hRt : Alt3Type (((L.map (tr _ _)).map blkQ)) := by
      rw [hT]
      exact hcl _ _ _ (by rw [crk_map_tr]; omega) (by rw [ncrk_map_tr]; omega)
    have hAt : Matrix.fromBlocks 1 0 0 0 ∈ L.map (tr _ _) := ⟨_, hA, fromBlocks_one_tr⟩
    have := prop33_case2' (L.map (tr _ _)) hX hAt (by rw [crk_map_tr, hcrk]) hRt
      (by rw [hT', ncrk_map_tr]; omega)
    rw [ncrk_map_tr] at this
    omega

/-- **Theorem 1.2 (1) for matrix spaces over an infinite field**, with the base case `r = 5` derived from
the classification of spaces of commutative rank at most 2. -/
theorem ncrk_le_H12_alt3 (hcl : Alt3Classification K) (h4 : NcrkBound K 4 6) (h8 : NcrkBound K 8 13)
    (h12 : NcrkBound K 12 21) : ∀ r, NcrkBound K r (H12 r) :=
  ncrk_le_H12_of blockStep h4 (ncrkBound_five hcl) h8 h12

/-- **Theorem 1.2 (2) for matrix spaces over an infinite field**, with the base case `r = 5` derived from
the classification of spaces of commutative rank at most 2. -/
theorem ncrk_log_bound_alt3 (hcl : Alt3Classification K) (h4 : NcrkBound K 4 6)
    (h8 : NcrkBound K 8 13) (h12 : NcrkBound K 12 21) {p q : Type} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K)) (hX : 1 ≤ crk X) :
    ncrk X + (Nat.log 2 (crk X) / 3 + 1 + if 7 ≤ crk X then 1 else 0) ≤ 2 * crk X :=
  ncrk_log_bound_all h4 (ncrkBound_five hcl) h8 h12 X hX

end PaperIII

end
