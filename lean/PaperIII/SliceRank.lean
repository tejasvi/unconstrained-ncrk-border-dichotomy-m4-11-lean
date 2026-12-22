module

public import PaperIII.AnyField

/-!
# Paper III, Theorem 1.2 (4): order-3 slice rank over every field

For an order-3 tensor `T ∈ F^{a × b × c}` over any field `F`:

* `slice T i` — the slice `T_{i,·,·}`, a `b × c` matrix; `pencil T` — the matrix space `{M(x)}` spanned by
  the slices, where `M(x) = ∑ᵢ xᵢ T_{i,·,·}`.
* `IsSlice S` — `S` is a rank-1 slice along one of the three modes (`u ⊗ M`); `sliceRank T` — the least number
  of rank-1 slices summing to `T`. `sliceRank_spec` shows that the least number is attained and
  `sliceRank_le_card` that no decomposition is shorter.
* `genRank K T` — `max_{x ∈ K^a} rank M(x)`; at `K = F̄` this is the `r` of Theorem 1.2 (4).
  `genRank_eq_crk`: it is the commutative rank of the base change of `pencil T`.
* `sliceRank_le_ncrk` — `SR_F(T) ≤ ncrk_F(M)`: a compression of the pencil over `F` of size `p + q` covers
  `T` by `p + q` slices.
* `sliceRank_le_H12`, `sliceRank_le_two_mul_sub_three`, `sliceRank_log_bound`, `sliceRank_superlog`,
  `sliceRank_superlog_tower`, `sliceRank_logstar` — Theorem 1.2 (4) and the bounds of Theorem 1.2 (3) for
  slice rank, over every field `F`.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

section Defs

variable {F : Type*} [Field F] {a b c : Type} [Fintype a] [Fintype b] [Fintype c]

/-- The slice `T_{i,·,·}` of an order-3 tensor, as a `b × c` matrix. -/
def slice (T : a → b → c → F) (i : a) : Matrix b c F := fun j k => T i j k

/-- The matrix space spanned by the slices: the values `M(x) = ∑ᵢ xᵢ T_{i,·,·}` of the slice pencil. -/
noncomputable def pencil (T : a → b → c → F) : Submodule F (Matrix b c F) :=
  Submodule.span F (Set.range (slice T))

/-- A rank-1 slice: a tensor of the form `u ⊗ M` along one of the three modes. -/
def IsSlice (S : a → b → c → F) : Prop :=
  (∃ (u : a → F) (M : b → c → F), ∀ i j k, S i j k = u i * M j k) ∨
  (∃ (u : b → F) (M : a → c → F), ∀ i j k, S i j k = u j * M i k) ∨
  (∃ (u : c → F) (M : a → b → F), ∀ i j k, S i j k = u k * M i j)

/-- The slice rank `SR_F(T)`: the least number of rank-1 slices whose sum is `T`. -/
noncomputable def sliceRank (T : a → b → c → F) : ℕ :=
  sInf {s | ∃ f : Fin s → a → b → c → F, (∀ t, IsSlice (f t)) ∧ ∑ t, f t = T}

/-- `max_{x ∈ K^a} rank M(x)` for the slice pencil `M(x) = ∑ᵢ xᵢ T_{i,·,·}` over an extension `K`. -/
noncomputable def genRank (K : Type*) [Field K] [Algebra F K] (T : a → b → c → F) : ℕ :=
  sSup (Set.range fun x : a → K => (∑ i, x i • (slice T i).map (algebraMap F K)).rank)

omit [Fintype a] [Fintype b] [Fintype c] in
/-- No decomposition into rank-1 slices is shorter than `sliceRank T`. -/
theorem sliceRank_le_card {ι : Type*} [Fintype ι] (T : a → b → c → F) (f : ι → a → b → c → F)
    (hf : ∀ t, IsSlice (f t)) (hT : ∑ t, f t = T) : sliceRank T ≤ Fintype.card ι := by
  classical
  let e := Fintype.equivFin ι
  refine Nat.sInf_le ⟨fun s => f (e.symm s), fun s => hf _, ?_⟩
  rw [← hT]
  exact Fintype.sum_equiv e.symm (fun s => f (e.symm s)) f (fun _ => rfl)

omit [Fintype b] [Fintype c] in
/-- `sliceRank T` is attained by a decomposition into rank-1 slices. -/
theorem sliceRank_spec (T : a → b → c → F) :
    ∃ f : Fin (sliceRank T) → a → b → c → F, (∀ t, IsSlice (f t)) ∧ ∑ t, f t = T := by
  classical
  let e := Fintype.equivFin a
  obtain ⟨f, hf, hT⟩ := Nat.sInf_mem (s := {s | ∃ f : Fin s → a → b → c → F, (∀ t, IsSlice (f t)) ∧
      ∑ t, f t = T}) ⟨Fintype.card a, fun t i j k => (if i = e.symm t then 1 else 0) * T (e.symm t) j k,
      fun t => Or.inl ⟨_, _, fun i j k => rfl⟩, by
        funext i j k
        simp only [Finset.sum_apply]
        rw [Fintype.sum_equiv e.symm _ (fun i' => (if i = i' then 1 else 0) * T i' j k) (fun _ => rfl)]
        simp⟩
  exact ⟨f, hf, hT⟩

end Defs

section Bound

variable {F : Type*} [Field F] {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq c]

omit [Fintype a] in
/-- **`SR_F(T) ≤ ncrk_F(M)`:** a compression of the slice pencil over `F` of size `p + q` covers `T` by
`p + q` rank-1 slices. -/
theorem sliceRank_le_ncrk (T : a → b → c → F) : sliceRank T ≤ ncrk (pencil T) := by
  classical
  -- a minimal compression `(U, Y)` of the pencil
  obtain ⟨U, Y, hc, hsize⟩ := Nat.sInf_mem (s := {k | ∃ U Y, IsCompression (pencil T) U Y ∧
      finrank F Y + (Fintype.card c - finrank F U) = k}) ⟨_, ⊤, ⊤, fun _ _ _ _ => trivial, rfl⟩
  -- a complement `U'` of `U`, of dimension `codim U`
  obtain ⟨U', hUU'⟩ := Submodule.exists_isCompl U
  have hdim : finrank F U + finrank F U' = Fintype.card c := by
    rw [Submodule.finrank_add_eq_of_isCompl hUU', Module.finrank_fintype_fun_eq_card]
  -- `e_k = α_k + β_k` with `α_k ∈ U`, `β_k ∈ U'`
  have hdec : ∀ k : c, ∃ x ∈ U, ∃ y ∈ U', x + y = Pi.single k 1 := fun k => by
    have : Pi.single k (1 : F) ∈ U ⊔ U' := by rw [hUU'.sup_eq_top]; exact Submodule.mem_top
    exact Submodule.mem_sup.mp this
  choose α hα β hβ hαβ using hdec
  let bY := Module.finBasis F Y
  let bV := Module.finBasis F U'
  have hTL : ∀ i, slice T i ∈ pencil T := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hAY : ∀ i k, slice T i *ᵥ α k ∈ Y := fun i k => hc _ (hTL i) _ (hα k)
  -- the coefficients of `T_i α_k` in the basis of `Y` and of `β_k` in the basis of `U'`
  let γ : Fin (finrank F Y) → a → c → F := fun s i k => bY.repr ⟨_, hAY i k⟩ s
  let δ : Fin (finrank F U') → c → F := fun l k => bV.repr ⟨β k, hβ k⟩ l
  -- `p` slices along the second mode and `q` along the third
  let f : Fin (finrank F Y) ⊕ Fin (finrank F U') → a → b → c → F := Sum.elim
    (fun s i j k => (bY s : b → F) j * γ s i k)
    (fun l i j k => δ l k * (slice T i *ᵥ (bV l : c → F)) j)
  have hf : ∀ t, IsSlice (f t) := by
    rintro (s | l)
    · exact Or.inr (Or.inl ⟨_, fun i k => γ s i k, fun i j k => rfl⟩)
    · exact Or.inr (Or.inr ⟨fun k => δ l k, fun i j => (slice T i *ᵥ (bV l : c → F)) j,
        fun i j k => rfl⟩)
  have hT : ∑ t, f t = T := by
    funext i j k
    rw [Fintype.sum_sum_type]
    simp only [Finset.sum_apply, Pi.add_apply, f, Sum.elim_inl, Sum.elim_inr]
    have h1 : T i j k = (slice T i *ᵥ α k) j + (slice T i *ᵥ β k) j := by
      have h := congrArg (fun v => (slice T i *ᵥ v) j) (hαβ k)
      simp only [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single_one] at h
      exact h.symm
    have h2 : slice T i *ᵥ α k = ∑ s, γ s i k • (bY s : b → F) := by
      have := congrArg Subtype.val (bY.sum_repr ⟨_, hAY i k⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have h3 : β k = ∑ l, δ l k • (bV l : c → F) := by
      have := congrArg Subtype.val (bV.sum_repr ⟨β k, hβ k⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [h1, h2, h3, Matrix.mulVec_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h := sliceRank_le_card T f hf hT
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  have hns : ncrk (pencil T) = finrank F Y + (Fintype.card c - finrank F U) := hsize.symm
  omega

omit [Fintype b] [DecidableEq c] in
/-- `genRank K T` is the commutative rank of the base change of the slice pencil to `K`. -/
theorem genRank_eq_crk (K : Type*) [Field K] [Algebra F K] (T : a → b → c → F) :
    genRank K T = crk (bc K (pencil T)) := by
  have hbc : bc K (pencil T) =
      Submodule.span K (Set.range fun i => (slice T i).map (algebraMap F K)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨A, hA, rfl⟩
      refine Submodule.span_induction
        (p := fun A _ => A.map (algebraMap F K) ∈
          Submodule.span K (Set.range fun i => (slice T i).map (algebraMap F K))) ?_ ?_ ?_ ?_ hA
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩
      · rw [Matrix.map_zero _ (map_zero _)]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [Matrix.map_add _ (map_add _)]; exact Submodule.add_mem _ hx hy
      · intro r x _ hx
        have : (r • x).map (algebraMap F K) = algebraMap F K r • x.map (algebraMap F K) := by
          ext p q; simp
        rw [this]; exact Submodule.smul_mem _ _ hx
    · rintro _ ⟨i, rfl⟩
      exact map_mem_bc K (Submodule.subset_span ⟨i, rfl⟩)
  have hset : ((bc K (pencil T) : Submodule K (Matrix b c K)) : Set (Matrix b c K)) =
      Set.range fun x : a → K => ∑ i, x i • (slice T i).map (algebraMap F K) := by
    ext A
    rw [SetLike.mem_coe, hbc, Submodule.mem_span_range_iff_exists_fun]
    rfl
  unfold genRank crk
  rw [hset, ← Set.range_comp]
  rfl

end Bound

section Main

variable (F : Type*) [Field F] {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq b]
  [DecidableEq c]

/-- **Theorem 1.2 (4), `H₁₂` bound:** for every field `F` and every order-3 tensor `T` over `F`,
`SR_F(T) ≤ H₁₂(r)` with `r = max_{x ∈ F̄^a} rank M(x)`. -/
theorem sliceRank_le_H12 (T : a → b → c → F) :
    sliceRank T ≤ H12 (genRank (AlgebraicClosure F) T) := by
  rw [genRank_eq_crk]
  exact (sliceRank_le_ncrk T).trans (ncrk_le_H12_anyField F (pencil T))

/-- **Theorem 1.2 (4), `r ≥ 7`:** `SR_F(T) ≤ 2r − 3`. -/
theorem sliceRank_le_two_mul_sub_three (T : a → b → c → F) (hr : 7 ≤ genRank (AlgebraicClosure F) T) :
    sliceRank T + 3 ≤ 2 * genRank (AlgebraicClosure F) T := by
  rw [genRank_eq_crk] at hr ⊢
  have h1 := sliceRank_le_ncrk T
  have h2 := ncrk_le_two_mul_sub_three_anyField F (pencil T) hr
  omega

/-- **Theorem 1.2 (4), logarithmic bound:** for `r ≥ 1`, `SR_F(T) ≤ 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7}`. -/
theorem sliceRank_log_bound (T : a → b → c → F) (hr : 1 ≤ genRank (AlgebraicClosure F) T) :
    sliceRank T + (Nat.log 2 (genRank (AlgebraicClosure F) T) / 3 + 1 +
      if 7 ≤ genRank (AlgebraicClosure F) T then 1 else 0) ≤ 2 * genRank (AlgebraicClosure F) T := by
  rw [genRank_eq_crk] at hr ⊢
  have h1 := sliceRank_le_ncrk T
  have h2 := ncrk_log_bound_anyField F (pencil T) hr
  omega

/-- **Theorem 1.2 (4), super-logarithmic bound:** `SR_F(T) ≤ 2r − c_κ ∏_{j=1}^{κ} log₂^{(j)} r` for
`r ≥ R_κ`. -/
theorem sliceRank_superlog (κ : ℕ) (hκ : 1 ≤ κ) (T : a → b → c → F)
    (hr : Rseq κ ≤ genRank (AlgebraicClosure F) T) :
    cK κ * ∏ j ∈ Finset.range κ, ilog (j + 1) (genRank (AlgebraicClosure F) T : ℝ) ≤
      ((2 * genRank (AlgebraicClosure F) T - sliceRank T : ℕ) : ℝ) := by
  rw [genRank_eq_crk] at hr ⊢
  have h1 := sliceRank_le_ncrk T
  have h2 := ncrk_superlog_anyField F κ hκ (pencil T) hr
  have h3 : ((2 * crk (bc (AlgebraicClosure F) (pencil T)) - ncrk (pencil T) : ℕ) : ℝ) ≤
      ((2 * crk (bc (AlgebraicClosure F) (pencil T)) - sliceRank T : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left h1 _
  linarith

/-- **Theorem 1.2 (4), super-logarithmic bound for every `r ≥ T_{κ+4}`.** -/
theorem sliceRank_superlog_tower (κ : ℕ) (hκ : 1 ≤ κ) (T : a → b → c → F)
    (hr : tower (κ + 4) ≤ genRank (AlgebraicClosure F) T) :
    cK κ * ∏ j ∈ Finset.range κ, ilog (j + 1) (genRank (AlgebraicClosure F) T : ℝ) ≤
      ((2 * genRank (AlgebraicClosure F) T - sliceRank T : ℕ) : ℝ) :=
  sliceRank_superlog F κ hκ T (by have := Rseq_add_le_tower κ hκ; omega)

/-- **Theorem 1.2 (4), the `log*` form**, for `r > T₅`. -/
theorem sliceRank_logstar (T : a → b → c → F) (hr : tower 5 < genRank (AlgebraicClosure F) T) :
    6 ≤ logstar (genRank (AlgebraicClosure F) T) ∧
    (1 / 3 / 48 ^ (logstar (genRank (AlgebraicClosure F) T) - 6) : ℝ) *
        ∏ j ∈ Finset.range (logstar (genRank (AlgebraicClosure F) T) - 5),
          ilog (j + 1) (genRank (AlgebraicClosure F) T : ℝ) ≤
      ((2 * genRank (AlgebraicClosure F) T - sliceRank T : ℕ) : ℝ) ∧
    ∀ j, 1 ≤ j → j ≤ logstar (genRank (AlgebraicClosure F) T) - 5 →
      (1365 : ℝ) < ilog j (genRank (AlgebraicClosure F) T : ℝ) / 48 := by
  rw [genRank_eq_crk] at hr ⊢
  obtain ⟨h1, h2, h3⟩ := ncrk_logstar_anyField F (pencil T) hr
  refine ⟨h1, h2.trans ?_, h3⟩
  exact_mod_cast Nat.sub_le_sub_left (sliceRank_le_ncrk T) _

end Main

end PaperIII

end
