import Bridge.Iface
import MLNC.PrReduce
import MLNC.PrConvAux

/-!
# Bridge: `M(r)` of the MLNC library is at most `M(r)` of Paper IV

For an `ℳ_1`-matrix `L = ∑_j x_{1,j} A_j` over a field `K` and an extension `E ⊇ K`, let
`L_E = span_E {A_j} ⊆ Mat(E)`.

* `ncrk_span_eq`: the compressions of the spanning set `{A_j}` are exactly those of its span, so
  `TensorRanksII.ncrk L_E = ncrkOver E {A_j}`.
* `crk_span_eq`: the members of `L_E` are the evaluations `L(p)` of the base change of `L` at points `p` over `E`
  (`mem_span_iff`); for infinite `E` their maximal rank is the commutative rank of the base change (`exists_point`,
  `rank_evalAt_le`), which equals `CR(L)` (`commRank_bc`: the generic matrices are related by the injective map
  `K[x] → E(x)`).

With `E = K̄`, every value `ncrk_{K̄}(L)`, `CR(L) = r`, of the MLNC set is the value `ncrk(L_{K̄})`, `crk(L_{K̄}) = r`,
of the Paper IV set, which is bounded by `2r`; hence `mmax_le`.
-/

namespace MLNCBridge

open Matrix MLNC

section Span

variable {K E : Type} [Field K] [Field E] [Algebra K E] {c b : ℕ} {ι : Type}

/-- Compressions of a set of matrices over `K` are exactly the compressions of the `E`-span of its image. -/
theorem isCompression_span_iff (A : ι → Matrix (Fin c) (Fin b) K) (U : Submodule E (Fin b → E))
    (V : Submodule E (Fin c → E)) :
    TensorRanksII.IsCompression (Submodule.span E (Set.range fun j => (A j).map (algebraMap K E))) U V ↔
      ∀ B ∈ Set.range A, ∀ u ∈ U, (B.map (algebraMap K E)) *ᵥ u ∈ V := by
  constructor
  · rintro h _ ⟨j, rfl⟩ u hu
    exact h _ (Submodule.subset_span ⟨j, rfl⟩) u hu
  · intro h B hB u hu
    induction hB using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact h _ ⟨j, rfl⟩ u hu
    | zero =>
      rw [Matrix.zero_mulVec]
      exact V.zero_mem
    | add x y _ _ hx hy =>
      rw [Matrix.add_mulVec]
      exact V.add_mem hx hy
    | smul a x _ hx =>
      rw [Matrix.smul_mulVec]
      exact V.smul_mem a hx

/-- **`ncrk` of the span is the minimal compression size of the spanning set.** -/
theorem ncrk_span_eq (A : ι → Matrix (Fin c) (Fin b) K) :
    TensorRanksII.ncrk (Submodule.span E (Set.range fun j => (A j).map (algebraMap K E))) =
      ncrkOver E (Set.range A) := by
  unfold TensorRanksII.ncrk ncrkOver
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, isCompression_span_iff, Fintype.card_fin]
  constructor
  · rintro ⟨U, V, h, hs⟩
    exact ⟨U, V, h, hs.symm⟩
  · rintro ⟨U, V, h, hs⟩
    exact ⟨U, V, h, hs.symm⟩

end Span

section BaseChange

variable {K : Type} [Field K] (E : Type) [Field E] [Algebra K E] {d : ℕ} {n : Fin d → ℕ}

/-- The base change of an `ℳ_d`-matrix along `K → E`. -/
def bc {α β : Type} (M : MdMatrix K n α β) : MdMatrix E n α β := fun a b' j => algebraMap K E (M a b' j)

/-- **The commutative rank is invariant under field extension.** -/
theorem commRank_bc {α β : Type} [Fintype α] [Fintype β] (M : MdMatrix K n α β) :
    commRank (bc E M) = commRank M := by
  let φ : MvPolynomial ((i : Fin d) × Fin (n i)) K →+* FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) E) :=
    (algebraMap _ _).comp (MvPolynomial.map (algebraMap K E))
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective _ _).comp (MvPolynomial.map_injective _ (algebraMap K E).injective)
  have h1 : generic (bc E M) = (PrUb.mpoly M).map φ := by
    ext a b'
    simp [generic, PrUb.mpoly, bc, φ]
  have h2 : commRank M = ((PrUb.mpoly M).map (algebraMap _ (FractionRing _))).rank := rfl
  show (generic (bc E M)).rank = _
  rw [h1, h2]
  exact PrUb.rank_map_injective φ hφ _

end BaseChange

section OneMode

variable {K E : Type} [Field K] [Field E] [Algebra K E] {c b : ℕ}

/-- The monomials of an `ℳ_1`-matrix: `Fin (n 0) ≃ ∏_{i : Fin 1} Fin (n i)`. -/
def idx1 (n : Fin 1 → ℕ) : Fin (n 0) ≃ ((i : Fin 1) → Fin (n i)) where
  toFun k := fun i => Fin.cases k (fun k' => k'.elim0) i
  invFun j := j 0
  left_inv _ := rfl
  right_inv j := by
    funext i
    fin_cases i
    rfl

/-- `∑_j p_j A_j` is the evaluation of the base change at `p`. -/
theorem sum_coeffMats_eq {n : Fin 1 → ℕ} (M : MdMatrix K n (Fin c) (Fin b)) (p : (i : Fin 1) → Fin (n i) → E) :
    ∑ k, p 0 k • (coeffMats M k).map (algebraMap K E) = evalAt (bc E M) p := by
  ext a b'
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, evalAt, bc, Fin.prod_univ_one]
  exact Fintype.sum_equiv (idx1 n) _ _ fun k => mul_comm _ _

/-- The members of `span_E {A_j}` are the evaluations of the base change. -/
theorem mem_span_iff {n : Fin 1 → ℕ} (M : MdMatrix K n (Fin c) (Fin b)) (B : Matrix (Fin c) (Fin b) E) :
    B ∈ Submodule.span E (Set.range fun k => (coeffMats M k).map (algebraMap K E)) ↔
      ∃ p : (i : Fin 1) → Fin (n i) → E, evalAt (bc E M) p = B := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun i => Fin.cases x (fun k => k.elim0) i, (sum_coeffMats_eq M _).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p 0, sum_coeffMats_eq M p⟩

/-- **`crk` of the span over an infinite extension is the commutative rank.** -/
theorem crk_span_eq [Infinite E] {n : Fin 1 → ℕ} (M : MdMatrix K n (Fin c) (Fin b)) :
    TensorRanksII.crk (Submodule.span E (Set.range fun k => (coeffMats M k).map (algebraMap K E))) =
      commRank M := by
  rw [← commRank_bc E M]
  apply le_antisymm
  · refine csSup_le' ?_
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨p, rfl⟩ := (mem_span_iff M B).mp hB
    exact PrUb.rank_evalAt_le _ p
  · obtain ⟨p, hp⟩ := PrUb.exists_point (bc E M) (Or.inl inferInstance)
    rw [← hp]
    exact TensorRanksII.rank_le_crk ((mem_span_iff M _).mpr ⟨p, rfl⟩)

end OneMode

/-- **`M(r)` of the MLNC library is at most `M(r)` of Paper IV** (`stmt_mmax_le`). -/
theorem mmax_le : stmt_mmax_le := by
  intro r
  have hbdd : BddAbove {s | ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (m n : Type) (_ : Fintype m)
      (_ : Fintype n) (L : Submodule K (Matrix m n K)),
      TensorRanksII.crk L = r ∧ TensorRanksII.ncrk L = s} := by
    refine ⟨2 * r, ?_⟩
    rintro _ ⟨K, _, _, m, n, _, _, L, hc, rfl⟩
    have h := TensorRanksII.ncrk_le_two_mul_sub_popcount L
    rw [hc] at h
    omega
  refine csSup_le' ?_
  rintro _ ⟨K, _, n, c, b, L, hc, rfl⟩
  exact le_csSup hbdd ⟨AlgebraicClosure K, inferInstance, inferInstance, Fin c, Fin b, inferInstance, inferInstance,
    Submodule.span (AlgebraicClosure K) (Set.range fun k => (coeffMats L k).map (algebraMap K (AlgebraicClosure K))),
    (crk_span_eq L).trans hc, ncrk_span_eq _⟩

end MLNCBridge
