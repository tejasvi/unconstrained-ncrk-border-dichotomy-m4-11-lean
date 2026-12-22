/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.Exact1213
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Paper VII: formal statements

The claims of Paper VII as `Prop`s over a field `K`. `crk` and `ncrk` are the TensorRanksII definitions: `crk` is
the maximum rank over the members of the space, and `ncrk` is the minimal compression size. `Mmax` and `deltaM`
(`PaperIV.Thm13PR`) are Paper III's `M(r)`, a supremum over algebraically closed fields `K : Type`, and `δ_M(r)`.

* `LaurentRank K` (**Lemma 2.1**): for `S = S₀ + X S₁ + O(X²)` with entries in `K⟦X⟧` (`X` plays the role of
  `t⁻¹`), and `σ` the rank of `S` over `K⸨X⸩`: `rank S₀ ≤ σ`, and the map `ker S₀ → K^{m₁}/im S₀` induced by `S₁`
  has rank `≤ σ − rank S₀`.
* `MasterSchur K` (**Proposition 2.2**), stated in the paper's adapted bases:
  - rows `(C_unc ⊕ (C₁ ⊕ C₂)) ⊕ (R_cov ⊕ R_unc)` and columns `(C_unc ⊕ (C₁ ⊕ C₂)) ⊕ (J₁' ⊕ J₂')`, where
    `C_cov = C₁ ⊕ C₂`, `k = |C_unc| + |C_cov|`, `b = |C_cov|`, `a = |R_cov|`, `p_c = |C₁|`, `q_c = |J₁'|` and
    `n_QQ = |J₁'| + |J₂'|`;
  - `diag(I_k, 0) ∈ Q₀`, `crk Q₀ = k ≥ 1`, `ncrk Q₀ = q₀ = k + n_QQ` with `q₀ > k` (that is, `n_QQ ≥ 1`), and
    `(0, q₀)` is the unique minimal compression;
  - `(a, b)` is a minimal compression of `R_Q` (rows `R_unc` vanish on columns `C_unc`), and `(p_c, q_c)` is a
    minimal compression of `Q_c` (rows `C₂` vanish on columns `J₂'`).

  The Schur-complement rank `σ` is defined through the identity `crk Q₀,₁₂ = (k − b) + σ` of Proposition 2.2(1):
  `σ := crk Q₀,₁₂ − |C_unc|`, together with the conclusion `|C_unc| ≤ crk Q₀,₁₂`. The Schur complement over
  `F̄(t, x)` itself is not formalized. In (2), the bound `k + p_c + M(arg)` is stated in the sharper form
  `k + p_c + ncrk B̂'` with `crk B̂' ≤ arg`.
* `PolyDefect` (**Theorem 1.1(1)**): for every `0 < α < log₂(6/5)` there is `c > 0`, the same for every infinite
  field `K : Type`, such that every `L` with `crk L ≥ 1` has `ncrk L ≤ 2 crk L − c crk(L)^α`.
* `DefectBound K c α`: `ncrk L ≤ 2 crk L − c crk(L)^α` whenever `crk L ≥ 1`. Theorem 1.1(2) is
  `DefectBound K (3/4) (1/4)` and `DefectBound K (4/5) (1/5)`; its "moreover" clause is
  `DefectBound K (4/5) (13/50)` (stated in this docstring only, not proved).
* `MmaxDefect c α` and `MmaxPolyDefect` (**Theorem 1.1(1)**, **(2)** through `MmaxDefect`, and the `δ_M` claim of
  **(3)**, for Paper III's `M(r)`). `MmaxPolyDefect` includes `δ_M(r) ≥ c r^α` for `r ≥ 2` with the same constant.
  `DeltaQuarter` is `δ_M(r) ≥ (3/4) r^{1/4}` for `r ≥ 2`.
* `LogBound K` (**Theorem 1.2(1)**): `crk L ≥ 16 → ncrk L ≤ 2 crk L − ⌊log₂ crk L⌋`. It is proved with no named
  hypothesis (`logBound`, `LogMain.lean`), from the small-rank table of `SmallRanks.lean`.
* `SmallBounds K` and `Pow2Bound K` (**Theorem 1.2(2)**), proved with no named premise (`smallBounds`,
  `Thm12TwoSmall.lean`; `pow2Bound`, `Thm12TwoPow.lean`). `MmaxLogBound`, `MmaxSmallBounds` and `MmaxPow2Bound` are
  the forms of Theorem 1.2 for Paper III's `M(r)`.
* `PRQuarter F n a b` (**Theorem 1.1(3), partition-rank bounds**, finite-field case): for an `𝓜_d`-matrix with
  `r = CR(M) ≥ 2` and `MRk_F(M) = r`, `PR_F(M) ≤ 4r − (3/4) r^{1/4}` (`d = 2`) and `PR_F(M) ≤ 2^d r − (3/4) d r^{1/4}`
  (`d ≥ 3`). It is proved as `prQuarter` (`PRBound.lean`) from the named hypothesis `PaperIII_Thm13` (Paper III,
  Theorem 1.3(1)–(2), defined in the vendored `PaperIV.Thm13PR`) together with `Base5` and `Base8`;
  `prQuarter_final` (`Final.lean`) discharges `Base5` and `Base8` with `base5`, `base8`, leaving `PaperIII_Thm13` as
  its only named hypothesis, and `prQuarter_holds` proves `PRQuarter` with no named hypothesis for `F, a, b : Type`.
* `Base8 K`: `crk L = 8 → ncrk L ≤ 13` (Paper III, Proposition 3.5, an entry of Theorem 1.2(1)). `Base5 K`
  (`M(5) ≤ 7`, Paper III,
  Proposition 3.3) is defined in the vendored `PaperVI` modules. Both are proved over every infinite field in
  `PaperIIIBase.lean` (`base5`, `base8`), from the vendored Paper III record.

Proved with no named hypothesis (over every infinite field `K : Type`, or for `M(r)`): `LaurentRank` (every field),
`MasterSchur`, `PolyDefect`, `MmaxPolyDefect`, `DefectBound K (3/4) (1/4)` and `DefectBound K (4/5) (1/5)`, their
`MmaxDefect` forms, `DeltaQuarter`, `LogBound`, `MmaxLogBound`, `SmallBounds`, `Pow2Bound`, `MmaxSmallBounds` and
`MmaxPow2Bound`. `PRQuarter` is proved from `PaperIII_Thm13`, and with no named hypothesis for `F, a, b : Type`
(`prQuarter_holds`, `Final.lean`).

The forms of Theorems 1.1 and 1.2 over every field `F` (with `r` the commutative rank over `F̄`) and for slice rank
are stated in `StatementsField.lean` and proved in `EveryField.lean`. Not stated (not formalized): the partition-rank
bounds of Theorem 1.1(3) for infinite `F` (only the finite-field case, `PRQuarter`, is stated and proved).

Field caveat: the `Prop`s about matrix spaces over `K` are defined for every field. They match the paper only for
infinite `K`, because for finite `K` the TensorRanksII `crk` is a maximum over `K`-points rather than the generic
rank. `LaurentRank K` matches Lemma 2.1 over every field, and the `Mmax…` and `DeltaQuarter` `Prop`s do not depend
on a field.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

variable {K : Type*} [Field K]

/-- The block of a matrix on the rows `f` and columns `g`, as a linear map. -/
def subLin {ι κ ι' κ' : Type*} (f : ι' → ι) (g : κ' → κ) : Matrix ι κ K →ₗ[K] Matrix ι' κ' K where
  toFun X := X.submatrix f g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `M(8) ≤ 13` over `K` (Paper III, Proposition 3.5, an entry of Theorem 1.2(1)); proved over every infinite field
as `base8`. -/
def Base8 (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)), crk L = 8 → ncrk L ≤ 13

/-! ## Lemma 2.1 -/

/-- **Lemma 2.1** (Laurent-series rank lemma) over `K`, with `X = t⁻¹`: `S₀ = S mod X`, `S₁` the coefficient of `X`,
and `σ` the rank of `S` over the Laurent series field `K⸨X⸩`. -/
def LaurentRank (K : Type*) [Field K] : Prop :=
  ∀ (m₁ m₂ : Type) [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (S : Matrix m₁ m₂ (PowerSeries K)),
    (S.map (PowerSeries.constantCoeff (R := K))).rank ≤ (S.map (HahnSeries.ofPowerSeries ℤ K)).rank ∧
    finrank K (LinearMap.range
        ((LinearMap.range (S.map (PowerSeries.constantCoeff (R := K))).mulVecLin).mkQ ∘ₗ
          (S.map (PowerSeries.coeff (R := K) 1)).mulVecLin ∘ₗ
          (LinearMap.ker (S.map (PowerSeries.constantCoeff (R := K))).mulVecLin).subtype)) ≤
      (S.map (HahnSeries.ofPowerSeries ℤ K)).rank - (S.map (PowerSeries.constantCoeff (R := K))).rank

/-! ## Proposition 2.2 -/

section Master

variable {Cu C1 C2 Rc Ru J1 J2 : Type}

/-- `R_Q`: rows `R_cov ⊕ R_unc`, columns `C_unc ⊕ C_cov`. -/
abbrev blkRQ : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru)) ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) K →ₗ[K]
    Matrix (Rc ⊕ Ru) (Cu ⊕ (C1 ⊕ C2)) K :=
  subLin Sum.inr Sum.inl

/-- `Q_Q`: rows `C_unc ⊕ C_cov`, columns `J₁' ⊕ J₂'`. -/
abbrev blkQQ : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru)) ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) K →ₗ[K]
    Matrix (Cu ⊕ (C1 ⊕ C2)) (J1 ⊕ J2) K :=
  subLin Sum.inl Sum.inr

/-- `Q₀,₁₂`: rows `(C_unc ⊕ C_cov) ⊕ R_cov`, columns `C_unc ⊕ (J₁' ⊕ J₂')` (covered rows × uncovered columns of
the `(k + a, b)`-compression). -/
abbrev blkQ012 : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru)) ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) K →ₗ[K]
    Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ Rc) (Cu ⊕ (J1 ⊕ J2)) K :=
  subLin (Sum.map id Sum.inl) (Sum.elim (fun j => Sum.inl (Sum.inl j)) Sum.inr)

/-- `Q_c`: rows `C_cov = C₁ ⊕ C₂`, columns `J₁' ⊕ J₂'`. -/
abbrev blkQc : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru)) ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) K →ₗ[K]
    Matrix (C1 ⊕ C2) (J1 ⊕ J2) K :=
  subLin (fun i => Sum.inl (Sum.inr i)) Sum.inr

/-- `Q_c,₁₂`: rows `C₁`, columns `J₂'`. -/
abbrev blkQc12 : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru)) ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) K →ₗ[K]
    Matrix C1 J2 K :=
  subLin (fun i => Sum.inl (Sum.inr (Sum.inl i))) (fun j => Sum.inr (Sum.inr j))

/-- `Q_c,₂₁`: rows `C₂`, columns `J₁'`. -/
abbrev blkQc21 : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru)) ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) K →ₗ[K]
    Matrix C2 J1 K :=
  subLin (fun i => Sum.inl (Sum.inr (Sum.inr i))) (fun j => Sum.inr (Sum.inl j))

/-- `B̂'`: rows `C₂ ⊕ R_cov`, columns `C_unc ⊕ J₁'`. -/
abbrev blkBhat : Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru)) ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) K →ₗ[K]
    Matrix (C2 ⊕ Rc) (Cu ⊕ J1) K :=
  subLin (Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inr i))) (fun i => Sum.inr (Sum.inl i)))
    (Sum.elim (fun j => Sum.inl (Sum.inl j)) (fun j => Sum.inr (Sum.inl j)))

end Master

/-- **Proposition 2.2** (master Schur-complement bound) over `K`, in adapted bases. Write
`k = |C_unc| + |C₁| + |C₂|`, `n_QQ = |J₁'| + |J₂'|`, `r_QQ = crk Q_Q`, `σ = crk Q₀,₁₂ − |C_unc|` and
`c₂₁' = crk Q_c,₂₁`. Then `arg = |C_unc| + σ + c₂₁' − r_QQ`, and the conclusions are, in order:
* (hypothesis `q₀ > k`, that is `n_QQ ≥ 1`) `r₀ > q₀`, `ncrk Q_Q = n_QQ`, `r_QQ ≥ 1` and `r_{R_Q} ≤ k − r_QQ`;
* (1): `a + b > n_QQ`, `|C_unc| ≤ crk Q₀,₁₂` and `σ ≤ r_QQ`; also `c₁₂' + c₂₁' ≤ c₀ ≤ σ`, `c₀ ≤ b`,
  `ncrk Q_c,₁₂ = p_c` and `ncrk Q_c,₂₁ = q_c`;
* (2): `crk B̂' ≤ arg ≤ k`. Whenever `k − b + p_c > 0`, `Q₀` has a compression with at least `k − b + p_c` rows
  and size at most `k + p_c + ncrk B̂'`, and consequently `q₀ < k + p_c + ncrk B̂'`. -/
def MasterSchur (K : Type*) [Field K] : Prop :=
  ∀ (Cu C1 C2 Rc Ru J1 J2 : Type) [Fintype Cu] [Fintype C1] [Fintype C2] [Fintype Rc] [Fintype Ru]
    [Fintype J1] [Fintype J2] [DecidableEq Cu] [DecidableEq C1] [DecidableEq C2] [DecidableEq Rc]
    [DecidableEq Ru] [DecidableEq J1] [DecidableEq J2]
    (Q₀ : Submodule K (Matrix ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru)) ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) K)),
    let k := Fintype.card Cu + (Fintype.card C1 + Fintype.card C2)
    let nQQ := Fintype.card J1 + Fintype.card J2
    1 ≤ k → crk Q₀ = k → Matrix.fromBlocks 1 0 0 0 ∈ Q₀ → ncrk Q₀ = k + nQQ → 1 ≤ nQQ →
    (∀ (U : Submodule K ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2) → K))
        (Y : Submodule K ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru) → K)), IsCompression Q₀ U Y → 1 ≤ finrank K Y →
        k + nQQ < finrank K Y + (Fintype.card ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) - finrank K U)) →
    (∀ X ∈ Q₀, ∀ (i : Ru) (j : Cu), X (Sum.inr (Sum.inr i)) (Sum.inl (Sum.inl j)) = 0) →
    Fintype.card Rc + (Fintype.card C1 + Fintype.card C2) = ncrk (Q₀.map blkRQ) →
    (∀ X ∈ Q₀, ∀ (i : C2) (j : J2), X (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j)) = 0) →
    Fintype.card C1 + Fintype.card J1 = ncrk (Q₀.map blkQc) →
    let rQQ := crk (Q₀.map blkQQ)
    let σ := crk (Q₀.map blkQ012) - Fintype.card Cu
    let c21 := crk (Q₀.map blkQc21)
    -- `r₀ > q₀`, `ncrk Q_Q = n_QQ`, `r_QQ ≥ 1`, `r_{R_Q} ≤ k − r_QQ`
    (k + nQQ < Fintype.card ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru)) ∧ ncrk (Q₀.map blkQQ) = nQQ ∧
      1 ≤ rQQ ∧ crk (Q₀.map blkRQ) + rQQ ≤ k) ∧
    -- (1)
    (nQQ < Fintype.card Rc + (Fintype.card C1 + Fintype.card C2) ∧
      Fintype.card Cu ≤ crk (Q₀.map blkQ012) ∧ σ ≤ rQQ ∧
      crk (Q₀.map blkQc12) + c21 ≤ crk (Q₀.map blkQc) ∧ crk (Q₀.map blkQc) ≤ σ ∧
      crk (Q₀.map blkQc) ≤ Fintype.card C1 + Fintype.card C2 ∧
      ncrk (Q₀.map blkQc12) = Fintype.card C1 ∧ ncrk (Q₀.map blkQc21) = Fintype.card J1) ∧
    -- (2): `crk B̂' ≤ arg ≤ k`, and the compression
    (crk (Q₀.map blkBhat) + rQQ ≤ Fintype.card Cu + σ + c21 ∧ Fintype.card Cu + σ + c21 ≤ k + rQQ ∧
      (0 < Fintype.card Cu + Fintype.card C1 →
        (∃ (U : Submodule K ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2) → K))
            (Y : Submodule K ((Cu ⊕ (C1 ⊕ C2)) ⊕ (Rc ⊕ Ru) → K)), IsCompression Q₀ U Y ∧
            Fintype.card Cu + Fintype.card C1 ≤ finrank K Y ∧
            finrank K Y + (Fintype.card ((Cu ⊕ (C1 ⊕ C2)) ⊕ (J1 ⊕ J2)) - finrank K U) ≤
              k + Fintype.card C1 + ncrk (Q₀.map blkBhat)) ∧
        k + nQQ < k + Fintype.card C1 + ncrk (Q₀.map blkBhat)))

/-! ## Theorem 1.1 -/

/-- `α* = log₂(6/5)`. -/
noncomputable def alphaStar : ℝ := Real.logb 2 (6 / 5)

/-- `ncrk L ≤ 2 crk L − c crk(L)^α` for every `L` with `crk L ≥ 1`, over `K`. -/
def DefectBound (K : Type*) [Field K] (c α : ℝ) : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)), 1 ≤ crk L →
    (ncrk L : ℝ) ≤ 2 * (crk L : ℝ) - c * (crk L : ℝ) ^ α

/-- **Theorem 1.1(1)**: the constant `c = c(α)` is the same for every infinite field `K : Type`. -/
def PolyDefect : Prop :=
  ∀ α : ℝ, 0 < α → α < alphaStar → ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [Infinite K], DefectBound K c α

/-- `M(r) ≤ 2r − c r^α` for every `r ≥ 1`, for Paper III's `M(r)`. -/
def MmaxDefect (c α : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → (Mmax r : ℝ) ≤ 2 * (r : ℝ) - c * (r : ℝ) ^ α

/-- **Theorem 1.1(1) and the first claim of (3)** for Paper III's `M(r)`: for every `0 < α < log₂(6/5)` there is
`c > 0` with `M(r) ≤ 2r − c r^α` (`r ≥ 1`) and `δ_M(r) ≥ c r^α` (`r ≥ 2`). -/
def MmaxPolyDefect : Prop :=
  ∀ α : ℝ, 0 < α → α < alphaStar → ∃ c : ℝ, 0 < c ∧ MmaxDefect c α ∧
    ∀ r : ℕ, 2 ≤ r → c * (r : ℝ) ^ α ≤ (deltaM r : ℝ)

/-- **Theorem 1.1(3), "in particular"**: `δ_M(r) ≥ (3/4) r^{1/4}` for every `r ≥ 2`. -/
def DeltaQuarter : Prop :=
  ∀ r : ℕ, 2 ≤ r → (3 / 4 : ℝ) * (r : ℝ) ^ (1 / 4 : ℝ) ≤ (deltaM r : ℝ)

/-! ## Theorem 1.2 -/

/-- **Theorem 1.2(1)** over `K`: `ncrk L ≤ 2 crk L − ⌊log₂ crk L⌋` whenever `crk L ≥ 16`. -/
def LogBound (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)), 16 ≤ crk L →
    ncrk L + Nat.log 2 (crk L) ≤ 2 * crk L

/-- **Theorem 1.2(2), the five small bounds** over `K`; proved over every infinite field as `smallBounds`. -/
def SmallBounds (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)),
    (crk L = 18 → ncrk L ≤ 31) ∧ (crk L = 24 → ncrk L ≤ 43) ∧ (crk L = 26 → ncrk L ≤ 46) ∧
      (crk L = 30 → ncrk L ≤ 55) ∧ (crk L = 32 → ncrk L ≤ 58)

/-- **Theorem 1.2(2), powers of two** over `K`: `ncrk L ≤ 2^{e+1} − e − 1` whenever `crk L = 2^e`, `e ≥ 5`; proved
over every infinite field as `pow2Bound`. -/
def Pow2Bound (K : Type*) [Field K] : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) (e : ℕ), 5 ≤ e →
    crk L = 2 ^ e → ncrk L + e + 1 ≤ 2 ^ (e + 1)

/-- **Theorem 1.2(1)** for Paper III's `M(r)`. -/
def MmaxLogBound : Prop := ∀ r : ℕ, 16 ≤ r → Mmax r + Nat.log 2 r ≤ 2 * r

/-- **Theorem 1.2(2), the five small bounds**, for Paper III's `M(r)`; proved as `mmaxSmallBounds`. -/
def MmaxSmallBounds : Prop :=
  Mmax 18 ≤ 31 ∧ Mmax 24 ≤ 43 ∧ Mmax 26 ≤ 46 ∧ Mmax 30 ≤ 55 ∧ Mmax 32 ≤ 58

/-- **Theorem 1.2(2), powers of two**, for Paper III's `M(r)`; proved as `mmaxPow2Bound`. -/
def MmaxPow2Bound : Prop := ∀ e : ℕ, 5 ≤ e → Mmax (2 ^ e) + e + 1 ≤ 2 ^ (e + 1)

/-! ## Theorem 1.1(3), partition-rank bounds (finite fields) -/

/-- **Theorem 1.1(3), partition-rank bounds**, finite-field case: for an `𝓜_d`-matrix `M` over the finite field `F`
with `r = CR(M) ≥ 2` and `MRk_F(M) = r`, `PR_F(M) ≤ 4r − (3/4) r^{1/4}` (`d = 2`) and
`PR_F(M) ≤ 2^d r − (3/4) d r^{1/4}` (`d ≥ 3`). Proved as `prQuarter` from named hypotheses, as `prQuarter_final` from
`PaperIII_Thm13`, and as `prQuarter_holds` with no named hypothesis for `F, a, b : Type`. -/
def PRQuarter (F : Type*) [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (n : Fin d → ℕ)
    (a b : Type*) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] : Prop :=
  ∀ M : Matrix a b (MvPolynomial (Var n) F), IsMdMatrix M → 2 ≤ CR M → MRk M = CR M →
    (d = 2 → (PR M : ℝ) ≤ 4 * (CR M : ℝ) - 3 / 4 * (CR M : ℝ) ^ (1 / 4 : ℝ)) ∧
    (3 ≤ d → (PR M : ℝ) ≤ 2 ^ d * (CR M : ℝ) - 3 / 4 * (d : ℝ) * (CR M : ℝ) ^ (1 / 4 : ℝ))

end PaperVII
