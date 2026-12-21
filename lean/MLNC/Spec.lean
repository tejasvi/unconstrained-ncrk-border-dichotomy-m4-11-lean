import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Lean statements: Theorem 1.1 of the multilinear non-commutative rank paper (tightness of `2^d`)

An `a × b` `ℳ_d`-matrix over a field `F` has entries that are multilinear polynomials in `d` disjoint collections of
variables `x_i = (x_{i,1}, …, x_{i,n_i})`, each entry linear in every collection. It is encoded by its coefficients:
`M α β j` is the coefficient of the monomial `∏_i x_{i, j_i}` in entry `(α, β)`.
-/

namespace MLNC

open Matrix Finset
open scoped BigOperators

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} {α β : Type} [Fintype α] [Fintype β]

/-- `ℳ_d`-matrices with row index `α` and column index `β`, by coefficients. -/
abbrev MdMatrix (F : Type) (n : Fin d → ℕ) (α β : Type) := α → β → ((i : Fin d) → Fin (n i)) → F

/-- `P` has partition rank at most `1`: `P = u vᵀ` with `u ∈ ℳ_S^α`, `v ∈ ℳ_{[d] ∖ S}^β` for some `S ⊆ [d]`, i.e.
the coefficient of `∏_i x_{i,j_i}` factors as `u_α(j|_S) · v_β(j|_{[d] ∖ S})`. -/
def IsPR1 (P : MdMatrix F n α β) : Prop :=
  ∃ (S : Finset (Fin d)) (u : α → ((i : {i // i ∈ S}) → Fin (n i)) → F)
    (v : β → ((i : {i // i ∉ S}) → Fin (n i)) → F),
    ∀ a b j, P a b j = u a (fun i => j i) * v b (fun i => j i)

/-- The partition rank `PR_F(M)`: the least number of partition-rank-`1` summands. -/
noncomputable def partitionRank (M : MdMatrix F n α β) : ℕ :=
  sInf {R | ∃ P : Fin R → MdMatrix F n α β, (∀ l, IsPR1 (P l)) ∧ M = ∑ l, P l}

/-- The evaluation `M(x)` at a point `x ∈ ∏_i F^{n_i}`. -/
def evalAt (M : MdMatrix F n α β) (x : (i : Fin d) → Fin (n i) → F) : Matrix α β F :=
  fun a b => ∑ j, M a b j * ∏ i, x i (j i)

/-- The max-rank `MRk_F(M) = max_x rank_F M(x)`. -/
noncomputable def maxRank (M : MdMatrix F n α β) : ℕ :=
  sSup (Set.range fun x : (i : Fin d) → Fin (n i) → F => (evalAt M x).rank)

/-- The generic matrix `M(x_1, …, x_d)` over the rational function field `F(x)`. -/
noncomputable def generic (M : MdMatrix F n α β) :
    Matrix α β (FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) F)) :=
  fun a b => algebraMap (MvPolynomial ((i : Fin d) × Fin (n i)) F) _
    (∑ j, MvPolynomial.C (M a b j) * ∏ i, MvPolynomial.X ⟨i, j i⟩)

/-- The commutative rank `CR(M) = rank_{F(x)} M(x)`. -/
noncomputable def commRank (M : MdMatrix F n α β) : ℕ := (generic M).rank

/-- The Kronecker blow-up `Φ(M)`: each monomial `∏_i x_{i,j_i}` is replaced by `T_{1,j_1} ⊗ ⋯ ⊗ T_{d,j_d}` (entry
`((r_i), (c_i)) ↦ ∏_i (T_{i,j_i})_{r_i c_i}`), applied entrywise, giving an `(αK) × (βK)` matrix, `K = ∏_i k_i`. -/
def blowup (M : MdMatrix F n α β) (k : Fin d → ℕ) (T : (i : Fin d) → Fin (n i) → Matrix (Fin (k i)) (Fin (k i)) F) :
    Matrix (α × ((i : Fin d) → Fin (k i))) (β × ((i : Fin d) → Fin (k i))) F :=
  fun ar bc => ∑ j, M ar.1 bc.1 j * ∏ i, T i (j i) (ar.2 i) (bc.2 i)

/-- **Theorem 1.1(1)** (`thm:tight-2d`): `PR_F(M) ≥ rank_F(Φ(M)) / ∏_i k_i`, stated as
`rank_F(Φ(M)) ≤ PR_F(M) · ∏_i k_i`. -/
def stmt_thm_blowup : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) (α β : Type) [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (M : MdMatrix F n α β) (k : Fin d → ℕ)
    (T : (i : Fin d) → Fin (n i) → Matrix (Fin (k i)) (Fin (k i)) F),
    (blowup M k T).rank ≤ partitionRank M * ∏ i, k i

/-! ### The exterior-multiplication matrices -/

/-- Coefficient of `e_v ∧ e_S` on `e_T` (`|S| = p`, `|T| = p + 1`, subsets of `[2p+1]` in increasing order): the sign
`(−1)^{#{s ∈ S : s < v}}` if `v ∉ S` and `T = S ∪ {v}`, and `0` otherwise. -/
def wedgeCoef (p : ℕ) (v : Fin (2 * p + 1)) (T : {T : Finset (Fin (2 * p + 1)) // T.card = p + 1})
    (S : {S : Finset (Fin (2 * p + 1)) // S.card = p}) : ℤ :=
  if v ∉ S.1 ∧ T.1 = insert v S.1 then (-1) ^ (S.1.filter (· < v)).card else 0

/-- The Toeplitz blow-up `B_p = ∑_{r=−p}^{p} L_{e_{p+1+r}} ⊗ S_r`, `(S_r)_{j,c} = 1` iff `j − c = r`, with rows
`(T, j)` and columns `(S, c)` (`L_{e_v} = X(p, 2p+1)(e_v)` in the standard bases); the variable `v ∈ [2p+1]` is
`p + 1 + r`, i.e. `v.val = p + r` for `v : Fin (2p+1)`. -/
def toeplitzB (p : ℕ) :
    Matrix ({T : Finset (Fin (2 * p + 1)) // T.card = p + 1} × Fin (p + 1))
      ({S : Finset (Fin (2 * p + 1)) // S.card = p} × Fin (p + 1)) ℤ :=
  fun Tj Sc => ∑ v : Fin (2 * p + 1),
    wedgeCoef p v Tj.1 Sc.1 * (if (Tj.2 : ℤ) - Sc.2 = (v : ℤ) - p then 1 else 0)

/-- **Theorem 1.1(3)**: for every `p ≥ 1`, `B_p` is permutation-equivalent over `ℤ` to an upper-triangular matrix
with every diagonal entry `±1`; in particular `B_p` is invertible over every field (it has full rank
`N_p = (p+1) C(2p+1, p)`). -/
def stmt_thm_toeplitz : Prop :=
  ∀ p : ℕ, 1 ≤ p →
    (∃ (e₁ : Fin ((p + 1) * Nat.choose (2 * p + 1) p) ≃
          ({T : Finset (Fin (2 * p + 1)) // T.card = p + 1} × Fin (p + 1)))
        (e₂ : Fin ((p + 1) * Nat.choose (2 * p + 1) p) ≃
          ({S : Finset (Fin (2 * p + 1)) // S.card = p} × Fin (p + 1))),
        (∀ i j, j < i → toeplitzB p (e₁ i) (e₂ j) = 0) ∧
        ∀ i, toeplitzB p (e₁ i) (e₂ i) = 1 ∨ toeplitzB p (e₁ i) (e₂ i) = -1) ∧
    ∀ (F : Type) [Field F], ((toeplitzB p).map (Int.cast : ℤ → F)).rank = (p + 1) * Nat.choose (2 * p + 1) p

/-- The `d`-fold Kronecker product `M_{p,d} = X(p, 2p+1)(x_1) ⊗ ⋯ ⊗ X(p, 2p+1)(x_d)` as an `ℳ_d`-matrix
(`n_i = 2p + 1`; rows `(T_i)_i`, columns `(S_i)_i`). -/
def kronX (F : Type) [Field F] (p d : ℕ) :
    MdMatrix F (fun _ : Fin d => 2 * p + 1) (Fin d → {T : Finset (Fin (2 * p + 1)) // T.card = p + 1})
      (Fin d → {S : Finset (Fin (2 * p + 1)) // S.card = p}) :=
  fun T S j => ∏ i, ((wedgeCoef p (j i) (T i) (S i) : ℤ) : F)

/-- **Theorem 1.1(2)**, the rank values: for every field `F` and `p, d ≥ 1`,
`MRk_F(M_{p,d}) = CR(M_{p,d}) = C(2p, p)^d` and `PR_F(M_{p,d}) = C(2p+1, p)^d`. (The consequence
`sup PR_F(M)/CR(M) = 2^d` over infinite fields, which uses the upper bound of [MZ26, Lemma 5.6], is not stated
here.) -/
def stmt_thm_tight_ranks : Prop :=
  ∀ (F : Type) [Field F] (p d : ℕ), 1 ≤ p → 1 ≤ d →
    maxRank (kronX F p d) = Nat.choose (2 * p) p ^ d ∧ commRank (kronX F p d) = Nat.choose (2 * p) p ^ d ∧
    partitionRank (kronX F p d) = Nat.choose (2 * p + 1) p ^ d

end MLNC
