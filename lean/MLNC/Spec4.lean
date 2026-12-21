import MLNC.Spec
import Mathlib.Data.Matrix.Block

/-!
# Lean statements: Theorem 1.3(1) (commutative rank one) and Lemma 3.1(1) (block identities)
-/

namespace MLNC

open Matrix

/-- **Theorem 1.3(1)** (`thm:multilinear-ub`): an `ℳ_d`-matrix with `CR(M) = 1` has `PR_F(M) = 1`. -/
def stmt_thm_cr_one : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) (α β : Type) [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (M : MdMatrix F n α β), commRank M = 1 → partitionRank M = 1

/-- **Lemma 3.1(1)** (`lem:higher-id`): let `L` be a linear space of `(r + c) × (r + b)` matrices over an infinite
field `K` (the paper takes `K = F̄`) all of rank `≤ r`, containing `A = diag(I_r, 0)`. Writing `B ∈ L` in blocks
`B = (P Q; R S)` with `P` of size `r × r`, we have `S(B) = 0` and `R(B) P(B)^k Q(B) = 0` for every `k ≥ 0`. (Over an
infinite field, "all members of rank `≤ r`" with `A ∈ L` of rank `r` is the paper's `crk(L) = r`.) -/
def stmt_lem_higher_id : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    Matrix.fromBlocks 1 0 0 0 ∈ L → (∀ M ∈ L, M.rank ≤ r) →
      ∀ B ∈ L, B.toBlocks₂₂ = 0 ∧ ∀ k : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ k * B.toBlocks₁₂ = 0

end MLNC
