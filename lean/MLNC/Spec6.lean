import MLNC.Spec2
import MLNC.Spec4

/-!
# Lean statements: Lemma 3.1(2)
-/

namespace MLNC

open Matrix

/-- **Lemma 3.1(2)** (`lem:higher-id`): in the setting of Lemma 3.1 (a linear space `L` of `(r + c) × (r + b)`
matrices over an infinite field `K`, all of rank `≤ r`, containing `diag(I_r, 0)`), put
`r_Q := max_{B ∈ L} rank Q(B)` and `r_R := max_{B ∈ L} rank R(B)` (over an infinite field these are the commutative
ranks of `Q(L)` and `R(L)`). Then `r_Q + r_R ≤ r`, and the minimal compression sizes over `K` satisfy
`ncrk_K(L) ≤ r + min(ncrk_K(Q(L)), ncrk_K(R(L)))`. -/
def stmt_lem_higher_id_2 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    Matrix.fromBlocks 1 0 0 0 ∈ L → (∀ M ∈ L, M.rank ≤ r) →
      let LQ : Set (Matrix (Fin r) (Fin b) K) :=
        (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)
      let LR : Set (Matrix (Fin c) (Fin r) K) :=
        (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _)
      sSup ((fun X => X.rank) '' LQ) + sSup ((fun X => X.rank) '' LR) ≤ r ∧
      ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
          Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) ≤
        r + min (ncrkOver K LQ) (ncrkOver K LR)

end MLNC
