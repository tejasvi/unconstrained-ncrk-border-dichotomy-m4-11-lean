import MLNC.Spec5

/-!
# Lean statements: the binary-digit-sum bound `ncrk(L) ≤ 2r − s_2(r)`

The bound of [Tom26b, Theorem 1.4(1)], recalled in the introduction and underlying the recursion
`H_12(r) = r + H_12(⌊r/2⌋)` of Theorem 1.2(1), follows from Lemma 3.1(2) by induction on `r`.
-/

namespace MLNC

/-- The bound over an infinite field `K`: a linear space `L` of `c × b` matrices all of rank `≤ r` has
`ncrk_K(L) ≤ 2r − s_2(r)`, where `s_2(r)` is the binary digit sum of `r`. -/
def stmt_ncrk_popcount_inf : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (c b r : ℕ) (L : Submodule K (Matrix (Fin c) (Fin b) K)),
    (∀ M ∈ L, M.rank ≤ r) → ncrkOver K (L : Set (Matrix (Fin c) (Fin b) K)) ≤ 2 * r - (Nat.digits 2 r).sum

/-- The bound over an arbitrary field `F`: for a linear matrix `M(x_1) = ∑_j x_{1,j} A_j` with matrix space
`L = span{A_j}` and `r = crk(L) = CR(M)`, `ncrk(L) = ncrk_{F̄}(L) ≤ 2r − s_2(r)`. -/
def stmt_ncrk_popcount : Prop :=
  ∀ (F : Type) [Field F] (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)),
    ncrkOver (AlgebraicClosure F) (Set.range (coeffMats M)) ≤
      2 * commRank M - (Nat.digits 2 (commRank M)).sum

end MLNC
