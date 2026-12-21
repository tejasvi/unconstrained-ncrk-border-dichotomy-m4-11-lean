import MLNC.Spec2

/-!
# Lean statements: Theorem 1.4(2), exactness of the bound `⌊3r/2⌋` for matrix spaces of dimension `≤ 3`
-/

namespace MLNC

/-- The coefficient matrices `A_j` of a linear matrix `M(x_1) = ∑_j x_{1,j} A_j` (an `ℳ_1`-matrix). -/
def coeffMats {F : Type} [Field F] {n : Fin 1 → ℕ} {c b : ℕ} (M : MdMatrix F n (Fin c) (Fin b)) :
    Fin (n 0) → Matrix (Fin c) (Fin b) F :=
  fun j a b' => M a b' (fun i => Fin.cases j (fun k => k.elim0) i)

/-- **Theorem 1.4(2)** (`thm:dim-bounds`), exactness: for every field `F` and every `r ≥ 0` there is a matrix space
`L = span{A_1, …, A_m} ⊆ Mat_{c × b}(F)` with `m ≤ 3`, `crk(L) = r` and `ncrk(L) = ncrk_{F̄}(L) = ⌊3r/2⌋`. (The upper
bound `ncrk(L) ≤ ⌊3r/2⌋` for all such spaces, which uses the Kronecker canonical form, is not stated.) -/
def stmt_thm_dim3_exact : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ), ∃ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)),
    n 0 ≤ 3 ∧ commRank M = r ∧ ncrkOver (AlgebraicClosure F) (Set.range (coeffMats M)) = 3 * r / 2

end MLNC
