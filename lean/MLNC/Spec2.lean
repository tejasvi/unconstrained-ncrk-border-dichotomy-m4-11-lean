import MLNC.Spec
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Lean statements: Lemma 2.1 (field invariance of minimal compression size)
-/

namespace MLNC

open Matrix Module

/-- Minimal compression size `ncrk_K(L)` of a set `L` of `c × b` matrices over `F`, over a field extension `K`:
the least `p + q` such that some subspace `U ⊆ K^b` of codimension `q` is mapped by every `A ∈ L` into a subspace
`V ⊆ K^c` of dimension `p` (equivalently, a subspace `W = V^⊥ ⊆ (K^c)^∨` of codimension `p` with `W(A(U)) = 0`). -/
noncomputable def ncrkOver {F : Type} [Field F] (K : Type) [Field K] [Algebra F K] {c b : ℕ}
    (L : Set (Matrix (Fin c) (Fin b) F)) : ℕ :=
  sInf {s | ∃ (U : Submodule K (Fin b → K)) (V : Submodule K (Fin c → K)),
    (∀ A ∈ L, ∀ u ∈ U, (A.map (algebraMap F K)) *ᵥ u ∈ V) ∧ s = finrank K V + (b - finrank K U)}

/-- **Lemma 2.1** (`lem:field-invariance`): for a `c × b` linear matrix `M(x_1) = ∑_j x_{1,j} A_j` over `F`
(an `ℳ_1`-matrix) and its matrix space `L = span{A_j}`, `PR_F(M) = ncrk_F(L) = ncrk_{F̄}(L)`. (Compressions of the
spanning set `{A_j}` are exactly those of `L`.) -/
def stmt_lem_field_invariance : Prop :=
  ∀ (F : Type) [Field F] (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)),
    let A : Fin (n 0) → Matrix (Fin c) (Fin b) F := fun j a b' => M a b' (fun i => Fin.cases j (fun k => k.elim0) i)
    partitionRank M = ncrkOver F (Set.range A) ∧
      ncrkOver F (Set.range A) = ncrkOver (AlgebraicClosure F) (Set.range A)

end MLNC
