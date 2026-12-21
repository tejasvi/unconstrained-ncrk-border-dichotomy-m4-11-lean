import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Lean statements: Lemma 3.2 (linear syzygies of `Alt_3`)
-/

namespace MLNC

open Matrix

/-- `Alt_3(u, s, t) = (0 u t; −u 0 −s; −t s 0)`. -/
def alt3 {K : Type} [Field K] (u s t : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, u, t; -u, 0, -s; -t, s, 0]

/-- **Lemma 3.2** (`lem:alt3-syz`): let `V` be a finite-dimensional vector space over an infinite field `K` (the
paper takes `K` algebraically closed) and `u, s, t ∈ V^∨` linearly independent, and put `A(B) = Alt_3(u(B), s(B),
t(B))`. Every row vector `r ∈ (V^∨)^3` of linear forms with `r(B) A(B) = 0` for all `B` is a scalar multiple of
`(s, t, −u)`, and every column vector `q ∈ (V^∨)^3` with `A(B) q(B) = 0` for all `B` is a scalar multiple of
`(s, t, −u)ᵀ`. -/
def stmt_lem_alt3_syz : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (u s t : Module.Dual K V), LinearIndependent K ![u, s, t] →
    (∀ r : Fin 3 → Module.Dual K V,
      (∀ B : V, vecMul (fun i => r i B) (alt3 (u B) (s B) (t B)) = 0) → ∃ γ : K, r = γ • ![s, t, -u]) ∧
    (∀ q : Fin 3 → Module.Dual K V,
      (∀ B : V, (alt3 (u B) (s B) (t B)) *ᵥ (fun i => q i B) = 0) → ∃ γ : K, q = γ • ![s, t, -u])

end MLNC
