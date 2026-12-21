import MLNC.Spec9
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Matrix.Block

/-!
# The steps of the proof of Theorem 1.3(2)

The proof follows the paper. After a change of bases, `M(p) = diag(I_r, 0)` at a point `p` (`stmt_reduce`). The
shifted matrix `N = M(p + x) = ∑_S M_S(x_S)` has rank `≤ r`, so its `(r+1)`-minors containing the `r × r` block vanish:
`det(N₁₁) N₂₂ = N₂₁ adj(N₁₁) N₁₂` (`stmt_shift_identity`). Comparing multidegree components gives `C_{i} B_{i} = 0`
and `D = ∑_{∅ ≠ S ⊊ [d]} C_S Q_S` (`stmt_decomp`), and counting outer products gives the bound (`stmt_account`).
-/

namespace MLNC
namespace PrUb

open Matrix Finset

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} {α β : Type} [Fintype α] [Fintype β]

/-- The component `M_S(x_S) := M((x_i)_{i ∈ S}, (p_j)_{j ∉ S})` of the shifted matrix `M(p + x)`, as the coefficient
array of an `S`-multilinear matrix. -/
def compS (M : MdMatrix F n α β) (p : (i : Fin d) → Fin (n i) → F) (S : Finset (Fin d)) :
    α → β → ((i : {i // i ∈ S}) → Fin (n i)) → F :=
  fun a b js => ∑ j : (i : Fin d) → Fin (n i),
    if (∀ i : {i // i ∈ S}, j i = js i) then M a b j * ∏ i ∈ univ.filter (· ∉ S), p i (j i) else 0

/-- The one-mode component `M_{{i}}(x_i)` as an `ℳ_1`-matrix. -/
def comp1 (M : MdMatrix F n α β) (p : (i : Fin d) → Fin (n i) → F) (i : Fin d) :
    MdMatrix F (fun _ : Fin 1 => n i) α β :=
  fun a b j => ∑ j' : (i : Fin d) → Fin (n i),
    if j' i = j 0 then M a b j' * ∏ i' ∈ univ.erase i, p i' (j' i') else 0

/-- The polynomial of an `S`-multilinear coefficient array. -/
noncomputable def polyS (S : Finset (Fin d)) (A : ((i : {i // i ∈ S}) → Fin (n i)) → F) :
    MvPolynomial ((i : Fin d) × Fin (n i)) F :=
  ∑ js, MvPolynomial.C (A js) * ∏ i : {i // i ∈ S}, MvPolynomial.X ⟨i.1, js i⟩

/-- The shifted matrix `M(p + x) = ∑_S M_S(x_S)` over `F[x]`. -/
noncomputable def shiftPoly (M : MdMatrix F n α β) (p : (i : Fin d) → Fin (n i) → F) :
    Matrix α β (MvPolynomial ((i : Fin d) × Fin (n i)) F) :=
  fun a b => ∑ S : Finset (Fin d), polyS S (compS M p S a b)

/-- Schur complement over a field: if the `r × r` block `A₁₁` of `A` is invertible and `rank A ≤ r`, then
`A₂₂ = A₂₁ A₁₁⁻¹ A₁₂`. -/
def stmt_schur_zero : Prop :=
  ∀ (K : Type) [Field K] (r c b : ℕ) (A : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K),
    IsUnit A.toBlocks₁₁.det → A.rank ≤ r → A.toBlocks₂₂ = A.toBlocks₂₁ * A.toBlocks₁₁⁻¹ * A.toBlocks₁₂

/-- Normal form: an `ℳ_d`-matrix `M` over `F`, with `F` infinite or `MRk_F(M) = CR(M)`, is equivalent to one whose
value at some point `p` is `diag(I_r, 0)`, `r = CR(M)`, with the same commutative rank and no smaller partition
rank. -/
def stmt_reduce : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) (α β : Type) [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (M : MdMatrix F n α β), (Infinite F ∨ maxRank M = commRank M) →
    ∃ (c b : ℕ) (M' : MdMatrix F n (Fin (commRank M) ⊕ Fin c) (Fin (commRank M) ⊕ Fin b))
      (p : (i : Fin d) → Fin (n i) → F),
      evalAt M' p = Matrix.fromBlocks 1 0 0 0 ∧ commRank M' = commRank M ∧ partitionRank M ≤ partitionRank M'

/-- The bordered-determinant identity for the shifted matrix: if `CR(M) ≤ r` (rows `Fin r ⊕ Fin c`, columns
`Fin r ⊕ Fin b`) and `M(p) = diag(I_r, 0)`, then `N = M(p + x)` satisfies `det(N₁₁) N₂₂ = N₂₁ adj(N₁₁) N₁₂` over
`F[x]`. -/
def stmt_shift_identity : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) (r c b : ℕ)
    (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F),
    commRank M ≤ r → evalAt M p = Matrix.fromBlocks 1 0 0 0 →
      (shiftPoly M p).toBlocks₁₁.det • (shiftPoly M p).toBlocks₂₂ =
        (shiftPoly M p).toBlocks₂₁ * (shiftPoly M p).toBlocks₁₁.adjugate * (shiftPoly M p).toBlocks₁₂

/-- The block `C_{i}` (rows `Fin c`, columns `Fin r`) of the one-mode component `M_{{i}}(x_i)`. -/
def blkC {r c b : ℕ} (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F)
    (i : Fin d) : MdMatrix F (fun _ : Fin 1 => n i) (Fin c) (Fin r) :=
  fun k m j => comp1 M p i (Sum.inr k) (Sum.inl m) j

/-- The block `B_{i}` (rows `Fin r`, columns `Fin b`) of the one-mode component `M_{{i}}(x_i)`. -/
def blkB {r c b : ℕ} (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F)
    (i : Fin d) : MdMatrix F (fun _ : Fin 1 => n i) (Fin r) (Fin b) :=
  fun m l j => comp1 M p i (Sum.inl m) (Sum.inr l) j

/-- The conclusion of the decomposition step: (1) `crk(C_{i}) + crk(B_{i}) ≤ r` for each mode `i`; (2)
`D = ∑_{∅ ≠ S ⊊ [d]} C_S Q_S` for coefficient arrays `Q_S` multilinear in the modes outside `S`, with
`Q_{[d] ∖ {i}} = B_{i}`. -/
def DecompConcl {r c b : ℕ} (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b))
    (p : (i : Fin d) → Fin (n i) → F) : Prop :=
  (∀ i : Fin d, commRank (blkC M p i) + commRank (blkB M p i) ≤ r) ∧
  ∃ Q : (S : Finset (Fin d)) → Fin r → Fin b → ((i : {i // i ∉ S}) → Fin (n i)) → F,
    (∀ (i : Fin d) (m : Fin r) (l : Fin b) (y : (i' : {i' // i' ∉ univ.erase i}) → Fin (n i')),
      Q (univ.erase i) m l y = blkB M p i m l (fun _ => y ⟨i, by simp⟩)) ∧
    ∀ (k : Fin c) (l : Fin b) (j : (i : Fin d) → Fin (n i)),
      M (Sum.inr k) (Sum.inr l) j = ∑ S ∈ univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ),
        ∑ m : Fin r, compS M p S (Sum.inr k) (Sum.inl m) (fun i => j i) * Q S m l (fun i => j i)

/-- The block `C_S` of the component `N_S = M_S(x_S)` over `F[x]`. -/
noncomputable def polyC {r c b : ℕ} (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b))
    (p : (i : Fin d) → Fin (n i) → F) (S : Finset (Fin d)) :
    Matrix (Fin c) (Fin r) (MvPolynomial ((i : Fin d) × Fin (n i)) F) :=
  Matrix.of fun k m => polyS S (compS M p S (Sum.inr k) (Sum.inl m))

/-- The block `B_S` of the component `N_S = M_S(x_S)` over `F[x]`. -/
noncomputable def polyB {r c b : ℕ} (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b))
    (p : (i : Fin d) → Fin (n i) → F) (S : Finset (Fin d)) :
    Matrix (Fin r) (Fin b) (MvPolynomial ((i : Fin d) × Fin (n i)) F) :=
  Matrix.of fun m l => polyS S (compS M p S (Sum.inl m) (Sum.inr l))

/-- The block `D = D_{[d]}` of `M` over `F[x]`. -/
noncomputable def polyD {r c b : ℕ} (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b))
    (p : (i : Fin d) → Fin (n i) → F) : Matrix (Fin c) (Fin b) (MvPolynomial ((i : Fin d) × Fin (n i)) F) :=
  Matrix.of fun k l => polyS univ (compS M p univ (Sum.inr k) (Sum.inr l))

/-- The polynomial form of the decomposition: with `N = M(p + x)` and its components `N_S = M_S(x_S)` (blocks
`A_S, B_S, C_S, D_S`), (1) `C_{i} B_{i} = 0` over `F[x]` for each mode `i`; (2) `D = D_{[d]} = ∑_{∅ ≠ S ⊊ [d]} C_S Q̃_S`
over `F[x]` for some matrices `Q̃_S`, with `Q̃_{[d] ∖ {i}} = B_{i}`. -/
def PolyConcl {r c b : ℕ} (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b))
    (p : (i : Fin d) → Fin (n i) → F) : Prop :=
  (∀ i : Fin d, polyC M p {i} * polyB M p {i} = 0) ∧
  ∃ Qt : Finset (Fin d) → Matrix (Fin r) (Fin b) (MvPolynomial ((i : Fin d) × Fin (n i)) F),
    (∀ i : Fin d, Qt (univ.erase i) = polyB M p {i}) ∧
    polyD M p = ∑ S ∈ univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ), polyC M p S * Qt S

/-- The polynomial decomposition: from `M(p) = diag(I_r, 0)` and the bordered-determinant identity. -/
def stmt_poly_decomp : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) (r c b : ℕ)
    (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F),
    evalAt M p = Matrix.fromBlocks 1 0 0 0 →
    (shiftPoly M p).toBlocks₁₁.det • (shiftPoly M p).toBlocks₂₂ =
        (shiftPoly M p).toBlocks₂₁ * (shiftPoly M p).toBlocks₁₁.adjugate * (shiftPoly M p).toBlocks₁₂ →
    PolyConcl M p

/-- From the polynomial decomposition to coefficient arrays and commutative ranks. -/
def stmt_decomp_of_poly : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) (r c b : ℕ)
    (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F),
    PolyConcl M p → DecompConcl M p

/-- The decomposition step: from `M(p) = diag(I_r, 0)` and the bordered-determinant identity. -/
def stmt_decomp : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) (r c b : ℕ)
    (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F),
    evalAt M p = Matrix.fromBlocks 1 0 0 0 →
    (shiftPoly M p).toBlocks₁₁.det • (shiftPoly M p).toBlocks₂₂ =
        (shiftPoly M p).toBlocks₂₁ * (shiftPoly M p).toBlocks₁₁.adjugate * (shiftPoly M p).toBlocks₁₂ →
    DecompConcl M p

/-- The counting step: rows `1, …, r` and columns `1, …, r` cost `2r` outer products; each `C_S Q_S` costs at most
`r`, `C_{i} Q_{i}` at most `PR(C_{i}) = ncrk(C_{i}) ≤ M(crk C_{i})` and `C_{[d]∖{i}} B_{i}` at most
`M(crk B_{i})`. -/
def stmt_account : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) (r c b : ℕ)
    (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F),
    DecompConcl M p →
      (d = 2 → partitionRank M ≤ 4 * r - deltaM r) ∧ (3 ≤ d → partitionRank M ≤ 2 ^ d * r - d * deltaM r)

end PrUb
end MLNC
