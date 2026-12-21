import MLNC.Spec

/-!
# Theorem 1.1(1): `rank_F Φ(M) ≤ PR_F(M) · ∏_i k_i`

Write `K = ∏_i (Fin k_i)` for the index set of the blocks. For a partition-rank-`1` matrix
`P_{αβ}(j) = u_α(j|_S) v_β(j|_{S̄})` the blow-up factors as `Φ(P) = Ũ Ṽ` through `K`
(`blowup_eq_of_pr1`), where

* `Ũ((α, r), m) = ∑_{x} u_α(x) ∏_{i ∈ S} (T_{i,x_i})_{r_i m_i} ∏_{i ∉ S} [r_i = m_i]` (`leftM`),
* `Ṽ(m, (β, c)) = ∑_{y} v_β(y) ∏_{i ∈ S} [m_i = c_i] ∏_{i ∉ S} (T_{i,y_i})_{m_i c_i}` (`rightM`).

Indeed `∑_m ∏_i a_i(m_i) b_i(m_i) = ∏_i ∑_μ a_i(μ) b_i(μ)`, and for each `i` the sum over `μ` collapses to
`(T_{i,j_i})_{r_i c_i}` with `j = (x, y)` (`sum_left_right`); the splitting `j ↦ (j|_S, j|_{S̄})` is a bijection.
For `M = ∑_{l < R} P_l` the blow-up is additive (`blowup_sum`), so stacking the factors gives
`Φ(M) = U V` through `Fin R × K` and `rank Φ(M) ≤ R · ∏_i k_i` (`rank_le_of_decomp`). Every `M` is the sum of its
rows, each of partition rank `1` with `S = ∅` (`rowDecomp`), so `PR_F(M)` is attained.
-/

namespace MLNC

open Matrix Finset
open scoped BigOperators

namespace Blowup

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} {α β : Type} [Fintype α] [Fintype β] {k : Fin d → ℕ}

/-- The block index set `∏_i Fin k_i`. -/
abbrev KI (k : Fin d → ℕ) := (i : Fin d) → Fin (k i)

/-- Monomials in the modes of `S`. -/
abbrev XS (n : Fin d → ℕ) (S : Finset (Fin d)) := (i : {i // i ∈ S}) → Fin (n i)

/-- Monomials in the modes outside `S`. -/
abbrev YS (n : Fin d → ℕ) (S : Finset (Fin d)) := (i : {i // i ∉ S}) → Fin (n i)

/-- The `(r, m)` entry of `Φ_S(x) = ⊗_{i ∈ S} T_{i,x_i} ⊗ ⊗_{i ∉ S} I`. -/
def leftF (S : Finset (Fin d)) (T : (i : Fin d) → Fin (n i) → Matrix (Fin (k i)) (Fin (k i)) F) (x : XS n S)
    (r m : KI k) : F :=
  ∏ i, if h : i ∈ S then T i (x ⟨i, h⟩) (r i) (m i) else if r i = m i then 1 else 0

/-- The `(m, c)` entry of `Φ_{S̄}(y) = ⊗_{i ∈ S} I ⊗ ⊗_{i ∉ S} T_{i,y_i}`. -/
def rightF (S : Finset (Fin d)) (T : (i : Fin d) → Fin (n i) → Matrix (Fin (k i)) (Fin (k i)) F) (y : YS n S)
    (m c : KI k) : F :=
  ∏ i, if h : i ∈ S then (if m i = c i then 1 else 0) else T i (y ⟨i, h⟩) (m i) (c i)

/-- The mode-`i` factor of `leftF · rightF`. -/
def modeF (S : Finset (Fin d)) (T : (i : Fin d) → Fin (n i) → Matrix (Fin (k i)) (Fin (k i)) F) (x : XS n S)
    (y : YS n S) (r c : KI k) (i : Fin d) (μ : Fin (k i)) : F :=
  (if h : i ∈ S then T i (x ⟨i, h⟩) (r i) μ else if r i = μ then 1 else 0) *
    (if h : i ∈ S then (if μ = c i then 1 else 0) else T i (y ⟨i, h⟩) μ (c i))

theorem left_mul_right (S : Finset (Fin d)) (T : (i : Fin d) → Fin (n i) → Matrix (Fin (k i)) (Fin (k i)) F)
    (x : XS n S) (y : YS n S) (r m c : KI k) :
    leftF S T x r m * rightF S T y m c = ∏ i, modeF S T x y r c i (m i) := by
  unfold leftF rightF modeF
  rw [← Finset.prod_mul_distrib]

theorem sum_modeF (S : Finset (Fin d)) (T : (i : Fin d) → Fin (n i) → Matrix (Fin (k i)) (Fin (k i)) F)
    (x : XS n S) (y : YS n S) (r c : KI k) (i : Fin d) :
    ∑ μ, modeF S T x y r c i μ = T i (if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩) (r i) (c i) := by
  unfold modeF
  by_cases h : i ∈ S <;> simp [h]

/-- `(Φ_S(x) Φ_{S̄}(y))_{rc} = (⊗_i T_{i,j_i})_{rc}` for the monomial `j` with `j|_S = x`, `j|_{S̄} = y`. -/
theorem sum_left_right (S : Finset (Fin d)) (T : (i : Fin d) → Fin (n i) → Matrix (Fin (k i)) (Fin (k i)) F)
    (x : XS n S) (y : YS n S) (r c : KI k) :
    ∑ m : KI k, leftF S T x r m * rightF S T y m c =
      ∏ i, T i (if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩) (r i) (c i) := by
  calc ∑ m : KI k, leftF S T x r m * rightF S T y m c = ∑ m : KI k, ∏ i, modeF S T x y r c i (m i) :=
        Finset.sum_congr rfl fun m _ => left_mul_right S T x y r m c
    _ = ∏ i, ∑ μ, modeF S T x y r c i μ := (Fintype.prod_sum _).symm
    _ = _ := Finset.prod_congr rfl fun i _ => sum_modeF S T x y r c i

/-- The block column `Ũ`, with `α`-th block `Φ_S(u_α)`. -/
def leftM (S : Finset (Fin d)) (T : (i : Fin d) → Fin (n i) → Matrix (Fin (k i)) (Fin (k i)) F)
    (u : α → XS n S → F) : Matrix (α × KI k) (KI k) F :=
  fun ar m => ∑ x, u ar.1 x * leftF S T x ar.2 m

/-- The block row `Ṽ`, with `β`-th block `Φ_{S̄}(v_β)`. -/
def rightM (S : Finset (Fin d)) (T : (i : Fin d) → Fin (n i) → Matrix (Fin (k i)) (Fin (k i)) F)
    (v : β → YS n S → F) : Matrix (KI k) (β × KI k) F :=
  fun m bc => ∑ y, v bc.1 y * rightF S T y m bc.2

omit [Fintype α] [Fintype β] in
/-- `Φ(u vᵀ) = Ũ Ṽ`. -/
theorem blowup_eq_of_pr1 (P : MdMatrix F n α β) (k : Fin d → ℕ)
    (T : (i : Fin d) → Fin (n i) → Matrix (Fin (k i)) (Fin (k i)) F) (S : Finset (Fin d)) (u : α → XS n S → F)
    (v : β → YS n S → F) (huv : ∀ a b j, P a b j = u a (fun i => j i) * v b (fun i => j i)) :
    blowup P k T = leftM S T u * rightM S T v := by
  ext ⟨a, r⟩ ⟨b, c⟩
  show ∑ j, P a b j * ∏ i, T i (j i) (r i) (c i) =
    ∑ m, (∑ x, u a x * leftF S T x r m) * (∑ y, v b y * rightF S T y m c)
  calc ∑ j, P a b j * ∏ i, T i (j i) (r i) (c i)
      = ∑ p : XS n S × YS n S,
          u a p.1 * v b p.2 * ∏ i, T i (if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩) (r i) (c i) := by
        refine Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ S) fun i => Fin (n i)) _ _ fun j => ?_
        show P a b j * ∏ i, T i (j i) (r i) (c i) =
          u a (fun i => j i) * v b (fun i => j i) * ∏ i, T i (if h : i ∈ S then j i else j i) (r i) (c i)
        rw [huv]
        simp only [dite_eq_ite, ite_self]
    _ = ∑ p : XS n S × YS n S, u a p.1 * v b p.2 * ∑ m, leftF S T p.1 r m * rightF S T p.2 m c :=
        Finset.sum_congr rfl fun p _ => by rw [sum_left_right S T p.1 p.2 r c]
    _ = ∑ p : XS n S × YS n S, ∑ m, (u a p.1 * leftF S T p.1 r m) * (v b p.2 * rightF S T p.2 m c) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    _ = ∑ m, ∑ p : XS n S × YS n S, (u a p.1 * leftF S T p.1 r m) * (v b p.2 * rightF S T p.2 m c) :=
        Finset.sum_comm
    _ = ∑ m, (∑ x, u a x * leftF S T x r m) * (∑ y, v b y * rightF S T y m c) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Fintype.sum_mul_sum, Fintype.sum_prod_type]

omit [Fintype α] [Fintype β] in
/-- The blow-up is additive. -/
theorem blowup_sum {R : ℕ} (P : Fin R → MdMatrix F n α β) (k : Fin d → ℕ)
    (T : (i : Fin d) → Fin (n i) → Matrix (Fin (k i)) (Fin (k i)) F) :
    blowup (∑ l, P l) k T = ∑ l, blowup (P l) k T := by
  ext ar bc
  simp only [blowup, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

omit [Fintype α] in
/-- A sum of `R` partition-rank-`1` matrices has blow-up of rank at most `R ∏_i k_i`. -/
theorem rank_le_of_decomp {R : ℕ} (P : Fin R → MdMatrix F n α β) (hP : ∀ l, IsPR1 (P l)) (k : Fin d → ℕ)
    (T : (i : Fin d) → Fin (n i) → Matrix (Fin (k i)) (Fin (k i)) F) :
    (blowup (∑ l, P l) k T).rank ≤ R * ∏ i, k i := by
  choose S u v huv using hP
  let U : Matrix (α × KI k) (Fin R × KI k) F := fun ar lm => leftM (S lm.1) T (u lm.1) ar lm.2
  let V : Matrix (Fin R × KI k) (β × KI k) F := fun lm bc => rightM (S lm.1) T (v lm.1) lm.2 bc
  have hUV : blowup (∑ l, P l) k T = U * V := by
    rw [blowup_sum]
    ext ar bc
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := blowup_eq_of_pr1 (P l) k T (S l) (u l) (v l) (huv l)
    exact congrFun (congrFun h ar) bc
  rw [hUV]
  calc (U * V).rank ≤ V.rank := Matrix.rank_mul_le_right U V
    _ ≤ Fintype.card (Fin R × KI k) := Matrix.rank_le_card_height V
    _ = R * ∏ i, k i := by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]

omit [Fintype β] in
/-- Every `ℳ_d`-matrix is the sum of its `|α|` rows, each of partition rank at most `1` (with `S = ∅`). -/
theorem rowDecomp [DecidableEq α] (M : MdMatrix F n α β) :
    ∃ P : Fin (Fintype.card α) → MdMatrix F n α β, (∀ l, IsPR1 (P l)) ∧ M = ∑ l, P l := by
  let e := (Fintype.equivFin α).symm
  refine ⟨fun l a b j => if a = e l then M a b j else 0, fun l => ?_, ?_⟩
  · refine ⟨∅, fun a _ => if a = e l then 1 else 0, fun b y => M (e l) b fun i => y ⟨i, Finset.notMem_empty i⟩,
      fun a b j => ?_⟩
    by_cases h : a = e l
    · subst h
      simp
    · simp [h]
  · funext a b j
    simp only [Finset.sum_apply]
    rw [Equiv.sum_comp e (fun a' => if a = a' then M a b j else 0), Finset.sum_ite_eq]
    simp

end Blowup

open Blowup in
/-- **Theorem 1.1(1)** (`thm:tight-2d`): `rank_F(Φ(M)) ≤ PR_F(M) · ∏_i k_i`. -/
theorem thm_blowup : stmt_thm_blowup := by
  intro F _ d n α β _ _ _ _ M k T
  have hne : {R | ∃ P : Fin R → MdMatrix F n α β, (∀ l, IsPR1 (P l)) ∧ M = ∑ l, P l}.Nonempty :=
    ⟨Fintype.card α, rowDecomp M⟩
  obtain ⟨P, hP, hM⟩ := Nat.sInf_mem hne
  have h := rank_le_of_decomp P hP k T
  rw [← hM] at h
  exact h

end MLNC
