import MLNC.PrIface
import MLNC.FieldInv
import MLNC.Popcount
import MLNC.PopcountF

/-!
# Theorem 1.3(2): the counting step

Given the decomposition `DecompConcl M p` of `M` (rows `Fin r ⊕ Fin c`, columns `Fin r ⊕ Fin b`), write
`M = R + C + ∑_{∅ ≠ S ⊊ [d]} T_S`, where `R` keeps the rows `inl k`, `C` keeps the entries `(inr k, inl m)` and
`T_S(inr k, inr l) = ∑_m C_S(k, m) Q_S(m, l)` (`padT`). Partition rank is subadditive (`pr_add`, `pr_sum`);
`PR(R), PR(C), PR(T_S) ≤ r` (`pr_partR_le`, `pr_partC_le`, `pr_padT_le`). A decomposition of the one-mode block
`C_{i}` (resp. `B_{i}`) into partition-rank-`1` terms lifts to one of `T_{i}` (resp. `T_{[d] ∖ {i}}`)
(`pr_padT_left`, `pr_padT_right`), and `PR(C_{i}) = ncrk_{F̄}(C_{i}) ≤ M(crk C_{i})` (`pr_le_Mmax`). The
combinatorics of the nonempty proper subsets of `[d]` gives the bound (`sum_bound_d2`, `sum_bound_d3`).
-/

namespace MLNC
namespace PrUb

open Finset

section General

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} {α β : Type}

/-- The partition-rank-`1` array `u vᵀ` of type `S`. -/
noncomputable def pr1 (S : Finset (Fin d)) (u : α → ((i : {i // i ∈ S}) → Fin (n i)) → F)
    (v : β → ((i : {i // i ∉ S}) → Fin (n i)) → F) : MdMatrix F n α β :=
  fun a b j => u a (fun i => j i) * v b (fun i => j i)

theorem isPR1_pr1 (S : Finset (Fin d)) (u : α → ((i : {i // i ∈ S}) → Fin (n i)) → F)
    (v : β → ((i : {i // i ∉ S}) → Fin (n i)) → F) : IsPR1 (pr1 S u v) :=
  ⟨S, u, v, fun _ _ _ => rfl⟩

theorem pr_le_of_decomp {M : MdMatrix F n α β} {R : ℕ} (P : Fin R → MdMatrix F n α β)
    (hP : ∀ l, IsPR1 (P l)) (hM : M = ∑ l, P l) : partitionRank M ≤ R :=
  Nat.sInf_le ⟨P, hP, hM⟩

theorem exists_decomp [Fintype α] (M : MdMatrix F n α β) :
    ∃ P : Fin (partitionRank M) → MdMatrix F n α β, (∀ l, IsPR1 (P l)) ∧ M = ∑ l, P l := by
  classical
  have hne : {R | ∃ P : Fin R → MdMatrix F n α β, (∀ l, IsPR1 (P l)) ∧ M = ∑ l, P l}.Nonempty :=
    ⟨Fintype.card α, Blowup.rowDecomp M⟩
  exact Nat.sInf_mem hne

theorem pr_add [Fintype α] (M N : MdMatrix F n α β) :
    partitionRank (M + N) ≤ partitionRank M + partitionRank N := by
  obtain ⟨P, hP, hM⟩ := exists_decomp M
  obtain ⟨P', hP', hN⟩ := exists_decomp N
  refine pr_le_of_decomp (Fin.append P P') (fun l => ?_) ?_
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [Fin.append_left]
      exact hP l
    · rw [Fin.append_right]
      exact hP' l
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact congrArg₂ (· + ·) hM hN

theorem pr_zero : partitionRank (0 : MdMatrix F n α β) = 0 :=
  Nat.le_zero.mp (pr_le_of_decomp (R := 0) (fun l => l.elim0) (fun l => l.elim0) (Fin.sum_univ_zero _).symm)

theorem pr_sum [Fintype α] {ι : Type} (s : Finset ι) (f : ι → MdMatrix F n α β) :
    partitionRank (∑ x ∈ s, f x) ≤ ∑ x ∈ s, partitionRank (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pr_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (pr_add _ _).trans (Nat.add_le_add_left ih _)

end General

section Pad

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} {r : ℕ} {γ δ ρ σ : Type}

/-- The zero-padded contraction `T(inr k, inr l) = ∑_m G(k, m)(x_S) H(m, l)(x_{[d] ∖ S})`, zero elsewhere. -/
noncomputable def padT (S : Finset (Fin d)) (G : γ → Fin r → ((i : {i // i ∈ S}) → Fin (n i)) → F)
    (H : Fin r → δ → ((i : {i // i ∉ S}) → Fin (n i)) → F) : MdMatrix F n (ρ ⊕ γ) (σ ⊕ δ) :=
  fun a b j => Sum.elim (fun _ => 0) (fun k => Sum.elim (fun _ => 0) (fun l =>
    ∑ m, G k m (fun i => j i) * H m l (fun i => j i)) b) a

theorem padT_inl (S : Finset (Fin d)) (G : γ → Fin r → ((i : {i // i ∈ S}) → Fin (n i)) → F)
    (H : Fin r → δ → ((i : {i // i ∉ S}) → Fin (n i)) → F) (a : ρ) (b : σ ⊕ δ)
    (j : (i : Fin d) → Fin (n i)) : padT S G H (Sum.inl a) b j = 0 := rfl

theorem padT_inr_inl (S : Finset (Fin d)) (G : γ → Fin r → ((i : {i // i ∈ S}) → Fin (n i)) → F)
    (H : Fin r → δ → ((i : {i // i ∉ S}) → Fin (n i)) → F) (k : γ) (b : σ)
    (j : (i : Fin d) → Fin (n i)) : padT (ρ := ρ) S G H (Sum.inr k) (Sum.inl b) j = 0 := rfl

theorem padT_inr_inr (S : Finset (Fin d)) (G : γ → Fin r → ((i : {i // i ∈ S}) → Fin (n i)) → F)
    (H : Fin r → δ → ((i : {i // i ∉ S}) → Fin (n i)) → F) (k : γ) (l : δ)
    (j : (i : Fin d) → Fin (n i)) :
    padT (ρ := ρ) (σ := σ) S G H (Sum.inr k) (Sum.inr l) j =
      ∑ m, G k m (fun i => j i) * H m l (fun i => j i) := rfl

/-- `PR(T_S) ≤ r`: one outer product of type `S` for each `m`. -/
theorem pr_padT_le (S : Finset (Fin d)) (G : γ → Fin r → ((i : {i // i ∈ S}) → Fin (n i)) → F)
    (H : Fin r → δ → ((i : {i // i ∉ S}) → Fin (n i)) → F) :
    partitionRank (padT (ρ := ρ) (σ := σ) S G H) ≤ r := by
  refine pr_le_of_decomp (fun m => pr1 S (fun a js => Sum.elim (fun _ => 0) (fun k => G k m js) a)
    (fun b y => Sum.elim (fun _ => 0) (fun l => H m l y) b)) (fun m => isPR1_pr1 _ _ _) ?_
  funext a b j
  simp only [Finset.sum_apply]
  rcases a with a | k <;> rcases b with b | l <;> simp [padT_inl, padT_inr_inl, padT_inr_inr, pr1]

/-- Lift of a one-mode partition-rank-`1` term `u0(x) v0ᵀ` or `u0 v0(x)ᵀ` of the left factor of `T_{i}`. -/
noncomputable def liftL (i : Fin d) (S0 : Finset (Fin 1)) (u0 : γ → ((i' : {i' // i' ∈ S0}) → Fin (n i)) → F)
    (v0 : Fin r → ((i' : {i' // i' ∉ S0}) → Fin (n i)) → F)
    (H : Fin r → δ → ((i' : {i' // i' ∉ ({i} : Finset (Fin d))}) → Fin (n i')) → F) :
    MdMatrix F n (ρ ⊕ γ) (σ ⊕ δ) :=
  if h : (0 : Fin 1) ∈ S0 then
    pr1 {i} (fun a js => Sum.elim (fun _ => 0)
        (fun k => u0 k (fun _ => js ⟨i, Finset.mem_singleton_self i⟩)) a)
      (fun b y => Sum.elim (fun _ => 0)
        (fun l => ∑ m, v0 m (FieldInv.elimOut (n := fun _ : Fin 1 => n i) h) * H m l y) b)
  else
    pr1 ∅ (fun a _ => Sum.elim (fun _ => 0)
        (fun k => u0 k (FieldInv.elimIn (n := fun _ : Fin 1 => n i) h)) a)
      (fun b y => Sum.elim (fun _ => 0) (fun l => ∑ m, v0 m (fun _ => y ⟨i, Finset.notMem_empty i⟩) *
        H m l (fun i' => y ⟨i'.1, Finset.notMem_empty _⟩)) b)

theorem isPR1_liftL (i : Fin d) (S0 : Finset (Fin 1))
    (u0 : γ → ((i' : {i' // i' ∈ S0}) → Fin (n i)) → F) (v0 : Fin r → ((i' : {i' // i' ∉ S0}) → Fin (n i)) → F)
    (H : Fin r → δ → ((i' : {i' // i' ∉ ({i} : Finset (Fin d))}) → Fin (n i')) → F) :
    IsPR1 (liftL (ρ := ρ) (σ := σ) i S0 u0 v0 H) := by
  unfold liftL
  by_cases h : (0 : Fin 1) ∈ S0
  · rw [dite_eq_left h]
    exact isPR1_pr1 _ _ _
  · rw [dite_eq_right h]
    exact isPR1_pr1 _ _ _

theorem liftL_inl (i : Fin d) (S0 : Finset (Fin 1))
    (u0 : γ → ((i' : {i' // i' ∈ S0}) → Fin (n i)) → F) (v0 : Fin r → ((i' : {i' // i' ∉ S0}) → Fin (n i)) → F)
    (H : Fin r → δ → ((i' : {i' // i' ∉ ({i} : Finset (Fin d))}) → Fin (n i')) → F) (a : ρ) (b : σ ⊕ δ)
    (j : (i : Fin d) → Fin (n i)) : liftL i S0 u0 v0 H (Sum.inl a) b j = 0 := by
  unfold liftL
  by_cases h : (0 : Fin 1) ∈ S0
  · rw [dite_eq_left h]
    simp [pr1]
  · rw [dite_eq_right h]
    simp [pr1]

theorem liftL_inr_inl (i : Fin d) (S0 : Finset (Fin 1))
    (u0 : γ → ((i' : {i' // i' ∈ S0}) → Fin (n i)) → F) (v0 : Fin r → ((i' : {i' // i' ∉ S0}) → Fin (n i)) → F)
    (H : Fin r → δ → ((i' : {i' // i' ∉ ({i} : Finset (Fin d))}) → Fin (n i')) → F) (k : γ) (b : σ)
    (j : (i : Fin d) → Fin (n i)) : liftL (ρ := ρ) i S0 u0 v0 H (Sum.inr k) (Sum.inl b) j = 0 := by
  unfold liftL
  by_cases h : (0 : Fin 1) ∈ S0
  · rw [dite_eq_left h]
    simp [pr1]
  · rw [dite_eq_right h]
    simp [pr1]

theorem liftL_inr_inr (i : Fin d) (S0 : Finset (Fin 1))
    (u0 : γ → ((i' : {i' // i' ∈ S0}) → Fin (n i)) → F) (v0 : Fin r → ((i' : {i' // i' ∉ S0}) → Fin (n i)) → F)
    (H : Fin r → δ → ((i' : {i' // i' ∉ ({i} : Finset (Fin d))}) → Fin (n i')) → F) (k : γ) (l : δ)
    (j : (i : Fin d) → Fin (n i)) :
    liftL (ρ := ρ) (σ := σ) i S0 u0 v0 H (Sum.inr k) (Sum.inr l) j =
      ∑ m, u0 k (fun _ => j i) * v0 m (fun _ => j i) * H m l (fun i' => j i') := by
  unfold liftL
  by_cases h : (0 : Fin 1) ∈ S0
  · rw [dite_eq_left h]
    simp only [pr1, Sum.elim_inr]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← FieldInv.eq_elimOut (n := fun _ : Fin 1 => n i) h (fun _ => j i)]
    ring
  · rw [dite_eq_right h]
    simp only [pr1, Sum.elim_inr]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← FieldInv.eq_elimIn (n := fun _ : Fin 1 => n i) h (fun _ => j i)]
    ring

/-- Lift of a one-mode partition-rank-`1` term of the right factor of `T_{[d] ∖ {i}}`. -/
noncomputable def liftR (i : Fin d) (S0 : Finset (Fin 1))
    (u0 : Fin r → ((i' : {i' // i' ∈ S0}) → Fin (n i)) → F) (v0 : δ → ((i' : {i' // i' ∉ S0}) → Fin (n i)) → F)
    (G : γ → Fin r → ((i' : {i' // i' ∈ (univ.erase i : Finset (Fin d))}) → Fin (n i')) → F) :
    MdMatrix F n (ρ ⊕ γ) (σ ⊕ δ) :=
  if h : (0 : Fin 1) ∈ S0 then
    pr1 univ (fun a js => Sum.elim (fun _ => 0) (fun k => ∑ m, G k m (fun i' => js ⟨i'.1, Finset.mem_univ _⟩) *
        u0 m (fun _ => js ⟨i, Finset.mem_univ i⟩)) a)
      (fun b _ => Sum.elim (fun _ => 0) (fun l => v0 l (FieldInv.elimOut (n := fun _ : Fin 1 => n i) h)) b)
  else
    pr1 (univ.erase i) (fun a js => Sum.elim (fun _ => 0) (fun k => ∑ m, G k m js *
        u0 m (FieldInv.elimIn (n := fun _ : Fin 1 => n i) h)) a)
      (fun b y => Sum.elim (fun _ => 0) (fun l => v0 l (fun _ => y ⟨i, Finset.notMem_erase i univ⟩)) b)

theorem isPR1_liftR (i : Fin d) (S0 : Finset (Fin 1))
    (u0 : Fin r → ((i' : {i' // i' ∈ S0}) → Fin (n i)) → F) (v0 : δ → ((i' : {i' // i' ∉ S0}) → Fin (n i)) → F)
    (G : γ → Fin r → ((i' : {i' // i' ∈ (univ.erase i : Finset (Fin d))}) → Fin (n i')) → F) :
    IsPR1 (liftR (ρ := ρ) (σ := σ) i S0 u0 v0 G) := by
  unfold liftR
  by_cases h : (0 : Fin 1) ∈ S0
  · rw [dite_eq_left h]
    exact isPR1_pr1 _ _ _
  · rw [dite_eq_right h]
    exact isPR1_pr1 _ _ _

theorem liftR_inl (i : Fin d) (S0 : Finset (Fin 1))
    (u0 : Fin r → ((i' : {i' // i' ∈ S0}) → Fin (n i)) → F) (v0 : δ → ((i' : {i' // i' ∉ S0}) → Fin (n i)) → F)
    (G : γ → Fin r → ((i' : {i' // i' ∈ (univ.erase i : Finset (Fin d))}) → Fin (n i')) → F) (a : ρ)
    (b : σ ⊕ δ) (j : (i : Fin d) → Fin (n i)) : liftR i S0 u0 v0 G (Sum.inl a) b j = 0 := by
  unfold liftR
  by_cases h : (0 : Fin 1) ∈ S0
  · rw [dite_eq_left h]
    simp [pr1]
  · rw [dite_eq_right h]
    simp [pr1]

theorem liftR_inr_inl (i : Fin d) (S0 : Finset (Fin 1))
    (u0 : Fin r → ((i' : {i' // i' ∈ S0}) → Fin (n i)) → F) (v0 : δ → ((i' : {i' // i' ∉ S0}) → Fin (n i)) → F)
    (G : γ → Fin r → ((i' : {i' // i' ∈ (univ.erase i : Finset (Fin d))}) → Fin (n i')) → F) (k : γ)
    (b : σ) (j : (i : Fin d) → Fin (n i)) : liftR (ρ := ρ) i S0 u0 v0 G (Sum.inr k) (Sum.inl b) j = 0 := by
  unfold liftR
  by_cases h : (0 : Fin 1) ∈ S0
  · rw [dite_eq_left h]
    simp [pr1]
  · rw [dite_eq_right h]
    simp [pr1]

theorem liftR_inr_inr (i : Fin d) (S0 : Finset (Fin 1))
    (u0 : Fin r → ((i' : {i' // i' ∈ S0}) → Fin (n i)) → F) (v0 : δ → ((i' : {i' // i' ∉ S0}) → Fin (n i)) → F)
    (G : γ → Fin r → ((i' : {i' // i' ∈ (univ.erase i : Finset (Fin d))}) → Fin (n i')) → F) (k : γ)
    (l : δ) (j : (i : Fin d) → Fin (n i)) :
    liftR (ρ := ρ) (σ := σ) i S0 u0 v0 G (Sum.inr k) (Sum.inr l) j =
      ∑ m, G k m (fun i' => j i') * (u0 m (fun _ => j i) * v0 l (fun _ => j i)) := by
  unfold liftR
  by_cases h : (0 : Fin 1) ∈ S0
  · rw [dite_eq_left h]
    simp only [pr1, Sum.elim_inr]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← FieldInv.eq_elimOut (n := fun _ : Fin 1 => n i) h (fun _ => j i)]
    ring
  · rw [dite_eq_right h]
    simp only [pr1, Sum.elim_inr]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← FieldInv.eq_elimIn (n := fun _ : Fin 1 => n i) h (fun _ => j i)]
    ring

theorem pr_padT_left_aux (i : Fin d) {R : ℕ} (S : Fin R → Finset (Fin 1))
    (u : (t : Fin R) → γ → ((i' : {i' // i' ∈ S t}) → Fin (n i)) → F)
    (v : (t : Fin R) → Fin r → ((i' : {i' // i' ∉ S t}) → Fin (n i)) → F)
    (G : γ → Fin r → ((i' : {i' // i' ∈ ({i} : Finset (Fin d))}) → Fin (n i')) → F)
    (hG : ∀ k m js, G k m js = ∑ t, u t k (fun _ => js ⟨i, Finset.mem_singleton_self i⟩) *
      v t m (fun _ => js ⟨i, Finset.mem_singleton_self i⟩))
    (H : Fin r → δ → ((i' : {i' // i' ∉ ({i} : Finset (Fin d))}) → Fin (n i')) → F) :
    partitionRank (padT (ρ := ρ) (σ := σ) {i} G H) ≤ R := by
  refine pr_le_of_decomp (fun t => liftL (ρ := ρ) (σ := σ) i (S t) (u t) (v t) H)
    (fun t => isPR1_liftL _ _ _ _ _) ?_
  funext a b j
  simp only [Finset.sum_apply]
  rcases a with a | k
  · simp only [padT_inl, liftL_inl, Finset.sum_const_zero]
  rcases b with b | l
  · simp only [padT_inr_inl, liftL_inr_inl, Finset.sum_const_zero]
  simp only [padT_inr_inr, liftL_inr_inr, hG, Finset.sum_mul]
  exact Finset.sum_comm

/-- `PR(T_{i}) ≤ PR(X)` when the left factor of `T_{i}` is the one-mode matrix `X`. -/
theorem pr_padT_left [Fintype γ] (i : Fin d) (X : MdMatrix F (fun _ : Fin 1 => n i) γ (Fin r))
    (G : γ → Fin r → ((i' : {i' // i' ∈ ({i} : Finset (Fin d))}) → Fin (n i')) → F)
    (hG : ∀ k m js, G k m js = X k m (fun _ => js ⟨i, Finset.mem_singleton_self i⟩))
    (H : Fin r → δ → ((i' : {i' // i' ∉ ({i} : Finset (Fin d))}) → Fin (n i')) → F) :
    partitionRank (padT (ρ := ρ) (σ := σ) {i} G H) ≤ partitionRank X := by
  obtain ⟨P, hP, hX⟩ := exists_decomp X
  choose S u v huv using hP
  refine pr_padT_left_aux i S u v G (fun k m js => ?_) H
  rw [hG]
  have e1 := congrFun (congrFun (congrFun hX k) m) (fun _ => js ⟨i, Finset.mem_singleton_self i⟩)
  rw [e1]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun t _ => huv t k m _

theorem pr_padT_right_aux (i : Fin d) {R : ℕ} (S : Fin R → Finset (Fin 1))
    (u : (t : Fin R) → Fin r → ((i' : {i' // i' ∈ S t}) → Fin (n i)) → F)
    (v : (t : Fin R) → δ → ((i' : {i' // i' ∉ S t}) → Fin (n i)) → F)
    (G : γ → Fin r → ((i' : {i' // i' ∈ (univ.erase i : Finset (Fin d))}) → Fin (n i')) → F)
    (H : Fin r → δ → ((i' : {i' // i' ∉ (univ.erase i : Finset (Fin d))}) → Fin (n i')) → F)
    (hH : ∀ m l y, H m l y = ∑ t, u t m (fun _ => y ⟨i, Finset.notMem_erase i univ⟩) *
      v t l (fun _ => y ⟨i, Finset.notMem_erase i univ⟩)) :
    partitionRank (padT (ρ := ρ) (σ := σ) (univ.erase i) G H) ≤ R := by
  refine pr_le_of_decomp (fun t => liftR (ρ := ρ) (σ := σ) i (S t) (u t) (v t) G)
    (fun t => isPR1_liftR _ _ _ _ _) ?_
  funext a b j
  simp only [Finset.sum_apply]
  rcases a with a | k
  · simp only [padT_inl, liftR_inl, Finset.sum_const_zero]
  rcases b with b | l
  · simp only [padT_inr_inl, liftR_inr_inl, Finset.sum_const_zero]
  simp only [padT_inr_inr, liftR_inr_inr, hH, Finset.mul_sum]
  exact Finset.sum_comm

/-- `PR(T_{[d] ∖ {i}}) ≤ PR(X)` when the right factor of `T_{[d] ∖ {i}}` is the one-mode matrix `X`. -/
theorem pr_padT_right (i : Fin d) (X : MdMatrix F (fun _ : Fin 1 => n i) (Fin r) δ)
    (G : γ → Fin r → ((i' : {i' // i' ∈ (univ.erase i : Finset (Fin d))}) → Fin (n i')) → F)
    (H : Fin r → δ → ((i' : {i' // i' ∉ (univ.erase i : Finset (Fin d))}) → Fin (n i')) → F)
    (hH : ∀ m l y, H m l y = X m l (fun _ => y ⟨i, Finset.notMem_erase i univ⟩)) :
    partitionRank (padT (ρ := ρ) (σ := σ) (univ.erase i) G H) ≤ partitionRank X := by
  obtain ⟨P, hP, hX⟩ := exists_decomp X
  choose S u v huv using hP
  refine pr_padT_right_aux i S u v G H (fun m l y => ?_)
  rw [hH]
  have e1 := congrFun (congrFun (congrFun hX m) l) (fun _ => y ⟨i, Finset.notMem_erase i univ⟩)
  rw [e1]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun t _ => huv t m l _

end Pad

section Parts

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} {r c b : ℕ}

/-- The rows `inl k` of `M`. -/
noncomputable def partR (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) :
    MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) :=
  fun a β j => Sum.elim (fun k => M (Sum.inl k) β j) (fun _ => 0) a

/-- The entries `(inr k, inl m)` of `M`. -/
noncomputable def partC (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) :
    MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) :=
  fun a β j => Sum.elim (fun _ => 0) (fun k => Sum.elim (fun m => M (Sum.inr k) (Sum.inl m) j) (fun _ => 0) β) a

theorem pr_partR_le (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) : partitionRank (partR M) ≤ r := by
  classical
  refine pr_le_of_decomp (fun k => pr1 ∅ (fun a _ => if a = Sum.inl k then 1 else 0)
    (fun β y => M (Sum.inl k) β (fun i => y ⟨i, Finset.notMem_empty i⟩))) (fun k => isPR1_pr1 _ _ _) ?_
  funext a β j
  simp only [Finset.sum_apply, pr1]
  rcases a with k | k
  · simp [partR]
  · simp [partR]

theorem pr_partC_le (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) : partitionRank (partC M) ≤ r := by
  classical
  refine pr_le_of_decomp (fun m => pr1 univ
    (fun a x => Sum.elim (fun _ => 0) (fun k => M (Sum.inr k) (Sum.inl m) (fun i => x ⟨i, Finset.mem_univ i⟩)) a)
    (fun β _ => if β = Sum.inl m then 1 else 0)) (fun m => isPR1_pr1 _ _ _) ?_
  funext a β j
  simp only [Finset.sum_apply, pr1]
  rcases a with k | k <;> rcases β with m | l <;> simp [partC]

/-- `M = R + C + ∑_{∅ ≠ S ⊊ [d]} T_S`. -/
theorem decomp_eq (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F)
    (Q : (S : Finset (Fin d)) → Fin r → Fin b → ((i : {i // i ∉ S}) → Fin (n i)) → F)
    (hDec : ∀ (k : Fin c) (l : Fin b) (j : (i : Fin d) → Fin (n i)),
      M (Sum.inr k) (Sum.inr l) j = ∑ S ∈ univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ),
        ∑ m : Fin r, compS M p S (Sum.inr k) (Sum.inl m) (fun i => j i) * Q S m l (fun i => j i)) :
    M = partR M + partC M + ∑ S ∈ univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ),
      padT (ρ := Fin r) (σ := Fin r) S (fun k m js => compS M p S (Sum.inr k) (Sum.inl m) js) (Q S) := by
  funext a β j
  simp only [Pi.add_apply, Finset.sum_apply]
  rcases a with k | k
  · simp [partR, partC, padT_inl]
  rcases β with m | l
  · simp [partR, partC, padT_inr_inl]
  · simp only [partR, partC, padT_inr_inr, Sum.elim_inr, zero_add]
    exact hDec k l j

/-- `M_{{i}}` as an `S`-multilinear array for `S = {i}`. -/
theorem compS_singleton_js {α β : Type} (M : MdMatrix F n α β) (p : (i : Fin d) → Fin (n i) → F) (i : Fin d)
    (a : α) (b' : β) (js : (i' : {i' // i' ∈ ({i} : Finset (Fin d))}) → Fin (n i')) :
    compS M p {i} a b' js = comp1 M p i a b' (fun _ => js ⟨i, Finset.mem_singleton_self i⟩) := by
  unfold compS comp1
  have hf : univ.filter (· ∉ ({i} : Finset (Fin d))) = univ.erase i := by
    ext x
    simp
  rw [hf]
  refine Finset.sum_congr rfl fun j' _ => ite_cond_congr (propext ⟨fun h => h ⟨i, Finset.mem_singleton_self i⟩, ?_⟩)
  rintro h ⟨i', hi'⟩
  obtain rfl := Finset.mem_singleton.mp hi'
  exact h

/-- The cost of `T_S`. -/
noncomputable def costT (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F)
    (Q : (S : Finset (Fin d)) → Fin r → Fin b → ((i : {i // i ∉ S}) → Fin (n i)) → F) (S : Finset (Fin d)) : ℕ :=
  partitionRank (padT (ρ := Fin r) (σ := Fin r) S (fun k m js => compS M p S (Sum.inr k) (Sum.inl m) js) (Q S))

theorem costT_le_r (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F)
    (Q : (S : Finset (Fin d)) → Fin r → Fin b → ((i : {i // i ∉ S}) → Fin (n i)) → F) (S : Finset (Fin d)) :
    costT M p Q S ≤ r :=
  pr_padT_le _ _ _

theorem costT_single (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F)
    (Q : (S : Finset (Fin d)) → Fin r → Fin b → ((i : {i // i ∉ S}) → Fin (n i)) → F) (i : Fin d) :
    costT M p Q {i} ≤ partitionRank (blkC M p i) :=
  pr_padT_left i (blkC M p i) (fun k m js => compS M p {i} (Sum.inr k) (Sum.inl m) js)
    (fun k m js => compS_singleton_js M p i (Sum.inr k) (Sum.inl m) js) (Q {i})

theorem costT_erase (M : MdMatrix F n (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) (p : (i : Fin d) → Fin (n i) → F)
    (Q : (S : Finset (Fin d)) → Fin r → Fin b → ((i : {i // i ∉ S}) → Fin (n i)) → F)
    (hQB : ∀ (i : Fin d) (m : Fin r) (l : Fin b) (y : (i' : {i' // i' ∉ univ.erase i}) → Fin (n i')),
      Q (univ.erase i) m l y = blkB M p i m l (fun _ => y ⟨i, Finset.notMem_erase i univ⟩)) (i : Fin d) :
    costT M p Q (univ.erase i) ≤ partitionRank (blkB M p i) :=
  pr_padT_right i (blkB M p i) (fun k m js => compS M p (univ.erase i) (Sum.inr k) (Sum.inl m) js)
    (Q (univ.erase i)) (hQB i)

end Parts

/-- `PR(X) = ncrk_{F̄}(X) ≤ M(CR(X))` for a one-mode matrix `X`. -/
theorem pr_le_Mmax {F : Type} [Field F] {n0 : Fin 1 → ℕ} {c b : ℕ} (X : MdMatrix F n0 (Fin c) (Fin b)) :
    partitionRank X ≤ Mmax (commRank X) := by
  have hfi : partitionRank X = ncrkOver F (Set.range (coeffMats X)) ∧
      ncrkOver F (Set.range (coeffMats X)) = ncrkOver (AlgebraicClosure F) (Set.range (coeffMats X)) :=
    lem_field_invariance F n0 c b X
  rw [hfi.1.trans hfi.2]
  refine le_csSup ⟨2 * commRank X, ?_⟩ ⟨F, inferInstance, n0, c, b, X, rfl, rfl⟩
  rintro s ⟨K, hK, n', c', b', L, hL, rfl⟩
  have h := ncrk_popcount_of ncrk_popcount_inf K n' c' b' L
  rw [hL] at h
  omega

theorem deltaM_le (r : ℕ) : deltaM r ≤ 2 * r := Nat.sub_le _ _

/-- `min(r, M(x)) + min(r, M(y)) ≤ 2r − δ_M(r)` when `x + y ≤ r`. -/
theorem pair_le {r x y : ℕ} (h : x + y ≤ r) :
    min r (Mmax x) + min r (Mmax y) ≤ 2 * r - deltaM r := by
  have hmem : (x, y) ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
      (fun xy : ℕ × ℕ => xy.1 + xy.2 ≤ r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, h⟩
  have h1 : min r (Mmax x) + min r (Mmax y) ≤ _ :=
    Finset.le_sup (f := fun xy : ℕ × ℕ => min r (Mmax xy.1) + min r (Mmax xy.2)) hmem
  have h2 := Finset.sup_le (s := (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
      (fun xy : ℕ × ℕ => xy.1 + xy.2 ≤ r))
    (f := fun xy : ℕ × ℕ => min r (Mmax xy.1) + min r (Mmax xy.2)) (a := 2 * r) fun xy _ => by
      show min r (Mmax xy.1) + min r (Mmax xy.2) ≤ 2 * r
      have := min_le_left r (Mmax xy.1)
      have := min_le_left r (Mmax xy.2)
      omega
  unfold deltaM
  omega

theorem card_filt_le {d : ℕ} (hd : 1 ≤ d) :
    (univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ)).card ≤ 2 ^ d - 2 := by
  have hne : (univ : Finset (Fin d)) ≠ ∅ := by
    intro h
    have h1 := congrArg Finset.card h
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_empty] at h1
    omega
  have hsub : univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ) ⊆ (univ.erase ∅).erase univ := by
    intro S hS
    rw [Finset.mem_filter] at hS
    exact Finset.mem_erase.mpr ⟨hS.2.2, Finset.mem_erase.mpr ⟨hS.2.1, mem_univ S⟩⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, mem_univ _⟩),
    Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h1
  omega

/-- `d = 2`: the nonempty proper subsets are `{0}` and `{1} = [2] ∖ {0}`. -/
theorem sum_bound_d2 {d : ℕ} (hd : d = 2) (f : Finset (Fin d) → ℕ) (e : ℕ)
    (hpair : ∀ i, f {i} + f (univ.erase i) ≤ e) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ), f S ≤ e := by
  subst hd
  have hcu : (univ : Finset (Fin 2)).card = 2 := by rw [Finset.card_univ, Fintype.card_fin]
  have hne : ({0} : Finset (Fin 2)) ≠ univ.erase 0 := fun h =>
    Finset.notMem_erase (0 : Fin 2) univ (by rw [← h]; exact Finset.mem_singleton_self (0 : Fin 2))
  have hsub : ({{0}, univ.erase 0} : Finset (Finset (Fin 2))) ⊆
      univ.filter (fun S : Finset (Fin 2) => S ≠ ∅ ∧ S ≠ univ) := by
    intro S hS
    rw [Finset.mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hS with rfl | hS
    · refine ⟨Finset.singleton_ne_empty 0, fun h => ?_⟩
      have h1 := congrArg Finset.card h
      rw [Finset.card_singleton, hcu] at h1
      omega
    · rw [Finset.mem_singleton] at hS
      subst hS
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := congrArg Finset.card h
        rw [Finset.card_erase_of_mem (mem_univ (0 : Fin 2)), hcu, Finset.card_empty] at h1
        omega
      · exact Finset.notMem_erase (0 : Fin 2) univ (by rw [h]; exact mem_univ (0 : Fin 2))
  have hcard := card_filt_le (d := 2) (by norm_num)
  have h4 : (2 : ℕ) ^ 2 - 2 = 2 := by norm_num
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; omega)
  rw [← heq, Finset.sum_pair hne]
  exact hpair 0

/-- Splitting a sum over `T ⊇ A ∪ B` (disjoint `A`, `B`) with all terms `≤ r` outside `A ∪ B`. -/
theorem sum_bound_gen {ι : Type} [DecidableEq ι] (T A B : Finset ι) (hAB : A ∪ B ⊆ T) (hdisj : Disjoint A B)
    (f : ι → ℕ) (r : ℕ) (hf : ∀ S, f S ≤ r) :
    ∑ S ∈ T, f S ≤ (T.card - A.card - B.card) * r + (∑ S ∈ A, f S + ∑ S ∈ B, f S) := by
  rw [← Finset.sum_sdiff hAB, Finset.sum_union hdisj]
  have h1 : ∑ S ∈ T \ (A ∪ B), f S ≤ (T \ (A ∪ B)).card * r := by
    have h0 := Finset.sum_le_card_nsmul (T \ (A ∪ B)) f r (fun S _ => hf S)
    rw [smul_eq_mul] at h0
    exact h0
  have h2 := Finset.card_sdiff_add_card_eq_card hAB
  rw [Finset.card_union_of_disjoint hdisj] at h2
  have h3 : (T \ (A ∪ B)).card = T.card - A.card - B.card := by omega
  rw [h3] at h1
  omega

/-- `d ≥ 3`: the `2d` sets `{i}`, `[d] ∖ {i}` are distinct nonempty proper subsets. -/
theorem sum_bound_d3 {d : ℕ} (hd : 3 ≤ d) (f : Finset (Fin d) → ℕ) (r e : ℕ) (hf : ∀ S, f S ≤ r)
    (hpair : ∀ i, f {i} + f (univ.erase i) ≤ e) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ), f S ≤
      (2 ^ d - 2 - 2 * d) * r + d * e := by
  have hcu : (univ : Finset (Fin d)).card = d := by rw [Finset.card_univ, Fintype.card_fin]
  have hinjA : Function.Injective (fun i : Fin d => ({i} : Finset (Fin d))) :=
    fun i j h => Finset.singleton_injective h
  have hinjB : Function.Injective (fun i : Fin d => (univ.erase i : Finset (Fin d))) := by
    intro i j h
    by_contra hij
    have hi : i ∈ univ.erase j := Finset.mem_erase.mpr ⟨hij, mem_univ i⟩
    have h' : univ.erase i = univ.erase j := h
    rw [← h'] at hi
    exact Finset.notMem_erase i univ hi
  have hdisj : Disjoint (univ.image fun i : Fin d => ({i} : Finset (Fin d)))
      (univ.image fun i : Fin d => (univ.erase i : Finset (Fin d))) := by
    rw [Finset.disjoint_left]
    intro S hSA hSB
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hSA
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hSB
    have hij : (univ.erase j : Finset (Fin d)) = {i} := hj.trans hi.symm
    have h1 := Finset.card_erase_of_mem (mem_univ j)
    rw [hij, Finset.card_singleton, hcu] at h1
    omega
  have hAB : (univ.image fun i : Fin d => ({i} : Finset (Fin d))) ∪
      (univ.image fun i : Fin d => (univ.erase i : Finset (Fin d))) ⊆
      univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ) := by
    intro S hS
    rw [Finset.mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hS with hS | hS
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hS
      have hS' : S = {i} := hi.symm
      subst hS'
      refine ⟨Finset.singleton_ne_empty i, fun h => ?_⟩
      have h1 := congrArg Finset.card h
      rw [Finset.card_singleton, hcu] at h1
      omega
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hS
      have hS' : S = univ.erase i := hi.symm
      subst hS'
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := congrArg Finset.card h
        rw [Finset.card_erase_of_mem (mem_univ i), hcu, Finset.card_empty] at h1
        omega
      · exact Finset.notMem_erase i univ (by rw [h]; exact mem_univ i)
  have hcf := card_filt_le (d := d) (by omega)
  have hcA : (univ.image fun i : Fin d => ({i} : Finset (Fin d))).card = d := by
    rw [Finset.card_image_of_injective _ hinjA, hcu]
  have hcB : (univ.image fun i : Fin d => (univ.erase i : Finset (Fin d))).card = d := by
    rw [Finset.card_image_of_injective _ hinjB, hcu]
  have hsA : ∑ S ∈ univ.image (fun i : Fin d => ({i} : Finset (Fin d))), f S = ∑ i, f {i} :=
    Finset.sum_image fun i _ j _ h => hinjA h
  have hsB : ∑ S ∈ univ.image (fun i : Fin d => (univ.erase i : Finset (Fin d))), f S =
      ∑ i, f (univ.erase i) :=
    Finset.sum_image fun i _ j _ h => hinjB h
  have hpe := Finset.sum_le_card_nsmul univ (fun i => f {i} + f (univ.erase i)) e (fun i _ => hpair i)
  rw [smul_eq_mul, hcu, Finset.sum_add_distrib] at hpe
  have hg := sum_bound_gen _ _ _ hAB hdisj f r hf
  rw [hsA, hsB, hcA, hcB] at hg
  have hk : (univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ)).card - d - d ≤ 2 ^ d - 2 - 2 * d := by
    omega
  have hk' := Nat.mul_le_mul_right r hk
  omega

theorem two_pow_ge {d : ℕ} (hd : 3 ≤ d) : 2 * d + 2 ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ]
    omega

theorem arith3 (N d r δ X : ℕ) (hN : 2 * d + 2 ≤ N) (hδ : δ ≤ 2 * r)
    (hX : X ≤ r + r + ((N - 2 - 2 * d) * r + d * (2 * r - δ))) : X ≤ N * r - d * δ := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 2 + 2 * d := ⟨N - 2 - 2 * d, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, 2 * r = e + δ := ⟨2 * r - δ, by omega⟩
  have hK : K + 2 + 2 * d - 2 - 2 * d = K := by omega
  have he' : 2 * r - δ = e := by omega
  rw [hK, he'] at hX
  have h1 : d * (2 * r) = d * e + d * δ := by rw [he, Nat.mul_add]
  have h2 : (K + 2 + 2 * d) * r = K * r + 2 * r + d * (2 * r) := by ring
  rw [h2]
  omega

/-- **The counting step of Theorem 1.3(2).** -/
theorem account : stmt_account := by
  intro F _ d n r c b M p hD
  obtain ⟨hcr, Q, hQB, hDec⟩ := hD
  have hM := decomp_eq M p Q hDec
  have hPR : partitionRank M ≤
      r + r + ∑ S ∈ univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ), costT M p Q S := by
    calc partitionRank M
        = partitionRank (partR M + partC M + ∑ S ∈ univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ),
            padT (ρ := Fin r) (σ := Fin r) S (fun k m js => compS M p S (Sum.inr k) (Sum.inl m) js) (Q S)) :=
          congrArg partitionRank hM
      _ ≤ partitionRank (partR M + partC M) +
            ∑ S ∈ univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ), costT M p Q S :=
          (pr_add _ _).trans (Nat.add_le_add_left (pr_sum _ _) _)
      _ ≤ partitionRank (partR M) + partitionRank (partC M) +
            ∑ S ∈ univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ), costT M p Q S :=
          Nat.add_le_add_right (pr_add _ _) _
      _ ≤ r + r + ∑ S ∈ univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ univ), costT M p Q S :=
          Nat.add_le_add_right (Nat.add_le_add (pr_partR_le M) (pr_partC_le M)) _
  have hpair : ∀ i, costT M p Q {i} + costT M p Q (univ.erase i) ≤ 2 * r - deltaM r := by
    intro i
    have h1 : costT M p Q {i} ≤ min r (Mmax (commRank (blkC M p i))) :=
      le_min (costT_le_r M p Q _) ((costT_single M p Q i).trans (pr_le_Mmax _))
    have h2 : costT M p Q (univ.erase i) ≤ min r (Mmax (commRank (blkB M p i))) :=
      le_min (costT_le_r M p Q _) ((costT_erase M p Q hQB i).trans (pr_le_Mmax _))
    have h3 := pair_le (hcr i)
    omega
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · have h1 := sum_bound_d2 hd (costT M p Q) (2 * r - deltaM r) hpair
    have h2 := deltaM_le r
    omega
  · have h1 := sum_bound_d3 hd (costT M p Q) r (2 * r - deltaM r) (fun S => costT_le_r M p Q S) hpair
    exact arith3 (2 ^ d) d r (deltaM r) _ (two_pow_ge hd) (deltaM_le r)
      (hPR.trans (Nat.add_le_add_left h1 _))

end PrUb
end MLNC
