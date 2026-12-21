import MLNC.Spec2
import MLNC.Blowup

/-!
# Lemma 2.1, first part: `PR_F(M) = ncrk_F(L)` for a linear matrix `M(x_1) = ∑_j x_{1,j} A_j`

Write `A_j = coef M j` for the coefficient matrix of the monomial `j`.

* `compress_of_decomp`: if `M = ∑_{l < R} P_l` over a field `K` with every `P_l` of partition rank `≤ 1`, then the
  terms with `S = ∅` are `c_l v_l(x)ᵀ` with a constant column `c_l`, and the terms with `S = {1}` are `u_l(x) r_lᵀ`
  with a constant row `r_l`. The common null space `U` of the rows `r_l` is mapped by every `A_j` into the span `V` of
  the columns `c_l`, and `dim V + codim U ≤ R`.
* `decomp_of_compress`: conversely, if every `A_j` maps `U` into `V`, choose complements `U ⊕ Q`, `V ⊕ V'` and bases
  `(e_l)` of `V`, `(f_m)` of `Q`. For `w = π_U w + π_Q w`, `A_j π_U w ∈ V` is `∑_l ψ_l(A_j π_U w) e_l` and
  `π_Q w = ∑_m φ_m(w) f_m`. Hence `M` is the sum of the `dim V` terms `e_l · (ψ_l(A_j π_U ·))` (`S = ∅`) and the
  `codim U` terms `(A_j f_m) · φ_m` (`S = {1}`).
* `ncrk_le_of_decomp` (over any extension `K`, applied to the images of the terms) and `pr_le_ncrk`.
-/

namespace MLNC

open Matrix Module Finset

namespace FieldInv

variable {n : Fin 1 → ℕ} {c b : ℕ}

/-- The coefficient matrix of the monomial `j` in an `ℳ_1`-matrix. -/
def coef {K : Type} (N : MdMatrix K n (Fin c) (Fin b)) (j : (i : Fin 1) → Fin (n i)) : Matrix (Fin c) (Fin b) K :=
  fun a b' => N a b' j

/-- The monomial `x_{1,j₀}`. -/
def idx (j₀ : Fin (n 0)) : (i : Fin 1) → Fin (n i) := fun i => Fin.cases j₀ (fun k => k.elim0) i

theorem idx_zero (j : (i : Fin 1) → Fin (n i)) : idx (j 0) = j := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rfl

/-- The function on the empty set `{i // i ∈ S}` (when `1 ∉ S`). -/
def elimIn {S : Finset (Fin 1)} (h : (0 : Fin 1) ∉ S) : (i : {i // i ∈ S}) → Fin (n i) :=
  fun i => absurd (by have h0 : i.1 = 0 := Subsingleton.elim _ _; rw [← h0]; exact i.2) h

/-- The function on the empty set `{i // i ∉ S}` (when `1 ∈ S`). -/
def elimOut {S : Finset (Fin 1)} (h : (0 : Fin 1) ∈ S) : (i : {i // i ∉ S}) → Fin (n i) :=
  fun i => absurd h (by have h0 : i.1 = 0 := Subsingleton.elim _ _; rw [← h0]; exact i.2)

theorem eq_elimIn {S : Finset (Fin 1)} (h : (0 : Fin 1) ∉ S) (x : (i : {i // i ∈ S}) → Fin (n i)) :
    x = elimIn h :=
  funext fun i => absurd (by have h0 : i.1 = 0 := Subsingleton.elim _ _; rw [← h0]; exact i.2) h

theorem eq_elimOut {S : Finset (Fin 1)} (h : (0 : Fin 1) ∈ S) (y : (i : {i // i ∉ S}) → Fin (n i)) :
    y = elimOut h :=
  funext fun i => absurd h (by have h0 : i.1 = 0 := Subsingleton.elim _ _; rw [← h0]; exact i.2)

/-- A decomposition into `R` partition-rank-`1` terms gives a compression of size at most `R`. -/
theorem compress_of_decomp {K : Type} [Field K] {R : ℕ} (P : Fin R → MdMatrix K n (Fin c) (Fin b))
    (hP : ∀ l, IsPR1 (P l)) :
    ∃ (U : Submodule K (Fin b → K)) (V : Submodule K (Fin c → K)),
      (∀ j, ∀ w ∈ U, coef (∑ l, P l) j *ᵥ w ∈ V) ∧ finrank K V + (b - finrank K U) ≤ R := by
  classical
  choose S u v huv using hP
  let rows : Matrix (Fin R) (Fin b) K := fun l b' => if h : (0 : Fin 1) ∈ S l then v l b' (elimOut h) else 0
  let cols : Matrix (Fin c) (Fin R) K := fun a l => if h : (0 : Fin 1) ∈ S l then 0 else u l a (elimIn h)
  refine ⟨LinearMap.ker rows.mulVecLin, LinearMap.range cols.mulVecLin, fun j w hw => ?_, ?_⟩
  · have hw' : ∀ l, ∑ b', rows l b' * w b' = 0 := fun l => congrFun (LinearMap.mem_ker.mp hw) l
    refine ⟨fun l => if (0 : Fin 1) ∈ S l then 0 else ∑ b', v l b' (fun i => j i) * w b', ?_⟩
    funext a
    show ∑ l, cols a l * (if (0 : Fin 1) ∈ S l then 0 else ∑ b', v l b' (fun i => j i) * w b') =
      ∑ b', (∑ l, P l) a b' j * w b'
    simp only [Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : (0 : Fin 1) ∈ S l
    · have e : ∀ b', P l a b' j * w b' = u l a (fun i => j i) * (rows l b' * w b') := fun b' => by
        have hr : rows l b' = v l b' (elimOut h) := by simp [rows, h]
        rw [huv, hr, ← eq_elimOut h (fun i => j i)]
        ring
      rw [Finset.sum_congr rfl fun b' _ => e b', ← Finset.mul_sum, hw' l]
      simp [h]
    · have hc : cols a l = u l a (elimIn h) := by simp [cols, h]
      have e : ∀ b', P l a b' j * w b' = cols a l * (v l b' (fun i => j i) * w b') := fun b' => by
        rw [huv, hc, ← eq_elimIn h (fun i => j i)]
        ring
      rw [Finset.sum_congr rfl fun b' _ => e b', ← Finset.mul_sum]
      simp [h]
  · have h1 : finrank K (LinearMap.range cols.mulVecLin) ≤ (univ.filter fun l => (0 : Fin 1) ∉ S l).card := by
      have hr : cols.rank = colsᵀ.rank := (rank_transpose cols).symm
      refine (hr.trans_le (rank_le_card_of_support_subset colsᵀ _ ?_))
      rw [Function.support_subset_iff']
      intro l hl
      have hl' : (0 : Fin 1) ∈ S l := by simpa using hl
      funext a
      show cols a l = 0
      simp [cols, hl']
    have h2 : finrank K (LinearMap.range rows.mulVecLin) ≤ (univ.filter fun l => (0 : Fin 1) ∈ S l).card := by
      refine rank_le_card_of_support_subset rows _ ?_
      rw [Function.support_subset_iff']
      intro l hl
      have hl' : (0 : Fin 1) ∉ S l := by simpa using hl
      funext b'
      show rows l b' = 0
      simp [rows, hl']
    have h3 := LinearMap.finrank_range_add_finrank_ker rows.mulVecLin
    rw [Module.finrank_fin_fun] at h3
    have h4 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin R))) fun l => (0 : Fin 1) ∈ S l
    rw [Finset.card_univ, Fintype.card_fin] at h4
    omega

/-- The coordinate `(b_W.repr (π_W y))_l` of the projection of `y` onto `W` along `W'`. -/
noncomputable def crd {F : Type} [Field F] {E : Type} [AddCommGroup E] [Module F E] {W W' : Submodule F E}
    (hW : IsCompl W W') {ι : Type} (bW : Basis ι F W) (l : ι) (y : E) : F :=
  bW.repr (W.projectionOnto W' hW y) l

theorem sum_crd {F : Type} [Field F] {E : Type} [AddCommGroup E] [Module F E] {W W' : Submodule F E}
    (hW : IsCompl W W') {ι : Type} [Fintype ι] (bW : Basis ι F W) (y : E) :
    ∑ l, crd hW bW l y • (bW l : E) = W.projection W' hW y := by
  have hs := congrArg Subtype.val (bW.sum_repr (W.projectionOnto W' hW y))
  rw [Submodule.coe_sum] at hs
  simp only [Submodule.coe_smul] at hs
  exact hs

/-- The coefficients of `M` split along a compression. -/
theorem coef_eq {F : Type} [Field F] (M : MdMatrix F n (Fin c) (Fin b)) {U Q : Submodule F (Fin b → F)}
    {V V' : Submodule F (Fin c → F)} (hQ : IsCompl U Q) (hV' : IsCompl V V')
    (hUV : ∀ j, ∀ w ∈ U, coef M j *ᵥ w ∈ V) {ι κ : Type} [Fintype ι] [Fintype κ] (bV : Basis ι F V)
    (bQ : Basis κ F Q) (a : Fin c) (b' : Fin b) (j : (i : Fin 1) → Fin (n i)) :
    M a b' j = ∑ l, (bV l : Fin c → F) a * crd hV' bV l (coef M j *ᵥ U.projection Q hQ (Pi.single b' 1)) +
      ∑ m, (coef M j *ᵥ (bQ m : Fin b → F)) a * crd hQ.symm bQ m (Pi.single b' 1) := by
  have hV := hUV j _ (Submodule.projection_apply_mem hQ (Pi.single b' 1))
  have h0 : (coef M j *ᵥ Pi.single b' 1) a = M a b' j := by
    simp [coef, Matrix.mulVec, dotProduct, Pi.single_apply]
  have h1 := sum_crd hV' bV (coef M j *ᵥ U.projection Q hQ (Pi.single b' 1))
  rw [Submodule.projection_apply_of_mem_left hV' hV] at h1
  have h2 := sum_crd hQ.symm bQ (Pi.single b' 1)
  have h3 := Submodule.projection_add_projection_eq_self hQ (Pi.single b' 1)
  calc M a b' j = (coef M j *ᵥ Pi.single b' 1) a := h0.symm
    _ = (coef M j *ᵥ U.projection Q hQ (Pi.single b' 1)) a +
          (coef M j *ᵥ Q.projection U hQ.symm (Pi.single b' 1)) a := by
        rw [← Pi.add_apply, ← Matrix.mulVec_add, h3]
    _ = (∑ l, crd hV' bV l (coef M j *ᵥ U.projection Q hQ (Pi.single b' 1)) • (bV l : Fin c → F)) a +
          (coef M j *ᵥ ∑ m, crd hQ.symm bQ m (Pi.single b' 1) • (bQ m : Fin b → F)) a := by
        rw [h1, h2]
    _ = _ := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sum, Matrix.mulVec_smul]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A compression `(U, V)` gives a decomposition into `dim V + codim U` partition-rank-`1` terms. -/
theorem decomp_of_compress {F : Type} [Field F] (M : MdMatrix F n (Fin c) (Fin b))
    (U : Submodule F (Fin b → F)) (V : Submodule F (Fin c → F)) (hUV : ∀ j, ∀ w ∈ U, coef M j *ᵥ w ∈ V) :
    ∃ P : Fin (finrank F V + (b - finrank F U)) → MdMatrix F n (Fin c) (Fin b),
      (∀ l, IsPR1 (P l)) ∧ M = ∑ l, P l := by
  classical
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl U
  obtain ⟨V', hV'⟩ := Submodule.exists_isCompl V
  have hq : finrank F Q = b - finrank F U := by
    have := Submodule.finrank_add_eq_of_isCompl hQ
    rw [Module.finrank_fin_fun] at this
    omega
  rw [← hq]
  refine ⟨Fin.append
    (fun l a b' j => (Module.finBasis F V l : Fin c → F) a *
      crd hV' (Module.finBasis F V) l (coef M j *ᵥ U.projection Q hQ (Pi.single b' 1)))
    (fun m a b' j => (coef M j *ᵥ (Module.finBasis F Q m : Fin b → F)) a *
      crd hQ.symm (Module.finBasis F Q) m (Pi.single b' 1)), fun l => ?_, ?_⟩
  · refine Fin.addCases (fun l => ?_) (fun m => ?_) l
    · rw [Fin.append_left]
      exact ⟨∅, fun a _ => (Module.finBasis F V l : Fin c → F) a, fun b' y =>
        crd hV' (Module.finBasis F V) l
          (coef M (fun i => y ⟨i, Finset.notMem_empty i⟩) *ᵥ U.projection Q hQ (Pi.single b' 1)),
        fun a b' j => rfl⟩
    · rw [Fin.append_right]
      exact ⟨Finset.univ, fun a x =>
        (coef M (fun i => x ⟨i, Finset.mem_univ i⟩) *ᵥ (Module.finBasis F Q m : Fin b → F)) a,
        fun b' _ => crd hQ.symm (Module.finBasis F Q) m (Pi.single b' 1), fun a b' j => rfl⟩
  · funext a b' j
    rw [Fin.sum_univ_add]
    simp only [Pi.add_apply, Finset.sum_apply, Fin.append_left, Fin.append_right]
    exact coef_eq M hQ hV' hUV (Module.finBasis F V) (Module.finBasis F Q) a b' j

theorem map_alg_id {F : Type} [Field F] {m m' : Type} (A : Matrix m m' F) : A.map (algebraMap F F) = A := by
  ext
  simp

/-- `ncrk_K` is attained. -/
theorem exists_ncrk {F : Type} [Field F] (K : Type) [Field K] [Algebra F K] (L : Set (Matrix (Fin c) (Fin b) F)) :
    ∃ (U : Submodule K (Fin b → K)) (V : Submodule K (Fin c → K)),
      (∀ A ∈ L, ∀ u ∈ U, (A.map (algebraMap F K)) *ᵥ u ∈ V) ∧ ncrkOver K L = finrank K V + (b - finrank K U) := by
  have hne : {s | ∃ (U : Submodule K (Fin b → K)) (V : Submodule K (Fin c → K)),
      (∀ A ∈ L, ∀ u ∈ U, (A.map (algebraMap F K)) *ᵥ u ∈ V) ∧ s = finrank K V + (b - finrank K U)}.Nonempty :=
    ⟨_, ⊤, ⊤, fun _ _ _ _ => Submodule.mem_top, rfl⟩
  exact Nat.sInf_mem hne

/-- A compression bounds `ncrk_K`. -/
theorem ncrk_le {F : Type} [Field F] (K : Type) [Field K] [Algebra F K] (L : Set (Matrix (Fin c) (Fin b) F))
    (U : Submodule K (Fin b → K)) (V : Submodule K (Fin c → K))
    (h : ∀ A ∈ L, ∀ u ∈ U, (A.map (algebraMap F K)) *ᵥ u ∈ V) :
    ncrkOver K L ≤ finrank K V + (b - finrank K U) :=
  Nat.sInf_le ⟨U, V, h, rfl⟩

/-- A decomposition of `M` into `R` partition-rank-`1` terms gives `ncrk_K(L) ≤ R` for every extension `K`. -/
theorem ncrk_le_of_decomp {F : Type} [Field F] (K : Type) [Field K] [Algebra F K] (M : MdMatrix F n (Fin c) (Fin b))
    {R : ℕ} (P : Fin R → MdMatrix F n (Fin c) (Fin b)) (hP : ∀ l, IsPR1 (P l)) (hM : M = ∑ l, P l) :
    ncrkOver K (Set.range fun j₀ => coef M (idx j₀)) ≤ R := by
  subst hM
  let P' : Fin R → MdMatrix K n (Fin c) (Fin b) := fun l a b' j => algebraMap F K (P l a b' j)
  have hP' : ∀ l, IsPR1 (P' l) := fun l => by
    obtain ⟨S, u, v, huv⟩ := hP l
    exact ⟨S, fun a x => algebraMap F K (u a x), fun b' y => algebraMap F K (v b' y),
      fun a b' j => by simp only [P', huv, map_mul]⟩
  obtain ⟨U, V, hUV, hs⟩ := compress_of_decomp P' hP'
  refine (ncrk_le K _ U V ?_).trans hs
  rintro _ ⟨j₀, rfl⟩ w hw
  have e : (coef (∑ l, P l) (idx j₀)).map (algebraMap F K) = coef (∑ l, P' l) (idx j₀) := by
    ext a b'
    simp [coef, P', Finset.sum_apply, map_sum]
  rw [e]
  exact hUV _ w hw

/-- `ncrk_K(L) ≤ PR_F(M)` for every extension `K`. -/
theorem ncrk_le_pr {F : Type} [Field F] (K : Type) [Field K] [Algebra F K] (M : MdMatrix F n (Fin c) (Fin b)) :
    ncrkOver K (Set.range fun j₀ => coef M (idx j₀)) ≤ partitionRank M := by
  have hne : {R | ∃ P : Fin R → MdMatrix F n (Fin c) (Fin b), (∀ l, IsPR1 (P l)) ∧ M = ∑ l, P l}.Nonempty :=
    ⟨Fintype.card (Fin c), Blowup.rowDecomp M⟩
  obtain ⟨P, hP, hM⟩ := Nat.sInf_mem hne
  exact ncrk_le_of_decomp K M P hP hM

/-- `PR_F(M) ≤ ncrk_F(L)`. -/
theorem pr_le_ncrk {F : Type} [Field F] (M : MdMatrix F n (Fin c) (Fin b)) :
    partitionRank M ≤ ncrkOver F (Set.range fun j₀ => coef M (idx j₀)) := by
  obtain ⟨U, V, hUV, hs⟩ := exists_ncrk F (Set.range fun j₀ => coef M (idx j₀))
  have hUV' : ∀ j, ∀ w ∈ U, coef M j *ᵥ w ∈ V := fun j w hw => by
    have := hUV (coef M (idx (j 0))) ⟨j 0, rfl⟩ w hw
    rwa [map_alg_id, idx_zero] at this
  obtain ⟨P, hP, hM⟩ := decomp_of_compress M U V hUV'
  rw [hs]
  exact Nat.sInf_le ⟨P, hP, hM⟩

end FieldInv

end MLNC
