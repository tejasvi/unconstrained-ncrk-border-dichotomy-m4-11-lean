module

public import PaperIII.Prop33

/-!
# Proposition 3.5, case `r = 12`: `M(12) ≤ 21`

Over an infinite field `K`, from the classification of matrix spaces of commutative rank at most 2
(`Alt3Classification K`, as in Proposition 3.3) and the bound `M(4) ≤ 6` of the earlier paper:

* `spaceBound_two_three` — `Δ(t) ≥ 2` for `t ≥ 3` (from the block step and `M(4) ≤ 6`);
* `proj_kerR` — the projection step of Lemma 4.1 (2): `Q(L)` modulo `E = ⋂_{B ∈ L} ker R(B)`;
* `kerR_tr`, `finrank_kerR_tr` — `⋂ ker R(Bᵀ)` is the orthogonal of the span of the images of the `Q(B)`;
* `Alt3Type.mulVec_mem`, `lcol_three` — the images of a space of type `Alt₃` (or of a space of linear maps
  with `lcrk = 2`, `lncrk = 3`) lie in a subspace of dimension at most `3`;
* `level2_kerR`, `level2_colSpanQ`, `level2_comp`, `level2_lcol` — the second level of the proof: for a
  space `L ∋ diag(I₆, 0)` with `crk L = 6` and `ncrk L = 10`, `d_{R'} = d_{Q'} = 6`, the images of the
  `R'(B)` lie in a subspace of dimension at most `4`, and so the images of the members of `L` span at
  most `10` dimensions;
* `lcol_le_ten` — the same for every matrix space with `crk = 6` and `ncrk = 10`;
* `ncrkBound_twelve` — **Proposition 3.5, case `r = 12`**: every matrix space with `crk = 12` has
  `ncrk ≤ 21`;
* `ncrk_le_H12_cl`, `ncrk_le_two_mul_sub_three_cl`, `ncrk_log_bound_cl` — Theorem 1.2 (1)–(2) for matrix
  spaces with the base cases `r = 5` and `r = 12` derived from the classification.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

variable {K : Type*} [Field K]

section Small

variable [Infinite K]

/-- **`Δ(t) ≥ 2` for `t ≥ 3`** over an infinite field, from the block step and `M(4) ≤ 6`. -/
theorem spaceBound_two_three (h4 : NcrkBound K 4 6) : SpaceBound K 2 3 := by
  suffices H : ∀ (t : ℕ) (p q : Type) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
      (X : Submodule K (Matrix p q K)), crk X = t → 3 ≤ t → ncrk X + 2 ≤ 2 * t by
    intro p q _ _ _ _ X hX
    exact H _ p q X rfl hX
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro p q _ _ _ _ X hX ht
    by_cases h4' : t = 4
    · subst h4'
      have := h4 p q X hX
      omega
    obtain ⟨m', n', _, _, _, _, L', hcrk, hncrk⟩ := blockStep (K := K) p q X (by omega)
    rw [hX] at hcrk hncrk
    rcases Nat.lt_or_ge (crk L') 3 with h | h
    · rcases Nat.eq_zero_or_pos (crk L') with h0 | h0
      · have := ncrk_eq_zero_of_crk_eq_zero L' h0
        omega
      · have := spaceBound_one (K := K) _ _ L' h0
        omega
    · have := ih (crk L') (by omega) m' n' L' rfl h
      omega

/-- `ncrk X ≤ crk X` when `crk X ≤ 1`. -/
theorem ncrk_le_crk_of_crk_le_one {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) (h : crk X ≤ 1) : ncrk X ≤ crk X := by
  rcases Nat.eq_zero_or_pos (crk X) with h0 | h0
  · rw [ncrk_eq_zero_of_crk_eq_zero X h0, h0]
  · have := spaceBound_one (K := K) _ _ X h0
    omega

end Small

section Proj

variable {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The projection step of Lemma 4.1 (2)**, with no hypothesis on `Δ`. If `crk Q + crk R = r`, there are a
linear map `P` with kernel `E = ⋂_{B ∈ L} ker R(B)` and the space `P Q(L)` (with `φ B = P Q(B)`) such that
`crk (P Q(L)) = crk Q − dim E` and `ncrk Q ≤ dim E + ncrk (P Q(L))`. -/
theorem proj_kerR [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r)
    (hQR : crk (L.map blkQ) + crk (L.map blkR) = r) :
    ∃ (P : (Fin r → K) →ₗ[K] (Fin r → K))
      (φ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] Matrix (Fin r) n K),
      LinearMap.ker P = kerR L ∧ (∀ B x, φ B *ᵥ x = P (B.toBlocks₁₂ *ᵥ x)) ∧
      crk (L.map φ) + finrank K (kerR L) = crk (L.map blkQ) ∧
      ncrk (L.map blkQ) ≤ finrank K (kerR L) + ncrk (L.map φ) := by
  set E := kerR L with hE
  set e := finrank K E with he
  -- a projection `P` with kernel `E`
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl E
  set P : (Fin r → K) →ₗ[K] (Fin r → K) := C.subtype ∘ₗ Submodule.projectionOnto C E hC.symm
    with hP
  have hkerP : LinearMap.ker P = E := by
    rw [hP, LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot,
      Submodule.ker_projectionOnto]
  set Pm : Matrix (Fin r) (Fin r) K := LinearMap.toMatrix' P with hPm
  have hPm_lin : Pm.mulVecLin = P := by rw [hPm, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  let φ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] Matrix (Fin r) n K :=
    { toFun := fun B => Pm * B.toBlocks₁₂
      map_add' := fun A B => by
        rw [show (A + B).toBlocks₁₂ = A.toBlocks₁₂ + B.toBlocks₁₂ from Matrix.ext fun _ _ => rfl,
          Matrix.mul_add]
      map_smul' := fun c A => by
        rw [show (c • A).toBlocks₁₂ = c • A.toBlocks₁₂ from Matrix.ext fun _ _ => rfl,
          Matrix.mul_smul]; rfl }
  -- a generic `B`
  obtain ⟨BQ, hBQ, hrBQ⟩ := exists_rank_eq_crk_map L blkQ
  obtain ⟨BR, hBR, hrBR⟩ := exists_rank_eq_crk_map L blkR
  obtain ⟨Bφ, hBφ, hrBφ⟩ := exists_rank_eq_crk_map L φ
  let cQ : RankCond K (Fin r ⊕ m) (Fin r ⊕ n) := ⟨Fin r, n, blkQ, crk (L.map blkQ)⟩
  let cR : RankCond K (Fin r ⊕ m) (Fin r ⊕ n) := ⟨m, Fin r, blkR, crk (L.map blkR)⟩
  let cφ : RankCond K (Fin r ⊕ m) (Fin r ⊕ n) := ⟨Fin r, n, φ, crk (L.map φ)⟩
  obtain ⟨B, hB, hall⟩ := exists_common L [cQ, cR, cφ] (by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨BQ, hBQ, hrBQ.ge⟩
    · exact ⟨BR, hBR, hrBR.ge⟩
    · exact ⟨Bφ, hBφ, hrBφ.ge⟩)
  have hq1 : crk (L.map blkQ) ≤ (blkQ B).rank := hall cQ (by simp)
  have hr1 : crk (L.map blkR) ≤ (blkR B).rank := hall cR (by simp)
  have hφ1 : crk (L.map φ) ≤ (φ B).rank := hall cφ (by simp)
  have hq2 := rank_le_crk (L.map blkQ) (Submodule.mem_map_of_mem hB)
  have hr2 := rank_le_crk (L.map blkR) (Submodule.mem_map_of_mem hB)
  have hφ2 := rank_le_crk (L.map φ) (Submodule.mem_map_of_mem hB)
  -- `R(B) Q(B) = 0`, so `im Q(B) = ker R(B) ⊇ E`
  have hRQ : B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := by
    have := (higher_id L hA hcrk hB).2 0
    rwa [pow_zero, Matrix.mul_one] at this
  set S := LinearMap.range B.toBlocks₁₂.mulVecLin with hS
  have hSrank : finrank K S = (blkQ B).rank := rfl
  have hker : finrank K (LinearMap.ker B.toBlocks₂₁.mulVecLin) + (blkR B).rank = r := by
    have := LinearMap.finrank_range_add_finrank_ker B.toBlocks₂₁.mulVecLin
    simp only [finrank_fin_fun] at this
    show _ + finrank K (LinearMap.range B.toBlocks₂₁.mulVecLin) = r
    omega
  have hSle : S ≤ LinearMap.ker B.toBlocks₂₁.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hRQ,
      Matrix.zero_mulVec]
  have hSeq : S = LinearMap.ker B.toBlocks₂₁.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hSle (by omega)
  have hES : E ≤ S := by
    rw [hSeq]
    exact (iInf₂_le B hB : E ≤ LinearMap.ker B.toBlocks₂₁.mulVecLin)
  -- `rank (P Q(B)) = rank Q(B) − e`
  have hφrank : (φ B).rank + e = (blkQ B).rank := by
    have hrange : LinearMap.range (φ B).mulVecLin = S.map P := by
      show LinearMap.range (Pm * B.toBlocks₁₂).mulVecLin = _
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hPm_lin]
    have := finrank_map_add_of_ker_le P S (hkerP ▸ hES)
    rw [hkerP] at this
    show finrank K (LinearMap.range (φ B).mulVecLin) + e = finrank K S
    rw [hrange]; exact this
  -- lifting a minimal compression of `P Q(L)` costs at most `e` rows
  have hlift : ncrk (L.map blkQ) ≤ e + ncrk (L.map φ) := by
    obtain ⟨U, Y, hc, hsize⟩ := Nat.sInf_mem (s := {k | ∃ U Y, IsCompression (L.map φ) U Y ∧
        finrank K Y + (Fintype.card n - finrank K U) = k}) ⟨_, ⊤, ⊤, fun _ _ _ _ => trivial, rfl⟩
    have hcomp : IsCompression (L.map blkQ) U (Y.comap P) := by
      intro A hA u hu
      obtain ⟨B', hB', rfl⟩ := Submodule.mem_map.mp hA
      have := hc (φ B') (Submodule.mem_map_of_mem hB') u hu
      rw [Submodule.mem_comap, ← hPm_lin, Matrix.mulVecLin_apply]
      show Pm *ᵥ (B'.toBlocks₁₂ *ᵥ u) ∈ Y
      rw [Matrix.mulVec_mulVec]
      exact this
    have hfin := finrank_comap_le P Y
    rw [hkerP] at hfin
    have key : ncrk (L.map blkQ) ≤ finrank K (Y.comap P) + (Fintype.card n - finrank K U) :=
      Nat.sInf_le ⟨U, Y.comap P, hcomp, rfl⟩
    have hsize' : ncrk (L.map φ) = finrank K Y + (Fintype.card n - finrank K U) := hsize.symm
    have hU : finrank K U ≤ Fintype.card n := by
      have := Submodule.finrank_le U; simpa using this
    omega
  refine ⟨P, φ, hkerP, fun B' x => ?_, by omega, hlift⟩
  show (Pm * B'.toBlocks₁₂) *ᵥ x = P (B'.toBlocks₁₂ *ᵥ x)
  rw [← Matrix.mulVec_mulVec, ← hPm_lin, Matrix.mulVecLin_apply]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- `⋂_{B ∈ L} ker R(Bᵀ)` is the orthogonal of `V_Q = ⋁_{B ∈ L} im Q(B)`. -/
theorem kerR_tr (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) :
    kerR (L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))) = perp (colSpanQ L) := by
  ext v
  rw [mem_perp]
  constructor
  · intro hv u hu
    have key : colSpanQ L ≤ LinearMap.ker (dotL v) := by
      refine iSup₂_le fun B hB => ?_
      rintro _ ⟨x, rfl⟩
      have h0 : (Bᵀ).toBlocks₂₁ *ᵥ v = 0 := by
        have := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hv Bᵀ) ⟨B, hB, rfl⟩
        rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
      rw [show (Bᵀ).toBlocks₂₁ = (B.toBlocks₁₂)ᵀ from Matrix.ext fun _ _ => rfl,
        Matrix.mulVec_transpose] at h0
      rw [LinearMap.mem_ker, dotL_apply, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, h0,
        zero_dotProduct]
    have := key hu
    rwa [LinearMap.mem_ker, dotL_apply] at this
  · classical
    intro hv
    refine (Submodule.mem_iInf _).mpr fun B' => (Submodule.mem_iInf _).mpr fun hB' => ?_
    obtain ⟨B, hB, rfl⟩ := hB'
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hQ : ∀ x, v ⬝ᵥ (B.toBlocks₁₂ *ᵥ x) = 0 := fun x =>
      hv _ ((le_iSup₂ (f := fun (B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) (_ : B ∈ L) =>
        LinearMap.range B.toBlocks₁₂.mulVecLin) B hB) ⟨x, rfl⟩)
    show (Bᵀ).toBlocks₂₁ *ᵥ v = 0
    rw [show (Bᵀ).toBlocks₂₁ = (B.toBlocks₁₂)ᵀ from Matrix.ext fun _ _ => rfl,
      Matrix.mulVec_transpose]
    funext j
    have := hQ (Pi.single j 1)
    rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
    exact this

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- `dim ⋂_{B ∈ L} ker R(Bᵀ) + d_Q = r`. -/
theorem finrank_kerR_tr (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) :
    finrank K (kerR (L.map (tr (Fin r ⊕ m) (Fin r ⊕ n)))) + finrank K (colSpanQ L) = r := by
  rw [kerR_tr]
  have := finrank_perp (colSpanQ L)
  rwa [Fintype.card_fin] at this

omit [Fintype m] [DecidableEq m] in
/-- `V_Q` lies in the span of the images of the members of `Q(L)`. -/
theorem colSpanQ_le_lcol (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) :
    colSpanQ L ≤ lcol (toLinSp (L.map blkQ)) := by
  refine iSup₂_le fun B hB => ?_
  rintro _ ⟨x, rfl⟩
  have hmem : Matrix.toLin' (blkQ B) ∈ toLinSp (L.map blkQ) :=
    ⟨blkQ B, Submodule.mem_map_of_mem hB, rfl⟩
  exact (le_iSup₂ (f := fun f (_ : f ∈ toLinSp (L.map blkQ)) => LinearMap.range f) _ hmem) ⟨x, rfl⟩

end Proj

section Img

/-- The images of the members of a space of type `Alt₃` lie in a subspace of dimension at most `3`. -/
theorem Alt3Type.mulVec_mem {p q : Type*} [Fintype p] [Fintype q] {X : Submodule K (Matrix p q K)}
    (h : Alt3Type X) : ∃ W : Submodule K (p → K), finrank K W ≤ 3 ∧ ∀ A ∈ X, ∀ x, A *ᵥ x ∈ W := by
  obtain ⟨ι, π, u, s, t, -, -, -, hall⟩ := h
  refine ⟨LinearMap.range ι.mulVecLin, ?_, fun A hA x => ⟨(alt3 (u A) (s A) (t A) * π) *ᵥ x, ?_⟩⟩
  · have := LinearMap.finrank_range_le ι.mulVecLin
    simpa using this
  · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hall A hA]

/-- For a space of linear maps with `lcrk = 2` and `lncrk = 3`, the images lie in a subspace of dimension
at most `3` (from the classification, through `toMatSp`). -/
theorem lcol_three (hcl : Alt3Classification K) {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (X : Submodule K (V →ₗ[K] W)) (h2 : lcrk X = 2) (h3 : lncrk X = 3) :
    ∃ W' : Submodule K W, finrank K W' ≤ 3 ∧ ∀ f ∈ X, ∀ v, f v ∈ W' := by
  obtain ⟨W₀, hW₀, hmem⟩ := (hcl _ _ (toMatSp X) (by rw [crk_toMatSp, h2])
    (by rw [ncrk_toMatSp, h3])).mulVec_mem
  refine ⟨W₀.map ((Module.finBasis K W).equivFun.symm : (Fin (finrank K W) → K) →ₗ[K] W), ?_,
    fun f hf v => ?_⟩
  · rw [LinearEquiv.finrank_map_eq]; exact hW₀
  · have hA : (Matrix.toLin' : Matrix (Fin (finrank K W)) (Fin (finrank K V)) K ≃ₗ[K] _).symm
        (conj (Module.finBasis K V).equivFun (Module.finBasis K W).equivFun f) ∈ toMatSp X :=
      ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have h := hmem _ hA ((Module.finBasis K V).equivFun v)
    rw [← Matrix.toLin'_apply, LinearEquiv.apply_symm_apply, conj_apply,
      LinearEquiv.symm_apply_apply] at h
    exact ⟨_, h, by simp⟩

end Img

section Level2

variable [Infinite K] {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Second level, `d_{R'} = 6`:** for `L ∋ diag(I₆, 0)` with `crk L = 6`, `crk Q = crk R = 3` and
`ncrk Q = ncrk R = 4`, the common kernel of the `R(B)` is `0`. -/
theorem level2_kerR (hcl : Alt3Classification K) (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hr : r = 6)
    (hQ : crk (L.map blkQ) = 3) (hR : crk (L.map blkR) = 3)
    (hnQ : ncrk (L.map blkQ) = 4) (hnR : ncrk (L.map blkR) = 4) : kerR L = ⊥ := by
  set e := finrank K (kerR L) with he
  -- `R(L)` has the compression `(E, 0)`: `4 ≤ r − e`
  have heD : e ≤ 2 := by
    have hcomp : ncrk (L.map blkR) ≤ 0 + (Fintype.card (Fin r) - finrank K (kerR L)) := by
      refine Nat.sInf_le ⟨kerR L, ⊥, fun A hA u hu => ?_, by simp⟩
      obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hA
      have : u ∈ LinearMap.ker B.toBlocks₂₁.mulVecLin :=
        (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hu B) hB
      simpa [blkR] using this
    have hEle : e ≤ r := by
      have := Submodule.finrank_le (kerR L); simpa using this
    simp only [Fintype.card_fin] at hcomp
    omega
  obtain ⟨P, φ, hkerP, hφ, hcrkφ, hlift⟩ := proj_kerR L hA hcrk (by omega)
  rcases Nat.lt_or_ge e 1 with h0 | h1
  · exact Submodule.finrank_eq_zero.mp (by omega)
  exfalso
  rcases Nat.lt_or_ge e 2 with h1' | h2
  · -- `e = 1`: `P Q(L)` has `crk = 2` and `ncrk = 3`, so it is of type `Alt₃`, and `d_Q ≤ 4`
    have hc2 : crk (L.map φ) = 2 := by omega
    have hb := spaceBound_one (K := K) _ _ (L.map φ) (by omega)
    obtain ⟨W, hW, hmem⟩ := (hcl _ _ (L.map φ) hc2 (by omega)).mulVec_mem
    have hle : colSpanQ L ≤ W.comap P := by
      refine iSup₂_le fun B hB => ?_
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply, ← hφ]
      exact hmem _ (Submodule.mem_map_of_mem hB) x
    have hd : finrank K (colSpanQ L) ≤ 4 := by
      have h1 := Submodule.finrank_mono hle
      have h2 := finrank_comap_le P W
      rw [hkerP] at h2
      omega
    -- the transpose: `ncrk R ≤ e' + ncrk (P' R(L)ᵀ)` with `e' = r − d_Q ≥ 2`
    have hAt : Matrix.fromBlocks 1 0 0 0 ∈ L.map (tr (Fin r ⊕ m) (Fin r ⊕ n)) :=
      ⟨_, hA, fromBlocks_one_tr⟩
    have hcrkt : crk (L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))) = r := by rw [crk_map_tr, hcrk]
    have hQt : crk ((L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))).map blkQ) = 3 := by
      rw [map_blkQ_transpose, crk_map_tr, hR]
    have hRt : crk ((L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))).map blkR) = 3 := by
      rw [map_blkR_transpose, crk_map_tr, hQ]
    have hnQt : ncrk ((L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))).map blkQ) = 4 := by
      rw [map_blkQ_transpose, ncrk_map_tr, hnR]
    obtain ⟨P', φ', -, -, hcrkφ', hlift'⟩ :=
      proj_kerR (L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))) hAt hcrkt (by omega)
    have htr := finrank_kerR_tr L
    have := ncrk_le_crk_of_crk_le_one ((L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))).map φ') (by omega)
    omega
  · -- `e = 2`: `crk (P Q(L)) = 1`
    have := ncrk_le_crk_of_crk_le_one (L.map φ) (by omega)
    omega

/-- **Second level, `d_{Q'} = 6`** (by transposition from `level2_kerR`). -/
theorem level2_colSpanQ (hcl : Alt3Classification K)
    (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hr : r = 6)
    (hQ : crk (L.map blkQ) = 3) (hR : crk (L.map blkR) = 3)
    (hnQ : ncrk (L.map blkQ) = 4) (hnR : ncrk (L.map blkR) = 4) : colSpanQ L = ⊤ := by
  have hAt : Matrix.fromBlocks 1 0 0 0 ∈ L.map (tr (Fin r ⊕ m) (Fin r ⊕ n)) :=
    ⟨_, hA, fromBlocks_one_tr⟩
  have hcrkt : crk (L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))) = r := by rw [crk_map_tr, hcrk]
  have hker := level2_kerR hcl (L.map (tr (Fin r ⊕ m) (Fin r ⊕ n))) hAt hcrkt hr
    (by rw [map_blkQ_transpose, crk_map_tr, hR]) (by rw [map_blkR_transpose, crk_map_tr, hQ])
    (by rw [map_blkQ_transpose, ncrk_map_tr, hnR]) (by rw [map_blkR_transpose, ncrk_map_tr, hnQ])
  have htr := finrank_kerR_tr L
  rw [hker, finrank_bot, zero_add] at htr
  exact Submodule.eq_top_of_finrank_eq (by rw [htr, Module.finrank_fin_fun])

omit [DecidableEq m] in
/-- **Second level, the minimal compressions of `R'`.** For `L ∋ diag(I₆, 0)` with `crk L = 6`,
`ncrk R = 4`, `d_{R'} = d_{Q'} = 6`, the images of the `R(B)`, `B ∈ L`, lie in a subspace of dimension at
most `4`. A minimal compression `(U, Y)` of `R(L)` either has `U` everything, or is excluded by
`d_{R'} = 6` (`Y = 0`), or has `R̄ : K^r/U → K^m/Y` of full commutative rank (excluded by `d_{Q'} = 6`), or
has `codim U = 3` and `R̄` of type `Alt₃`. -/
theorem level2_comp (hcl : Alt3Classification K) (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hr : r = 6)
    (hnR : ncrk (L.map blkR) = 4) (hker : kerR L = ⊥) (hcol : colSpanQ L = ⊤) :
    ∃ Y : Submodule K (m → K), finrank K Y ≤ 4 ∧ ∀ B ∈ L, ∀ v, B.toBlocks₂₁ *ᵥ v ∈ Y := by
  classical
  obtain ⟨U, Y, hc, hsize⟩ := exists_min_comp (L.map Rlin)
  rw [lncrk_Rlin, Module.finrank_fin_fun, hnR] at hsize
  have hUr : finrank K U ≤ r := by
    have := Submodule.finrank_le U; rwa [Module.finrank_fin_fun] at this
  have hRU : ∀ B ∈ L, ∀ u ∈ U, Rlin B u ∈ Y := fun B hB u hu =>
    hc _ (Submodule.mem_map_of_mem hB) u hu
  rcases Nat.lt_or_ge (finrank K U) r with hU | hU
  swap
  · -- `U` is everything
    have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    refine ⟨Y, by omega, fun B hB v => ?_⟩
    have := hRU B hB v (by rw [hUtop]; trivial)
    rwa [Rlin_apply] at this
  rcases Nat.eq_zero_or_pos (finrank K Y) with hY | hY
  · -- `Y = 0`: `U` lies in the common kernel of the `R(B)`, which is `0`
    exfalso
    have hY0 : Y = ⊥ := Submodule.finrank_eq_zero.mp hY
    have hUle : U ≤ kerR L := by
      intro u hu
      simp only [kerR, Submodule.mem_iInf, LinearMap.mem_ker]
      intro B hB
      have := hRU B hB u hu
      rw [hY0, Submodule.mem_bot, Rlin_apply] at this
      exact this
    rw [hker, le_bot_iff] at hUle
    rw [hUle, finrank_bot] at hsize
    omega
  -- `R(B) Q(B) = 0`
  have hRQ : ∀ B ∈ L, ∀ x, Rlin B (Qlin B x) = 0 := fun B hB x => by
    have h := (higher_id L hA hcrk hB).2 0
    rw [pow_zero, Matrix.mul_one] at h
    rw [Rlin_apply, Qlin_apply, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  -- a complement `C` of `U` and the two projections
  obtain ⟨C, hUC⟩ := Submodule.exists_isCompl U
  have hdimC : finrank K U + finrank K C = r := by
    have := Submodule.finrank_add_eq_of_isCompl hUC
    rwa [Module.finrank_fin_fun] at this
  obtain ⟨projC, hprojC⟩ : ∃ f : (Fin r → K) →ₗ[K] C, f = Submodule.projectionOnto C U hUC.symm :=
    ⟨_, rfl⟩
  obtain ⟨πU, hπU⟩ : ∃ f : (Fin r → K) →ₗ[K] U, f = Submodule.projectionOnto U C hUC := ⟨_, rfl⟩
  have hdec : ∀ v, ((πU v : U) : Fin r → K) + ((projC v : C) : Fin r → K) = v := fun v => by
    have := Submodule.projection_add_projection_eq_self hUC v
    rwa [Submodule.projection_apply, Submodule.projection_apply, ← hprojC, ← hπU] at this
  have hkerC : ∀ v, projC v = 0 ↔ v ∈ U := fun v => by
    rw [← LinearMap.mem_ker, hprojC, Submodule.ker_projectionOnto]
  -- the spaces `R̄`, `Q̄`
  obtain ⟨Rbar, hRbar⟩ : ∃ φ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] (C →ₗ[K] ((m → K) ⧸ Y)),
      ∀ B c, φ B c = Y.mkQ (Rlin B c) := ⟨sandw Y.mkQ C.subtype Rlin, fun B c => rfl⟩
  obtain ⟨Qbar, hQbar⟩ : ∃ φ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] ((n → K) →ₗ[K] C),
      ∀ B x, φ B x = projC (Qlin B x) := ⟨sandw projC LinearMap.id Qlin, fun B x => rfl⟩
  have hRbarC : ∀ B ∈ L, ∀ v, Rbar B (projC v) = Y.mkQ (Rlin B v) := fun B hB v => by
    rw [hRbar]
    conv_rhs => rw [← hdec v, map_add, map_add]
    have h0 : Y.mkQ (Rlin B (πU v : Fin r → K)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hRU B hB _ (πU v).2
    rw [h0, zero_add]
  have hRQbar : ∀ B ∈ L, ∀ x, Rbar B (Qbar B x) = 0 := fun B hB x => by
    rw [hQbar, hRbarC B hB, hRQ B hB, map_zero]
  -- `ncrk R ≤ dim Y + ncrk R̄`, so `codim U ≤ ncrk R̄`
  have hRbar_ge : r - finrank K U ≤ lncrk (L.map Rbar) := by
    obtain ⟨U₃, Y₃, hc₃, hs₃⟩ := exists_min_comp (L.map Rbar)
    have hcomp : LIsComp (L.map Rlin) (U ⊔ U₃.map C.subtype) (Y₃.comap Y.mkQ) := by
      rintro _ ⟨B, hB, rfl⟩ w hw
      obtain ⟨u, hu, c, hc', rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨c₀, hc₀, rfl⟩ := hc'
      rw [Submodule.mem_comap, map_add, map_add, Submodule.subtype_apply]
      have h0 : Y.mkQ (Rlin B u) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hRU B hB u hu
      rw [h0, zero_add, ← hRbar]
      exact hc₃ _ (Submodule.mem_map_of_mem hB) c₀ hc₀
    have hle := lncrk_le hcomp
    have hY₃ : finrank K (Y₃.comap Y.mkQ) = finrank K Y₃ + finrank K Y := by
      rw [finrank_comap_of_surjective _ (Submodule.mkQ_surjective Y), Submodule.ker_mkQ]
    have hU₃ : finrank K ↥(U ⊔ U₃.map C.subtype) = finrank K U + finrank K U₃ := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U (U₃.map C.subtype)
      have hinf : U ⊓ U₃.map C.subtype = ⊥ := by
        refine eq_bot_iff.mpr fun x hx => ?_
        obtain ⟨hxU, c₀, -, rfl⟩ := Submodule.mem_inf.mp hx
        have : (c₀ : Fin r → K) ∈ U ⊓ C := Submodule.mem_inf.mpr ⟨hxU, c₀.2⟩
        rw [hUC.inf_eq_bot, Submodule.mem_bot] at this
        rw [Submodule.mem_bot]; exact this
      rw [hinf, finrank_bot, Submodule.finrank_map_subtype_eq] at h
      omega
    rw [hY₃, hU₃, Module.finrank_fin_fun] at hle
    have hlR : lncrk (L.map Rlin) = 4 := by rw [lncrk_Rlin]; exact hnR
    have hU₃C : finrank K U₃ ≤ finrank K C := Submodule.finrank_le U₃
    omega
  -- `Q̄ ≠ 0`, since `d_{Q'} = 6`
  have hk₁ : 1 ≤ lcrk (L.map Qbar) := by
    by_contra h0
    have h0' : lcrk (L.map Qbar) = 0 := by omega
    have hle : colSpanQ L ≤ U := by
      refine iSup₂_le fun B hB => ?_
      rintro _ ⟨x, rfl⟩
      have := eq_zero_of_lcrk_eq_zero h0' (Submodule.mem_map_of_mem (f := Qbar) hB)
      have hx : projC (Qlin B x) = 0 := by rw [← hQbar, this, LinearMap.zero_apply]
      rw [hkerC, Qlin_apply] at hx
      exact hx
    rw [hcol, top_le_iff] at hle
    rw [hle, finrank_top, Module.finrank_fin_fun] at hU
    omega
  -- `R̄` does not have full commutative rank
  have hRbar_le : lncrk (L.map Rbar) ≤ finrank K C := lncrk_le_finrank_dom _
  have hlcrk_le : lcrk (L.map Rbar) ≤ finrank K C := by
    obtain ⟨f, -, h⟩ := exists_rank_eq_lcrk (L.map Rbar)
    rw [← h]; exact LinearMap.finrank_range_le f
  have hRb1 : 1 ≤ lcrk (L.map Rbar) := one_le_lcrk_of_lncrk (by omega)
  have hb := (spaceBound_one (K := K)).lin (L.map Rbar) hRb1
  have hnotfull : lcrk (L.map Rbar) < finrank K C := by
    by_contra hfull
    obtain ⟨B, hB, e1, e2⟩ := exists_generic_lin2 L Qbar Rbar
    have := rank_add_rank_le_of_comp_eq_zero (Qbar B) (Rbar B) (hRQbar B hB)
    omega
  -- so `codim U = 3`, `lcrk R̄ = 2`, `lncrk R̄ = 3`, and `R̄` is of type `Alt₃`
  obtain ⟨W', hW', hmem⟩ := lcol_three hcl (L.map Rbar) (by omega) (by omega)
  refine ⟨W'.comap Y.mkQ, ?_, fun B hB v => ?_⟩
  · rw [finrank_comap_of_surjective _ (Submodule.mkQ_surjective Y), Submodule.ker_mkQ]
    omega
  · rw [Submodule.mem_comap, ← Rlin_apply, ← hRbarC B hB]
    exact hmem _ (Submodule.mem_map_of_mem hB) _

/-- **Second level:** for `L ∋ diag(I₆, 0)` with `crk L = 6` and `ncrk L = 10`, the images of the members of
`L` span at most `10` dimensions. -/
theorem level2_lcol (hcl : Alt3Classification K) (h4 : NcrkBound K 4 6)
    (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) (hr : r = 6) (hn : ncrk L = 10) :
    finrank K (lcol (toLinSp L)) ≤ 10 := by
  have hsum := crk_blkQ_add_crk_blkR_le L hA hcrk
  have hnQ := ncrk_le_add_ncrk_blkQ L hA hcrk
  have hnR := ncrk_le_add_ncrk_blkR L hA hcrk
  have hoQ := spaceBound_one (K := K) _ _ (L.map blkQ)
  have hoR := spaceBound_one (K := K) _ _ (L.map blkR)
  have hzQ := ncrk_eq_zero_of_crk_eq_zero (L.map blkQ)
  have hzR := ncrk_eq_zero_of_crk_eq_zero (L.map blkR)
  have sb := spaceBound_two_three h4
  have h1Q : 1 ≤ crk (L.map blkQ) := by
    by_contra h
    have := hzQ (by omega)
    omega
  have h1R : 1 ≤ crk (L.map blkR) := by
    by_contra h
    have := hzR (by omega)
    omega
  have hoQ' := hoQ h1Q
  have hoR' := hoR h1R
  have hQ3 : crk (L.map blkQ) = 3 := by omega
  have hR3 : crk (L.map blkR) = 3 := by omega
  have hsQ := sb _ _ (L.map blkQ) (by omega)
  have hsR := sb _ _ (L.map blkR) (by omega)
  have hker := level2_kerR hcl L hA hcrk hr hQ3 hR3 (by omega) (by omega)
  have hcol := level2_colSpanQ hcl L hA hcrk hr hQ3 hR3 (by omega) (by omega)
  obtain ⟨Y, hY, hmem⟩ := level2_comp hcl L hA hcrk hr (by omega) hker hcol
  have := finrank_lcol_le L hA hcrk Y hmem
  omega

end Level2

section Main

variable [Infinite K]

/-- **The second level for every matrix space:** if `crk X = 6` and `ncrk X = 10`, the images of the
members of `X` span at most `10` dimensions. -/
theorem lcol_le_ten (hcl : Alt3Classification K) (h4 : NcrkBound K 4 6) {p q : Type} [Fintype p]
    [Fintype q] [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K)) (hc : crk X = 6)
    (hn : ncrk X = 10) : finrank K (lcol (toLinSp X)) ≤ 10 := by
  obtain ⟨a, b, L, hA, hcrk, hncrk, hlcol⟩ := exists_normal_form X
  have := level2_lcol hcl h4 L hA hcrk hc (by rw [hncrk, hn])
  omega

/-- **Proposition 3.5, case `r = 12`**, over an infinite field, from the classification of matrix spaces of
commutative rank at most 2 (`Alt3Classification K`) and `M(4) ≤ 6`: every matrix space with `crk = 12` has
`ncrk ≤ 21`. -/
theorem ncrkBound_twelve (hcl : Alt3Classification K) (h4 : NcrkBound K 4 6) : NcrkBound K 12 21 := by
  intro p q _ _ _ _ X hX
  have sb := spaceBound_two_three h4
  have sb4 : SpaceBound K 2 4 := fun p q _ _ _ _ Y hY => sb p q Y (by omega)
  have h22 := sb p q X (by omega)
  by_contra hcon
  obtain ⟨a, b, L, hA, hcrk, hncrk, -⟩ := exists_normal_form X
  -- Lemma 4.1 (1)–(2) with `D = 2`, `r₀ = 4`: `crk Q = 6`, `ncrk Q = 10`, `d_Q = 12`
  obtain ⟨-, hQ, hR, hnQ, hnR⟩ := lemma41_part1_normal L hA hcrk (D := 2) (r₀ := 4)
    (by omega) (by omega) (by omega) (ncrk_le_add_ncrk_blkQ L hA hcrk)
    (ncrk_le_add_ncrk_blkR L hA hcrk) (spaceBound_one _ _ _) (spaceBound_one _ _ _) (sb4 _ _ _)
    (sb4 _ _ _)
  have hcol := lemma41_dQ L hA hcrk hQ hR hnQ hnR sb4 (by omega)
  -- the second level: `d_Q ≤ 10`
  have hle := lcol_le_ten hcl h4 (L.map blkQ) (by omega) (by omega)
  have hsub := colSpanQ_le_lcol L
  rw [hcol] at hsub
  have := Submodule.finrank_mono hsub
  rw [finrank_top, Module.finrank_fin_fun] at this
  omega

/-- **Theorem 1.2 (1) for matrix spaces over an infinite field**, with the base cases `r = 5` and `r = 12`
derived from the classification of spaces of commutative rank at most 2. -/
theorem ncrk_le_H12_cl (hcl : Alt3Classification K) (h4 : NcrkBound K 4 6) (h8 : NcrkBound K 8 13) :
    ∀ r, NcrkBound K r (H12 r) :=
  ncrk_le_H12_of blockStep h4 (ncrkBound_five hcl) h8 (ncrkBound_twelve hcl h4)

/-- **Theorem 1.2 (1), `Δ(r) ≥ 3` for `r ≥ 7`**, for matrix spaces over an infinite field, with the base cases
`r = 5` and `r = 12` derived from the classification. -/
theorem ncrk_le_two_mul_sub_three_cl (hcl : Alt3Classification K) (h4 : NcrkBound K 4 6)
    (h8 : NcrkBound K 8 13) {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (L : Submodule K (Matrix m n K)) (hL : 7 ≤ crk L) : ncrk L + 3 ≤ 2 * crk L :=
  ncrk_le_two_mul_sub_three_of blockStep h4 (ncrkBound_five hcl) h8 (ncrkBound_twelve hcl h4) L hL

/-- **Theorem 1.2 (2) for matrix spaces over an infinite field**, with the base cases `r = 5` and `r = 12`
derived from the classification of spaces of commutative rank at most 2. -/
theorem ncrk_log_bound_cl (hcl : Alt3Classification K) (h4 : NcrkBound K 4 6) (h8 : NcrkBound K 8 13)
    {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K))
    (hX : 1 ≤ crk X) :
    ncrk X + (Nat.log 2 (crk X) / 3 + 1 + if 7 ≤ crk X then 1 else 0) ≤ 2 * crk X :=
  ncrk_log_bound_all h4 (ncrkBound_five hcl) h8 (ncrkBound_twelve hcl h4) X hX

end Main

end PaperIII

end
