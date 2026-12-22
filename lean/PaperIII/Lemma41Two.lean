module

public import PaperIII.Lemma41
public import PaperIII.HigherId
public import PaperIII.Generic
public import PaperIII.Thm12One

/-!
# Lemma 4.1 (2): `d_R = r`

`L ∋ diag(I_r, 0)`, `crk L = r` over an infinite field, with (from Lemma 4.1 (1)) `crk Q(L) = crk R(L) = r/2`,
`ncrk Q(L) = r − D`, and the hypothesis `ncrk X ≤ 2 crk X − D` for every matrix space `X` with `crk X ≥ r₀`.
Let `E = W_R^⊥ = ⋂_{B ∈ L} ker R(B)` (so `d_R = r − dim E`). If `r ≥ 2 r₀ + 2D`, then `E = 0`, i.e. `d_R = r`.

Proof (the paper's): `R(L)` has the compression `(E, 0)`, so `dim E ≤ D`. A generic `B` has
`rank Q(B) = rank R(B) = r/2`; then `R Q = 0` forces `im Q(B) = ker R(B) ⊇ E`, so the projection
`Q̄ = P ∘ Q` along `E` (here: `P` a projection with kernel `E`) has `crk Q̄ = r/2 − e`, and lifting a minimal
compression of `Q̄` costs at most `e` rows: `r − D ≤ e + 2(r/2 − e) − D`.

* `kerR`, `colSpanQ`, `exists_rank_eq_crk_map`, `lemma41_dR`, `lemma41_dQ`.
* `crk_blkQ_add_crk_blkR_le` — `crk Q(L) + crk R(L) ≤ r` (from `R(B) Q(B) = 0` at a generic `B`), and
  `lemma41_part1_normal` — Lemma 4.1 (1) in normal form, with this and `ncrk X = 0` for `crk X = 0`
  discharged.
-/

@[expose] public section

namespace PaperIII

open Matrix Module

variable {K : Type*} [Field K]

/-- The rank of some element of `L.map φ` equals `crk (L.map φ)`. -/
theorem exists_rank_eq_crk_map {m n p q : Type*} [Fintype q] (L : Submodule K (Matrix m n K))
    (φ : Matrix m n K →ₗ[K] Matrix p q K) : ∃ B ∈ L, (φ B).rank = crk (L.map φ) := by
  have hne : ((fun A : Matrix p q K => A.rank) '' ((L.map φ : Submodule K _) : Set (Matrix p q K))).Nonempty :=
    ⟨_, 0, (L.map φ).zero_mem, rfl⟩
  have hbdd : BddAbove ((fun A : Matrix p q K => A.rank) '' ((L.map φ : Submodule K _) : Set (Matrix p q K))) :=
    ⟨Fintype.card q, by rintro _ ⟨A, -, rfl⟩; exact A.rank_le_card_width⟩
  obtain ⟨A, hA, hrank⟩ := Nat.sSup_mem hne hbdd
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hA
  exact ⟨B, hB, hrank⟩

variable {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- `E = ⋂_{B ∈ L} ker R(B)` (the annihilator of the row space of `R(L)`). -/
noncomputable def kerR (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) : Submodule K (Fin r → K) :=
  ⨅ (B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) (_ : B ∈ L), LinearMap.ker B.toBlocks₂₁.mulVecLin

/-- `finrank (map f S) + finrank E = finrank S` when `E = ker f ≤ S`. -/
theorem finrank_map_add_of_ker_le {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (S : Submodule K V) (h : LinearMap.ker f ≤ S) :
    finrank K (S.map f) + finrank K (LinearMap.ker f) = finrank K S := by
  have := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at this
  rw [← this, (Submodule.comapSubtypeEquivOfLe h).finrank_eq]

/-- `finrank (comap f Y) ≤ finrank Y + finrank (ker f)`. -/
theorem finrank_comap_le {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (f : V →ₗ[K] W) (Y : Submodule K W) :
    finrank K (Y.comap f) ≤ finrank K Y + finrank K (LinearMap.ker f) := by
  have := LinearMap.finrank_range_add_finrank_ker (f.domRestrict (Y.comap f))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at this
  have h1 : finrank K ((Y.comap f).map f) ≤ finrank K Y :=
    Submodule.finrank_mono (Submodule.map_comap_le f Y)
  have h2 : finrank K ((LinearMap.ker f).comap (Y.comap f).subtype) ≤ finrank K (LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq]
    exact Submodule.finrank_mono (Submodule.map_comap_le _ _)
  omega

/-- `crk Q(L) + crk R(L) ≤ r` for `L ∋ diag(I_r, 0)` with `crk L = r` over an infinite field: at a generic
`B`, `R(B) Q(B) = 0` (Lemma 3.1 (1)) gives `rank Q(B) ≤ dim ker R(B) = r − rank R(B)`. -/
theorem crk_blkQ_add_crk_blkR_le [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) :
    crk (L.map blkQ) + crk (L.map blkR) ≤ r := by
  obtain ⟨BQ, hBQ, hrBQ⟩ := exists_rank_eq_crk_map L blkQ
  obtain ⟨BR, hBR, hrBR⟩ := exists_rank_eq_crk_map L blkR
  let cQ : RankCond K (Fin r ⊕ m) (Fin r ⊕ n) := ⟨Fin r, n, blkQ, crk (L.map blkQ)⟩
  let cR : RankCond K (Fin r ⊕ m) (Fin r ⊕ n) := ⟨m, Fin r, blkR, crk (L.map blkR)⟩
  obtain ⟨B, hB, hall⟩ := exists_common L [cQ, cR] (by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨BQ, hBQ, hrBQ.ge⟩
    · exact ⟨BR, hBR, hrBR.ge⟩)
  have hq1 : crk (L.map blkQ) ≤ (blkQ B).rank := hall cQ (by simp)
  have hr1 : crk (L.map blkR) ≤ (blkR B).rank := hall cR (by simp)
  have hRQ : B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := by
    have := (higher_id L hA hcrk hB).2 0
    rwa [pow_zero, Matrix.mul_one] at this
  have hker : finrank K (LinearMap.ker B.toBlocks₂₁.mulVecLin) + (blkR B).rank = r := by
    have := LinearMap.finrank_range_add_finrank_ker B.toBlocks₂₁.mulVecLin
    simp only [finrank_fin_fun] at this
    show _ + finrank K (LinearMap.range B.toBlocks₂₁.mulVecLin) = r
    omega
  have hSle : LinearMap.range B.toBlocks₁₂.mulVecLin ≤ LinearMap.ker B.toBlocks₂₁.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hRQ,
      Matrix.zero_mulVec]
  have hQle : (blkQ B).rank ≤ finrank K (LinearMap.ker B.toBlocks₂₁.mulVecLin) :=
    Submodule.finrank_mono hSle
  omega

/-- **Lemma 4.1 (1)** in normal form (`diag(I_r, 0) ∈ L`, `crk L = r`, infinite field). Compared with
`lemma41_part1_space`, the inputs `crk Q + crk R ≤ r` and `ncrk X = 0` for `crk X = 0` are proved. The
remaining inputs are `ncrk L ≤ r + ncrk Q`, `ncrk L ≤ r + ncrk R` (Lemma 3.1 (2)), `Δ ≥ 1` on `Q`, `R`, and
the hypothesis `Δ(t) ≥ D` for `t ≥ r₀` on `Q`, `R`. -/
theorem lemma41_part1_normal [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {D r₀ : ℕ}
    (hn : ncrk L + D = 2 * r) (hr1 : D + 1 ≤ r) (hr2 : 2 * r₀ + D ≤ r + 1)
    (hnQ : ncrk L ≤ r + ncrk (L.map blkQ)) (hnR : ncrk L ≤ r + ncrk (L.map blkR))
    (honeQ : 1 ≤ crk (L.map blkQ) → ncrk (L.map blkQ) + 1 ≤ 2 * crk (L.map blkQ))
    (honeR : 1 ≤ crk (L.map blkR) → ncrk (L.map blkR) + 1 ≤ 2 * crk (L.map blkR))
    (hDQ : r₀ ≤ crk (L.map blkQ) → ncrk (L.map blkQ) + D ≤ 2 * crk (L.map blkQ))
    (hDR : r₀ ≤ crk (L.map blkR) → ncrk (L.map blkR) + D ≤ 2 * crk (L.map blkR)) :
    r % 2 = 0 ∧ 2 * crk (L.map blkQ) = r ∧ 2 * crk (L.map blkR) = r ∧
      ncrk (L.map blkQ) + D = r ∧ ncrk (L.map blkR) + D = r :=
  lemma41_part1_space L hn hr1 hr2 (crk_blkQ_add_crk_blkR_le L hA hcrk) hnQ hnR honeQ
    (ncrk_eq_zero_of_crk_eq_zero _) honeR (ncrk_eq_zero_of_crk_eq_zero _) hDQ hDR

/-- **Lemma 4.1 (2), `d_R = r`.** -/
theorem lemma41_dR [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {D r₀ : ℕ}
    (hQ : 2 * crk (L.map blkQ) = r) (hR : 2 * crk (L.map blkR) = r)
    (hnQ : ncrk (L.map blkQ) + D = r) (hnR : ncrk (L.map blkR) + D = r)
    (hgen : ∀ (p q : Type) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
      (X : Submodule K (Matrix p q K)), r₀ ≤ crk X → ncrk X + D ≤ 2 * crk X)
    (hr : 2 * r₀ + 2 * D ≤ r) : kerR L = ⊥ := by
  set E := kerR L with hE
  set e := finrank K E with he
  -- `R(L)` has the compression `(E, 0)`: `r − D ≤ r − e`
  have heD : e ≤ D := by
    have hcomp : ncrk (L.map blkR) ≤ 0 + (Fintype.card (Fin r) - finrank K E) := by
      refine Nat.sInf_le ⟨E, ⊥, fun A hA u hu => ?_, by simp⟩
      obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hA
      have : u ∈ LinearMap.ker B.toBlocks₂₁.mulVecLin :=
        (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hu B) hB
      simpa [blkR] using this
    have hEle : e ≤ r := by
      have := Submodule.finrank_le E; simpa using this
    simp only [Fintype.card_fin] at hcomp
    omega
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
  -- `rank (P Q(B)) = r/2 − e`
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
  -- `ncrk (P Q(L)) ≤ 2 crk (P Q(L)) − D`, with `crk (P Q(L)) = r/2 − e ≥ r₀`
  have hcrkφ : crk (L.map φ) + e = crk (L.map blkQ) := by omega
  have := hgen (Fin r) n (L.map φ) (by omega)
  have he0 : e = 0 := by omega
  exact Submodule.finrank_eq_zero.mp he0


/-- `V_Q = ⋁_{B ∈ L} im Q(B)` (the column space of `Q(L)`). -/
noncomputable def colSpanQ (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) : Submodule K (Fin r → K) :=
  ⨆ (B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) (_ : B ∈ L), LinearMap.range B.toBlocks₁₂.mulVecLin

/-- **Lemma 4.1 (2), `d_Q = r`.** -/
theorem lemma41_dQ [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {D r₀ : ℕ}
    (hQ : 2 * crk (L.map blkQ) = r) (hR : 2 * crk (L.map blkR) = r)
    (hnQ : ncrk (L.map blkQ) + D = r) (hnR : ncrk (L.map blkR) + D = r)
    (hgen : ∀ (p q : Type) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
      (X : Submodule K (Matrix p q K)), r₀ ≤ crk X → ncrk X + D ≤ 2 * crk X)
    (hr : 2 * r₀ + 2 * D ≤ r) : colSpanQ L = ⊤ := by
  set V := colSpanQ L with hV
  set d := finrank K V with hd
  have hdr : d ≤ r := by have := Submodule.finrank_le V; simpa using this
  -- `Q(L)` has the compression `(⊤, V)`: `r − D ≤ d`
  have hDd : r ≤ d + D := by
    have hcomp : ncrk (L.map blkQ) ≤ finrank K V + (Fintype.card n - finrank K (⊤ : Submodule K (n → K))) := by
      refine Nat.sInf_le ⟨⊤, V, fun A hA u _ => ?_, rfl⟩
      obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hA
      have : B.toBlocks₁₂ *ᵥ u ∈ LinearMap.range B.toBlocks₁₂.mulVecLin := ⟨u, rfl⟩
      exact (le_iSup₂ (f := fun (B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) (_ : B ∈ L) =>
        LinearMap.range B.toBlocks₁₂.mulVecLin) B hB) this
    simp only [finrank_top, Module.finrank_fintype_fun_eq_card, Nat.sub_self, add_zero] at hcomp
    omega
  -- a projection `P` onto `V`
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl V
  set P : (Fin r → K) →ₗ[K] (Fin r → K) := V.subtype ∘ₗ Submodule.projectionOnto V C hC with hP
  have hrangeP : LinearMap.range P = V := by
    rw [hP, LinearMap.range_comp, Submodule.range_projectionOnto, Submodule.map_top, Submodule.range_subtype]
  have hkerP : finrank K (LinearMap.ker P) + d = r := by
    have := LinearMap.finrank_range_add_finrank_ker P
    rw [hrangeP, finrank_fin_fun] at this
    omega
  set Pm : Matrix (Fin r) (Fin r) K := LinearMap.toMatrix' P with hPm
  have hPm_lin : Pm.mulVecLin = P := by rw [hPm, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  let φ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] Matrix m (Fin r) K :=
    { toFun := fun B => B.toBlocks₂₁ * Pm
      map_add' := fun A B => by
        rw [show (A + B).toBlocks₂₁ = A.toBlocks₂₁ + B.toBlocks₂₁ from Matrix.ext fun _ _ => rfl,
          Matrix.add_mul]
      map_smul' := fun c A => by
        rw [show (c • A).toBlocks₂₁ = c • A.toBlocks₂₁ from Matrix.ext fun _ _ => rfl,
          Matrix.smul_mul]; rfl }
  -- a generic `B`
  obtain ⟨BQ, hBQ, hrBQ⟩ := exists_rank_eq_crk_map L blkQ
  obtain ⟨BR, hBR, hrBR⟩ := exists_rank_eq_crk_map L blkR
  obtain ⟨Bφ, hBφ, hrBφ⟩ := exists_rank_eq_crk_map L φ
  let cQ : RankCond K (Fin r ⊕ m) (Fin r ⊕ n) := ⟨Fin r, n, blkQ, crk (L.map blkQ)⟩
  let cR : RankCond K (Fin r ⊕ m) (Fin r ⊕ n) := ⟨m, Fin r, blkR, crk (L.map blkR)⟩
  let cφ : RankCond K (Fin r ⊕ m) (Fin r ⊕ n) := ⟨m, Fin r, φ, crk (L.map φ)⟩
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
  -- `im Q(B) = ker R(B) ⊆ V`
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
  have hSV : S ≤ V := le_iSup₂ (f := fun (B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) (_ : B ∈ L) =>
    LinearMap.range B.toBlocks₁₂.mulVecLin) B hB
  -- `rank (R(B) P) = d − r/2`
  have hφrank : (φ B).rank + (blkQ B).rank = d := by
    have hrange : LinearMap.range (φ B).mulVecLin = V.map B.toBlocks₂₁.mulVecLin := by
      show LinearMap.range (B.toBlocks₂₁ * Pm).mulVecLin = _
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hPm_lin, hrangeP]
    have := finrank_map_add_of_ker_le B.toBlocks₂₁.mulVecLin V (hSeq ▸ hSV)
    rw [← hSeq] at this
    show finrank K (LinearMap.range (φ B).mulVecLin) + finrank K S = d
    rw [hrange]; exact this
  -- pushing a minimal compression of `R(L) P` through `P` costs at most `r − d` columns
  have hlift : ncrk (L.map blkR) + d ≤ r + ncrk (L.map φ) := by
    obtain ⟨U, Y, hc, hsize⟩ := Nat.sInf_mem (s := {k | ∃ U Y, IsCompression (L.map φ) U Y ∧
        finrank K Y + (Fintype.card (Fin r) - finrank K U) = k}) ⟨_, ⊤, ⊤, fun _ _ _ _ => trivial, rfl⟩
    have hcomp : IsCompression (L.map blkR) (U.map P) Y := by
      intro A hA u hu
      obtain ⟨B', hB', rfl⟩ := Submodule.mem_map.mp hA
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hu
      have := hc (φ B') (Submodule.mem_map_of_mem hB') w hw
      show B'.toBlocks₂₁ *ᵥ (P w) ∈ Y
      rw [← hPm_lin, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      exact this
    -- `dim P(U) ≥ dim U − (r − d)`
    have hdimU : finrank K U ≤ finrank K (U.map P) + (r - d) := by
      have := LinearMap.finrank_range_add_finrank_ker (P.domRestrict U)
      rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at this
      have hk : finrank K ((LinearMap.ker P).comap U.subtype) ≤ finrank K (LinearMap.ker P) := by
        rw [← Submodule.finrank_map_subtype_eq]
        exact Submodule.finrank_mono (Submodule.map_comap_le _ _)
      omega
    have key : ncrk (L.map blkR) ≤ finrank K Y + (Fintype.card (Fin r) - finrank K (U.map P)) :=
      Nat.sInf_le ⟨U.map P, Y, hcomp, rfl⟩
    have hsize' : ncrk (L.map φ) = finrank K Y + (Fintype.card (Fin r) - finrank K U) := hsize.symm
    have hU : finrank K U ≤ r := by have := Submodule.finrank_le U; simpa using this
    simp only [Fintype.card_fin] at key hsize'
    omega
  -- `ncrk (R(L) P) ≤ 2 crk (R(L) P) − D`, with `crk (R(L) P) = d − r/2 ≥ r₀`
  have hcrkφ : crk (L.map φ) + crk (L.map blkQ) = d := by omega
  have := hgen m (Fin r) (L.map φ) (by omega)
  have hd' : d = r := by omega
  exact Submodule.eq_top_of_finrank_eq (by rw [← hd, hd', finrank_fin_fun])

end PaperIII

end
