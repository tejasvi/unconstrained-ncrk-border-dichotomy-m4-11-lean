module

public import PaperIII.Defs

/-!
# Lemma 4.1 (1)

Let `L` (in normal form `diag(I_r, 0) ∈ L`, `crk L = r`) have `ncrk L = 2r − D`, and write `Q(L)`, `R(L)` for
the blocks. The structural inputs are stated as hypotheses on the numbers involved:

* `crk Q + crk R ≤ r` and `ncrk L ≤ r + min(ncrk Q, ncrk R)` (Lemma 3.1 (2));
* `ncrk X ≤ 2 crk X − 1` for `crk X ≥ 1`, and `ncrk X = 0` for `crk X = 0` (`Δ ≥ 1`, Theorem 1.2 (1));
* `ncrk X + D ≤ 2 crk X` for `crk X ≥ r₀` (the hypothesis `Δ(t) ≥ D` for `t ≥ r₀`),

the last two for `X ∈ {Q(L), R(L)}`.

`lemma41_part1`: if `r ≥ max(D + 1, 2 r₀ + D − 1)`, then `r` is even, `crk Q = crk R = r/2` and
`ncrk Q = ncrk R = r − D`.
-/

@[expose] public section

namespace PaperIII

/-- **Lemma 4.1 (1)** (the numerical core). -/
theorem lemma41_part1 {r D r₀ n rQ rR nQ nR : ℕ}
    (hn : n + D = 2 * r) (hr1 : D + 1 ≤ r) (hr2 : 2 * r₀ + D ≤ r + 1)
    (hsum : rQ + rR ≤ r) (hnQ : n ≤ r + nQ) (hnR : n ≤ r + nR)
    (honeQ : 1 ≤ rQ → nQ + 1 ≤ 2 * rQ) (hzeroQ : rQ = 0 → nQ = 0)
    (honeR : 1 ≤ rR → nR + 1 ≤ 2 * rR) (hzeroR : rR = 0 → nR = 0)
    (hDQ : r₀ ≤ rQ → nQ + D ≤ 2 * rQ) (hDR : r₀ ≤ rR → nR + D ≤ 2 * rR) :
    r % 2 = 0 ∧ 2 * rQ = r ∧ 2 * rR = r ∧ nQ + D = r ∧ nR + D = r := by
  -- `ncrk Q, ncrk R ≥ r − D > 0`, so `crk Q, crk R ≥ 1`
  have hQ1 : 1 ≤ rQ := by
    by_contra h; have := hzeroQ (by omega); omega
  have hR1 : 1 ≤ rR := by
    by_contra h; have := hzeroR (by omega); omega
  -- `2 crk Q − 1 ≥ ncrk Q ≥ r − D` gives `crk Q ≥ r₀`
  have hQ0 : r₀ ≤ rQ := by have := honeQ hQ1; omega
  have hR0 : r₀ ≤ rR := by have := honeR hR1; omega
  have := hDQ hQ0
  have := hDR hR0
  omega


variable {K : Type*} [Field K] {r : ℕ} {m n : Type*} [Fintype n]

/-- The block `Q(B)` (top right) as a linear map. -/
def blkQ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] Matrix (Fin r) n K where
  toFun B := B.toBlocks₁₂
  map_add' _ _ := Matrix.ext fun _ _ => rfl
  map_smul' _ _ := Matrix.ext fun _ _ => rfl

/-- The block `R(B)` (bottom left) as a linear map. -/
def blkR : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] Matrix m (Fin r) K where
  toFun B := B.toBlocks₂₁
  map_add' _ _ := Matrix.ext fun _ _ => rfl
  map_smul' _ _ := Matrix.ext fun _ _ => rfl

/-- **Lemma 4.1 (1)** for a matrix space `L` with blocks `Q(L) = L.map blkQ`, `R(L) = L.map blkR`. -/
theorem lemma41_part1_space (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) {D r₀ : ℕ}
    (hn : ncrk L + D = 2 * r) (hr1 : D + 1 ≤ r) (hr2 : 2 * r₀ + D ≤ r + 1)
    (hsum : crk (L.map blkQ) + crk (L.map blkR) ≤ r)
    (hnQ : ncrk L ≤ r + ncrk (L.map blkQ)) (hnR : ncrk L ≤ r + ncrk (L.map blkR))
    (honeQ : 1 ≤ crk (L.map blkQ) → ncrk (L.map blkQ) + 1 ≤ 2 * crk (L.map blkQ))
    (hzeroQ : crk (L.map blkQ) = 0 → ncrk (L.map blkQ) = 0)
    (honeR : 1 ≤ crk (L.map blkR) → ncrk (L.map blkR) + 1 ≤ 2 * crk (L.map blkR))
    (hzeroR : crk (L.map blkR) = 0 → ncrk (L.map blkR) = 0)
    (hDQ : r₀ ≤ crk (L.map blkQ) → ncrk (L.map blkQ) + D ≤ 2 * crk (L.map blkQ))
    (hDR : r₀ ≤ crk (L.map blkR) → ncrk (L.map blkR) + D ≤ 2 * crk (L.map blkR)) :
    r % 2 = 0 ∧ 2 * crk (L.map blkQ) = r ∧ 2 * crk (L.map blkR) = r ∧
      ncrk (L.map blkQ) + D = r ∧ ncrk (L.map blkR) + D = r :=
  lemma41_part1 hn hr1 hr2 hsum hnQ hnR honeQ hzeroQ honeR hzeroR hDQ hDR

end PaperIII

end
