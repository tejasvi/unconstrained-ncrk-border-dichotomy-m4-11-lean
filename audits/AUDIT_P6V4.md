# Audit: Paper VI, Theorem 1.3(1) in the case δ = 0

**Modules audited:** `lean/PaperVI/BorderPoly.lean` (619 lines), `lean/PaperVI/BorderDelta0.lean` (448 lines) and the check module `lean/PaperVICheck/AxBorderDelta0.lean` (78 lines).

**Paper:** Paper VI, `main.tex`. Theorem 1.3 is at lines 130–155: the setting at 131–135 and part (1) at 137–141. The proof of part (1) is at lines 429–447: the common setup at 429–434, the case δ = 0 at line 436, and the compression step behind "consequently `ncrk(M) ≤ k_Q + k_R + δ`" at line 447.

**Method:** read-only. No Lean tooling was run. Small Python tools computed SHA-256 hashes, declaration lists and dependency lists, and parsed the clean-build log. I re-derived by hand every proof step listed under (b).

## Verdicts

| Section | Verdict |
|---|---|
| (a) Statement | PASS |
| (b) Proofs | PASS with nits |
| (c) Byte identity | PASS with nits |
| (d) Build | PASS with nits |
| (e) Docstrings | PASS with nits |
| **Overall** | **PASS with nits** |

No finding affects the correctness of `PaperVI.thm13_1_delta0` or its faithfulness to the paper.

## (a) Statement: PASS

`PaperVI.thm13_1_delta0` is at `lean/PaperVI/BorderDelta0.lean`, lines 362–372. It is stated for a field `K` with `[IsAlgClosed K]` and arbitrary finite index types `pR pQ kR kQ`.

- **Data.** The inputs are `P : Fin 3 → Matrix pR pQ K`, `B : Fin 3 → Matrix pR kR K` and `C : Fin 3 → Matrix kQ pQ K`, with `P(z) = ∑ i, z i • P i` and likewise for `B` and `C`. These are the paper's homogeneous degree-1 matrices in `t, x, y` over `F̄`, with `z = (t, x, y)`.
  - `Matrix.fromBlocks (P i) (B i) (C i) 0` has rows `pR ⊕ kQ` and columns `pQ ⊕ kR`. This is the paper's `M = (P B; C 0_{k_Q × k_R})`.
- **Field.** An algebraically closed `K` is the paper's `F̄`. Every object in Theorem 1.3 lives over `F̄`: the entries of `P, B, C`, the constants `W, A`, and `crk` and `ncrk`. Nothing is lost.
- **Borders.**
  - `hB` says `rank (∑ i, z i • B i) = card kR` for every `z ≠ 0`.
  - `hC` says `rank (∑ i, z i • C i) = card kQ` for every `z ≠ 0`.
  - These are exactly "constant column rank `k_R`" and "constant row rank `k_Q`" at every point of `ℙ²_{F̄}`.
- **δ = 0.** `hδ` says `crk (span K {M₀, M₁, M₂}) ≤ card kQ + card kR`.
  - The span of the three coefficient matrices is exactly `{M(z) : z ∈ K³}`. So its `crk` (`TensorRanksII.crk`, the largest rank in the space) is the paper's `crk(M)`, which Paper VI line 64 defines as the largest rank over `F̄`.
  - On its face the assumption says `δ ≤ 0`. The paper's `δ ≥ 0` holds automatically: if `k_Q + k_R ≥ 1`, then at any `z ≠ 0`, `rank M(z) ≥ rank B(z) + rank C(z) = k_R + k_Q`.
  - So `hδ` is exactly `δ = 0` and never stronger. The Lean statement does not restate `δ ≥ 0`, and it does not need to.
- **Conclusions.**
  - `∃ W : Matrix kR pQ K, ∃ A : Matrix pR kQ K, ∀ i, P i = B i * W + A * C i` is the paper's `P = B W + A C`. The constants are `W ∈ Mat_{k_R × p_Q}` and `A ∈ Mat_{p_R × k_Q}`, the sizes the paper gives.
  - Here `P_1` is absent, which loses nothing: `ncrk(P_1) = 0` forces `P_1 = 0`.
  - `ncrk (span …) ≤ card kQ + card kR` is `ncrk(M) ≤ k_Q + k_R + δ` at `δ = 0`.
  - `TensorRanksII.ncrk` is the smallest `dim Y + codim U` over compressions with `A(U) ⊆ Y`. This matches Paper VI line 64, which defines `ncrk` as the smallest `p + q` of a `(p, q)`-compression over `F̄`.
- **Empty borders.** `kR` and `kQ` are arbitrary `Fintype`s, with no nonemptiness assumption.
  - If `card kR = 0`, `hB` holds trivially and the first conclusion becomes `P = A C`.
  - If `card kQ = 0`, `hC` holds trivially and the first conclusion becomes `P = B W`.
  - Empty `pR` or `pQ` is also allowed.
- **Missing or stronger assumptions.** None. The theorem has no named input. Its only assumptions are that `K` is algebraically closed, plus the paper's border and `δ = 0` conditions.
  - It does not use the paper's parenthetical `dim M ≤ 3` (with equality when `k_Q + k_R ≥ 1`). That fact follows from the border conditions anyway.
  - It is slightly more general than the paper, since it does not assume the three coefficient matrices are independent.
- **Not claimed, correctly.** The case `δ = 1` and parts (2)–(3) are not claimed. Part (3) is formalized in `lean/PaperVI/Instanton.lean` and `lean/PaperVI/BorderTable.lean`, which are unchanged.

## (b) Proofs: PASS with nits

I re-derived each step:

1. **`exists_poly_left_inv`** (lines 127–163).
   - The maximal minors `det M_J` (`J : n → m`) generate an ideal `(g)` of the PID `K[X]`.
   - Suppose `g` is not a unit. Then `deg g ≠ 0` (this includes `g = 0`), so `g` has a root `c`, since `K` is algebraically closed.
   - `M(c)` is injective, so some `det M(c)_J ≠ 0` (`exists_rows_det_ne_zero`). But `det M_J ∈ (g)` vanishes at `c`, and evaluation commutes with `det`. This is a contradiction.
   - So `1 = ∑ λ_J det M_J`. Then `L = ∑ λ_J adj(M_J) S_J` gives `L M = ∑ λ_J det(M_J) I = I` by Cramer's rule.
   - The edge cases are sound. For empty `n` there is one `J`, with `det = 1`. For empty `m` and nonempty `n` the injectivity assumption is false.
   - `exists_poly_right_inv` follows by transposition.
2. **`ker_sub_range_of_rank_le`** (lines 358–423).
   - Suppose `C v = 0` and `P v ∉ im B`. Let `G` be a right inverse of `C`.
   - Put `T(a, b, c) = (G a + c v, b)`. Then `M T(a, b, c) = (P(G a + c v) + B b, a)`.
   - A kernel element has `a = 0`, and then `c P v + B b = 0`. If `c ≠ 0`, then `P v ∈ im B`, so `c = 0`. Then `B b = 0`, so `b = 0`.
   - So `M ∘ T` is injective on a space of dimension `k_Q + k_R + 1`. This contradicts `rank M ≤ k_Q + k_R`.
3. **`pencil_unique`** (lines 435–473).
   - On the chart, `A C(X) = −B(X) W`.
   - `C(c)` is surjective for every `c`, so item 1 gives a polynomial right inverse `G` of `C(X)`. Then `A = B(X) Y` with `Y = −W G`.
   - Since `A` is constant, comparing coefficients of degree `N + 1` gives `0 = B₀ Y_{N+1} + B₁ Y_N`.
   - `B₁` is injective, so downward induction from above `deg Y` gives `Y = 0`. Hence `A = 0`, and then `B₀ W = 0` gives `W = 0`.
   - The proof uses only `B` at `(1 : 0)` and `(0 : 1)`, and `C` on the chart.
4. **`local_decomp`** (lines 476–495).
   - Assume `L B = 1` and `C G = 1`. Then `(1 − G C) x ∈ ker C`, so `P(1 − G C) x = B w` for some `w`.
   - Then `B L P (1 − G C) x = B w`. Hence `P = P G C + B (L P (1 − G C))`.
5. **`pencil_exists`, `reduce_step`, `reduce_all`** (lines 498–615).
   - Take the polynomial one-sided inverses: `L` for `B(X)` and `G` for `C(X)`. The identity of item 4 then holds at every `c`. Since `K` is infinite, it holds over `K[X]` (`polyMat_ext`).
   - Reduction step: suppose `deg A ≤ D + 1` and `deg W ≤ D + 1`. The coefficient of degree `D + 2` gives `A_{D+1} C₁ + B₁ W_{D+1} = 0`.
   - Put `Y₀ = W_{D+1} G₁`, where `C₁ G₁ = 1`. Then `B₁ Y₀ = −A_{D+1}`, and since `B₁` is injective, `Y₀ C₁ = W_{D+1}`.
   - Replacing `(A, W)` by `(A + X^D B(X) Y₀, W − X^D Y₀ C(X))` keeps the identity and removes degree `D + 1`.
   - Base case, degree 0: the coefficients of degree 0 and 1 give `P₀ = A C₀ + B₀ W` and `P₁ = A C₁ + B₁ W`.
   - Full rank at `(0 : 1)` (`B₁` injective, `C₁` surjective) is used exactly in the reduction step.
6. **`border_delta0`** (lines 187–355).
   - For each `c`, the line `span(e₀ + c e₁, e₂)` carries the pencils `(X₀ + c X₁, X₂)`.
   - The border assumptions at `z = (s, s c, r) ≠ 0` give constant full rank on `ℙ¹`. The kernel assumption at `z = (1, c, d)` covers the chart.
   - The vectorized system is `E(c) u = (A(C₀ + cC₁) + (B₀ + cB₁)W, A C₂ + B₂ W)`, built with `sysMat` and `lineSys`. I checked the vectorization entry by entry.
   - By item 3, `E(c)` is injective for every `c`, so `E(X)` has a polynomial left inverse `L`.
   - Put `Xv = L · rhs`, with `rhs = (P₀ + X P₁, P₂)`. For every `c`, item 5 gives `u_c` with `E(c) u_c = rhs(c)`, so `Xv(c) = L(c) E(c) u_c = u_c`. Hence `E · Xv = rhs` over `K[X]`.
   - Write `E = E₀ + X E₁`, with `E₁ = (sysMat(B₁, C₁); 0)`. For `N ≥ 1`:
     - the `e₂`-rows in degree `N` give `sysMat(B₂, C₂) Xv_N = 0`;
     - the first block in degree `N + 1` gives `sysMat(B₀, C₀) Xv_{N+1} + sysMat(B₁, C₁) Xv_N = 0`.
   - Downward induction: once `Xv_{N+1} = 0`, `Xv_N` solves the homogeneous system on `span(e₁, e₂)`. Item 3, applied to `(B₁, B₂), (C₁, C₂)`, then gives `Xv_N = 0`.
   - So `Xv` is constant. Degree 0 gives `P_i = A C_i + B_i W` for `i = 0, 2`, and degree 1 gives it for `i = 1`.
7. **`thm13_1_delta0`** (lines 373–444).
   - The rank conditions give injectivity.
   - For `z ≠ 0`, `M(z)` lies in the span, so `rank M(z) ≤ crk ≤ k_Q + k_R`. Item 2 then gives the kernel condition. At `z = 0` the condition is trivial (`w = 0`).
   - Compression: `U = {(v, −W v)}` has dimension `p_Q`, and `Y = {(A x, x)}` has dimension `k_Q`.
   - `M(z)(v, −W v) = (P(z) v − B(z) W v, C(z) v) = (A C(z) v, C(z) v) ∈ Y`.
   - The size is `k_Q + (p_Q + k_R − p_Q) = k_Q + k_R`.
   - This is the paper's own compression step at line 447, with `P_1 = 0`. Clearing `P` by the column operation `W` and the row operation `A` leaves `(0 B; C 0)`, which is covered by the `k_R` columns of `B` and the `k_Q` rows of `C`.

**Other checks on the three files.**
- No `sorry`, `admit`, `axiom`, `native_decide` or `set_option` appears, not even in comments.
- There is no `instance`, `attribute`, `notation`, `macro`, `unsafe` or other command that changes the environment, and no unusual Unicode.
- None of the 69 declarations has the same name as a declaration elsewhere in the tree.
- The bound names `C` and `X` shadow `Polynomial.C` and `Polynomial.X` only locally. Where `Polynomial.C` is meant, `lineSys` and `border_delta0` write it out in full.

**Finding 1 (nit, cosmetic).**
- *Location:* `lean/PaperVI/BorderPoly.lean`, lines 86/89, 251 and 338.
- *Issue:* `mapC_coeff_zero` and `eq_mapC_of_coeffs` are not used anywhere; the check module only prints them. Separately, the row selector is defined as `rowPick`, but its lemma is named `rowSel_mul`.
- *Fix:* remove the two unused lemmas, or keep them on purpose. Rename `rowSel_mul` to `rowPick_mul`. Any change also needs the check module's list updated and a new build.

## (c) Byte identity: PASS with nits

- The released version-3 tree `lean/` and the source tree share 141 files, all byte-identical by SHA-256. These are all 141 Lean modules of the release. Neither tree has symbolic links or files with multiple hard links.
- The source tree is the version-3 build tree plus the three new files. Its `DEPS.txt` is the version-3 build list with exactly three lines appended:
  - `PaperVI/BorderPoly.lean` (no import from the record; it imports only Mathlib),
  - `PaperVI/BorderDelta0.lean PaperVI/BorderPoly.lean TensorRanksII/NcrkDefs.lean`,
  - `PaperVICheck/AxBorderDelta0.lean PaperVI/BorderDelta0.lean`.
- These three lines match the imports of the new files exactly. The whole `DEPS.txt` (144 entries for 144 modules) matches every module's imports from the record and is in dependency order.

**Finding 2 (nit, packaging).**
- *Location:* the source tree compared with the released `lean/`.
- *Issue:* the release has four packaging files that the source tree lacks: `lean/BUILD_ORDER.txt`, `lean/LICENSE`, `lean/lakefile.toml` and `lean/lean-toolchain`. They are missing, not changed. `DEPS.txt` is a build-tree file and is not part of the release.
- *Fix:* when the modules are released, keep the four files and add the three modules to `lean/BUILD_ORDER.txt`.
  - The `lakefile.toml` globs `PaperVI.+` and `PaperVICheck.+` already cover the new modules, and `lean-toolchain` (`v4.35.0`) matches the build.
  - Also update the release description. Its coverage table still lists Theorem 1.3(1)–(2) as not formalized. It should list part (1) for `δ = 0` as `thm13_1_delta0`, with no named input, over algebraically closed fields.

## (d) Build: PASS with nits

- **`RESULTS.txt`.** All 144 modules have `rc=0`.
  - Each timing record shows exit status 0 and the correct source file, compiled by Lean `v4.35.0` with `autoImplicit=false` and `relaxedAutoImplicit=false` (as in the release's `lakefile.toml`), single-threaded and without asynchronous elaboration.
  - No module started before all its imports had finished (timestamps have one-second resolution).
- **Outputs.** Every `.out` file is empty except those of the four check modules: `AxBorderTable` (13 lines), `AxNoNamedInput` (36), `AxPaperVI` (171) and `AxBorderDelta0` (69).
  - In each, the line count equals the number of `#print axioms` commands, and the names appear in the same order.
  - Every axiom set is within `[propext, Classical.choice, Quot.sound]`. Several are smaller: `rowPick`, `unA`, `unW` and `sysMat` use only `[Quot.sound]`, and `vecAW` uses none.
  - The outputs of the 141 unchanged modules are byte-identical to those in the released version-3 build log.
- **`SOURCES.sha256`.** It has 145 entries, exactly the 145 files of the source tree, and all hashes match. The log's `DEPS.txt` is identical to the tree's.
- **Check module coverage.** `lean/PaperVICheck/AxBorderDelta0.lean` prints all 69 declarations of the two new modules (45 in `BorderPoly`, 24 in `BorderDelta0`), in declaration order, and nothing else. `thm13_1_delta0` and `border_delta0` depend on `[propext, Classical.choice, Quot.sound]`.

**Finding 3 (nit, publication).**
- *Location:* the clean-build log.
- *Issue:* the log is not yet in publishable form.
  - The first line of `RESULTS.txt` names the build host.
  - The 144 timing files contain absolute paths on the build machine.
  - The folder also holds an extra hash list of the transferred build tools.
  - The Mathlib revision is not recorded in the log.
  - By contrast, the released version-3 build log has the host redacted and holds only `.out` files, `RESULTS.txt` and `SOURCES.sha256`.
- *Fix:* sanitize the log the same way before publishing: redact the host, and drop the timing files and the extra list. Record the Mathlib revision in the verification record, as was done for version 3.

## (e) Docstrings: PASS with nits

- **Scope.** Every docstring limits the claim to `δ = 0`. The `BorderPoly` header says "in the case `δ = 0`"; the `BorderDelta0` title and `thm13_1_delta0` say "case `δ = 0`".
- **No sheaf cohomology.** "Without sheaf cohomology" and "uses no sheaf cohomology" are accurate.
  - The modules import only Mathlib files on matrices and linear algebra, polynomials, principal ideal domains and algebraic closure, plus `lean/TensorRanksII/NcrkDefs.lean`.
  - The argument uses only one-variable polynomials `K[X]`.
- **Paper attribution.** The docstrings attribute the `H¹(ℙ², 𝒪(d)) = 0` route to the paper. That is correct: the paper uses it at line 436.
- **Declaration docstrings.** The remaining declaration docstrings match their statements (`exists_poly_left_inv`, `exists_poly_right_inv`, `ker_sub_range_of_rank_le`, `pencil_unique`, `pencil_exists`, `local_decomp`, `chartMat`, `lineSys`, `border_delta0`, `thm13_1_delta0` and the rest).

**Finding 4 (nit).**
- *Location:* the paper line citations in three places:
  - `lean/PaperVI/BorderPoly.lean` line 21 ("`main.tex` lines 130–147");
  - `lean/PaperVI/BorderDelta0.lean` line 11 ("`main.tex` lines 130–147");
  - `lean/PaperVI/BorderDelta0.lean` line 357, the docstring of `thm13_1_delta0` ("`main.tex` lines 135–147").
- *Issue:* Theorem 1.3 spans `main.tex` lines 130–155: the setting at 131–135, part (1) at 137–141, part (2) at 142 and part (3) at 143–153. Line 147 falls inside the display of part (3), and a range starting at 135 skips the first lines of the setting.
  - "Proof lines 428–436" is correct for the decomposition: line 436 is the `δ = 0` paragraph.
  - The paper's argument for "consequently `ncrk(M) ≤ k_Q + k_R + δ`" is at line 447, at the end of the `δ = 1` paragraph. The current range leaves it out.
- *Fix:* in all three places, cite "lines 130–141" (or "setting lines 131–135, part (1) lines 137–141"). For the proof, cite "proof lines 428–436 and 447".

**Finding 5 (nit).**
- *Location:* `lean/PaperVI/BorderDelta0.lean` line 84 (`sysMat_mulVec_eq_zero`).
- *Issue:* the docstring says a block of the system "vanishes iff" the matrix equation holds. The lemma proves only one direction: vanishing implies the equation.
- *Fix:* "If a block of the system vanishes, the corresponding matrix equation holds."

**Finding 6 (nit, optional).**
- *Location:* `lean/PaperVI/BorderDelta0.lean` lines 25–26 (module docstring).
- *Issue:* "Its coefficients of positive degree solve the homogeneous system on the line `span(e₁, e₂)`, so they vanish" skips the induction. The `e₂`-equation holds in every positive degree. The `e₁`-equation in degree `N` holds only once degree `N + 1` is known to vanish.
- *Fix:* "From the top degree down, each coefficient of positive degree solves the homogeneous system on `span(e₁, e₂)` once the next one vanishes, so all of them vanish."

## Overall verdict: PASS with nits

- **Statement.** `PaperVI.thm13_1_delta0` is a faithful formalization of Theorem 1.3(1) of Paper VI in the case `δ = 0`, including empty borders. It has no named input, and no assumption is missing or stronger than the paper's.
- **Proofs.** The proof is complete. It avoids sheaf cohomology and uses only one-variable polynomials.
- **Byte identity.** The files of the released version-3 tree are unchanged.
- **Build.** The clean build is valid, and all axioms are within `[propext, Classical.choice, Quot.sound]`.

The six findings are cosmetic, packaging or docstring nits. None of them blocks acceptance.
