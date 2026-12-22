# Audit of the Paper VI Lean 4 record, version 3

Independent, adversarial and read-only audit by an auditor who did not write the code. No Lean tooling was run.

## Scope and method

What was audited:
- The new module `lean/PaperVI/BorderTable.lean` (150 lines, 13 declarations) and its check module `lean/PaperVICheck/AxBorderTable.lean` (13 `#print axioms` lines).
- These were read against the paper `main.tex`, whose SHA-256 matches its `SHA256SUMS`:
  - Theorem 1.2 (1), lines 103–113;
  - Theorem 1.3 (3), lines 143–153, and its proof from line 458.
- The version-3 tree, compared with the frozen version-2 release (`lean/`).
- The clean-build log (`RESULTS.txt`, 141 `*.out`, 141 `*.time`, `SOURCES.sha256`, `DEPS.txt`).
- The draft release description, which is present (253 lines), compared line by line with version 2's release description.

The computations were done with independent Python tools (`python3 -I`). They:
- compare SHA-256 hashes of the two trees;
- rebuild the dependency list from the import lines;
- parse the integer matrices `instAt`, `instAx`, `instAy` and recompute every block of `M(t, x, y)` symbolically;
- evaluate `H*_17` both by the Lean recursion and by the paper's closed form;
- parse the build results, outputs, timing files and hash lists;
- as a sanity check only, compute the ranks of `B` and `C` at every nonzero point over ten small finite fields.

## Verdicts

| Section | Verdict |
|---|---|
| (a) Statements | PASS |
| (b) Proofs | PASS |
| (c) Byte identity | PASS |
| (d) Build | PASS (one packaging item, Finding 9) |
| (e) Draft release description | PASS with nits (Findings 1–8) |
| **Overall** | **PASS with nits** |

## (a) Statements: PASS

### The border blocks

The definitions:
- In `lean/PaperVI/Instanton.lean`, lines 147–162: `instFam K c = ∑ i, c i • instB K i` with `instB K = ![A_t, A_x, A_y]` (the integer matrices cast to `K`). So `M(t, x, y)` is `instFam K ![t, x, y]`, and `(t, x, y) = (c 0, c 1, c 2)`.
- `rowsB = ![0, …, 7]` and `colsB = ![8, 9, 10, 11]`. All indices are below 12, so there is no wrap-around in `Fin 12`.
- `Matrix.submatrix A r s i j = A (r i) (s j)`.

Hence:
- `borderB c` is rows 1–8 × columns 9–12 (1-indexed) of `M(c)`;
- `borderC c = (instFam K c).submatrix colsB rowsB` is rows 9–12 × columns 1–8.

Recomputing from `instAt`, `instAx`, `instAy` (`lean/PaperVI/InstCert.lean`, lines 24–64):
- Rows 1–8 × columns 9–12 of `t A_t + x A_x + y A_y` are exactly `diag(B_0, B_0)` with `B_0 = [[t, 0], [x, t], [y, x], [0, y]]`. This is the right-hand side of `borderB_eq`.
- Rows 9–12 × columns 1–8 are exactly `diag(B_0^T, B_0^T)`, which equals `B^T`.
- The rest of the matrix also matches the paper: the `P` block is `[[t I_4, x I_4], [t C_2, x C_2]]` with the paper's `C_2`, and the `4 × 4` corner is zero.

So `B` and `C` are the paper's blocks of the same matrix whose `crk = 10` and `ncrk = 12` are proved in `inst_counterexample`.

### Generality

The statements:
- `border_rank_B (c : Fin 3 → K) (hc : c ≠ 0) : (borderB c).rank = 4`;
- the same for `borderC`;
- both for every `K : Type*` with `[Field K]`, and no other hypothesis.

What they mean:
- Rank 4 for the `8 × 4` block `B` is full column rank `k_R = 4`.
- Rank 4 for the `4 × 8` block `C` is full row rank `k_Q = 4`.

Taking `K = F̄` gives the paper's statement at every point of `ℙ²_{F̄}`: points are nonzero vectors up to scaling, and rank does not change under scaling. The Lean statement is more general, because it also holds at the `K`-points of every field `K`.

### `Mmax_values_0_13_final`

The statement is the conjunction `Mmax 0 = 0 ∧ Mmax 1 = 1 ∧ Mmax 2 = 3 ∧ … ∧ Mmax 13 = 21`. This is exactly the list printed at `main.tex` line 112, in order: 0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16, 17, 20, 21.

`Mmax` resolves to `PaperIV.Mmax` (`lean/PaperIV/Thm13PR.lean`, lines 40–43). It is the `sSup` of `ncrk L` over:
- algebraically closed fields `K : Type`;
- index types `m n : Type`;
- subspaces `L` with `crk L = r`.

The only other `Mmax` in the tree, `MLNC.Mmax`, lives in a namespace that `BorderTable.lean` does not open. Also, the `le_antisymm` steps would not typecheck if the lower and upper bounds used different constants.

### Only proved results

The theorem has no hypotheses. Its proof uses:
- the version-2 theorems `H17s_values_1_25`, `H17s_base`, `Mmax_le_H17s_final`, `Mmax_eleven_eq_final`, `Mmax_twelve_eq_final` and `Mmax_thirteen_eq_final`, each with no named input;
- the two new lemmas `le_Mmax_dim3'` and `le_Mmax_X'`.

`#print axioms` gives `[propext, Classical.choice, Quot.sound]`, and that check covers the whole dependency cone.

### Lower bounds for a supremum

`le_Mmax_of_exists` (`lean/PaperVI/Lower.lean`, lines 327–338) is valid:
- On `ℕ`, `sSup` of an unbounded set is 0, so the lemma first proves `BddAbove`: every member is at most `2r`, by `ncrk ≤ 2·crk − s₂(crk)` (`ncrk_le_two_mul_sub_popcount`).
- It then applies `le_csSup` to the member given by the witness at `AlgebraicClosure ℚ`, which is algebraically closed, infinite, and in `Type`.
- Its hypothesis asks for a witness over every infinite `K : Type`. `exists_dim3_space` and `dsum` supply one.

The upper bounds use `csSup_le'`, which is valid on `ℕ` even for the empty set.

### Remark (not a defect of the Lean)

The paper defines `M(r)` field by field and states the list "over every field `F`". The record's `M(r)` is Paper III's field-independent `Mmax`:
- This convention was fixed in version 1 and is documented in `lean/PaperIV/Thm13PR.lean`.
- There, the equality `Mmax r = M(r)` is a stated remark, not formalized.

The new statement is faithful to that convention. Finding 1 is about how the draft words it.

## (b) Proofs: PASS

Each step was re-derived.

1. **`borderB_eq`, `borderC_eq`.** The entries are the ones recomputed in (a) from the integer matrices.
   - In the coordinates `(c 0, c 1, c 2) = (t, x, y)`, the eight rows are `(t,0,0,0)`, `(x,t,0,0)`, `(y,x,0,0)`, `(0,y,0,0)`, `(0,0,t,0)`, `(0,0,x,t)`, `(0,0,y,x)`, `(0,0,0,y)`.
   - `C = B^T` holds entry by entry.
   - The Lean proofs are `ext` / `fin_cases` / `simp` over the 32 entries of each matrix.
2. **`B0_ker`.** The three cases:
   - `t ≠ 0`: `t a = 0` gives `a = 0`, then `t b = 0` gives `b = 0`.
   - `t = 0`, `x ≠ 0`: `x a = 0` gives `a = 0`, then `x b = 0` gives `b = 0`.
   - `t = x = 0`: then `y ≠ 0` by hypothesis, and `y a = 0`, `y b = 0`.

   The case analysis is complete and correct. It is the kernel form of the paper's argument with the minors `t²`, `x²`, `y²` (in each case one of them is nonzero).
3. **`rank_eq_four_of_ker`.** `Matrix.rank A = finrank (range A.mulVecLin)`. A trivial kernel makes `mulVecLin` injective (`A v = A w ⇒ A (v − w) = 0 ⇒ v = w`), so `finrank (range) = finrank (Fin 4 → K) = 4`.
4. **`border_rank_B`.** `c ≠ 0` gives `¬(c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0)`. The eight coordinates of `B v = 0` are the four `B_0` equations in `(v 0, v 1)` and the same four in `(v 2, v 3)`. Applying `B0_ker` twice gives `v = 0`.
5. **Transpose step.** `border_rank_C` rewrites with `borderC_eq` and `Matrix.rank_transpose` (over a field), then uses `border_rank_B`.
6. **The bounds in `Mmax_values_0_13_final`.**

| r | upper bound `H*_17(r)` | lower bound and its source | value |
|---|---|---|---|
| 0 | 0 (`H17s_base`) | `0 ≤ Mmax 0` | 0 |
| 1–5 | 1, 3, 4, 6, 7 | `⌊3r/2⌋` = 1, 3, 4, 6, 7, from `L_r` (`le_Mmax_dim3'`) | 1, 3, 4, 6, 7 |
| 6–10 | 10, 11, 13, 14, 16 | `10 + ⌊3k/2⌋` with `k = r − 6`, from `X(2,5) ⊕ L_k` (`le_Mmax_X'`) | 10, 11, 13, 14, 16 |
| 11, 12, 13 | inside the `_final` equalities | `X(2,5) ⊕ L_5`, `X(2,5)^{⊕2}`, `X(2,5)^{⊕2} ⊕ L_1` | 17, 20, 21 |

- **`H*_17` values.** The Lean recursion `H17s` uses base values at 4, 5, 8–14, 16 and 17, and `r + H17s ⌊r/2⌋` otherwise. It agrees with the paper's closed form for every `r < 5000` (tool check; the Lean record also proves `H17s_closed`). For `r = 0, …, 13`, both give the paper's list.
- **`X(2,5)`.** `crk = C(4,2) = 6` and `ncrk = C(5,2) = 10` (`crk_Xsp`, `ncrk_Xsp`, from `MLNC.thm_tight_ranks` with `p = 2`, `d = 1`).
- **Three-generator spaces.** `MLNC.thm_dim3_exact` gives a space with at most three generators, `crk = r` and `ncrk = ⌊3r/2⌋`. `exists_dim3_space` carries this over to `crk` and `ncrk` over every infinite `K : Type`.
- **Direct sums.** `crk_dsum` and `ncrk_dsum` add both ranks, so `X(2,5) ⊕ L_k` has `(6 + k, 10 + ⌊3k/2⌋)`. The `_final` witnesses have `(11, 17)`, `(12, 20)` and `(13, 21)`.
- **Picking the values.** The pattern `⟨h1, …, h10, -⟩` picks `H17s 1 = 1`, …, `H17s 10 = 16` out of the 25 conjuncts.

**Sanity check.** `B` and `C` have rank 4 at every nonzero point over GF(q) for q = 2, 3, 4, 5, 7, 8, 9, 16, 25, 27. That is 41,202 points, and none fails. This confirms the statement, not the proof.

**Forbidden constructs.**
- Neither new file contains any of the following: `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, attributes, instances or notation.
- Over the whole tree, with comments stripped, the only occurrence of any of these words is `set_option linter.unusedSectionVars false` in `lean/MLNC/TightSup.lean`. That is a vendored version-2 file, and the option only switches off a linter; it has no effect on what is proved.
- `AxBorderTable.lean` prints all 13 declarations of `BorderTable.lean`, in source order.

**Observation (no action needed).** `BorderTable.lean` imports `PaperVI.AnyFieldSR` but uses none of its three theorems; importing `PaperVI.NoNamedInput` would be enough. This is harmless.

## (c) Byte identity: PASS

- **Version-2 files.** All 139 Lean files of version 2 are present in the version-3 tree and byte-identical (by SHA-256) to the frozen release. The only new Lean files are `lean/PaperVI/BorderTable.lean` and `lean/PaperVICheck/AxBorderTable.lean`.
- **Packaging files.** The version-3 tree has no `lakefile.toml`, `lean-toolchain`, `LICENSE` or `BUILD_ORDER.txt`. The draft says that `lakefile.toml` and `BUILD_ORDER.txt` are replaced at release. The version-2 `lakefile.toml` uses globs (`PaperVI.+`, `PaperVICheck.+`), so it picks up the new modules without edits.
- **`DEPS.txt`.**
  - It has 141 entries, one per Lean file.
  - Each entry equals that file's import list, including the `public import` lines of the 31 `PaperIII` module-system files.
  - The entries are in topological order.
  - Compared with the `DEPS.txt` recorded for version 2's clean build, it differs only by the two new lines: `BorderTable` ← `AnyFieldSR`, `Instanton`; and `AxBorderTable` ← `BorderTable`.
  - The copy in the log is identical.

## (d) Build: PASS

- **`RESULTS.txt`.** It has 141 module lines, all `rc=0`, plus the start and end lines, and every module of the tree appears exactly once.
- **Timing files.**
  - Every `*.time` file ends with `Exit status: 0` and names the right source file.
  - All of them used the same command options (`-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1`) on Lean `v4.35.0`.
- **Order.** Every module started no earlier than the end of each of its imports, and at most four modules ran at once.
- **Outputs.**
  - 138 `*.out` files are empty.
  - The three non-empty ones belong to the check modules: 13 lines (`AxBorderTable`), 36 (`AxNoNamedInput`) and 171 (`AxPaperVI`), 220 in total.
  - Each line is a `#print axioms` result for exactly the names in the source, in order, and each lies within `[propext, Classical.choice, Quot.sound]`.
  - 188 lines list exactly these three axioms and 32 list a proper subset. In `AxBorderTable` the split is 11 and 2; the two are `rowsB` and `colsB`, with `[propext]`.
  - The two unchanged check outputs are byte-identical to version 2's. Every other output matches version 2's (empty).
- **`SOURCES.sha256`.** It has 142 entries (141 Lean files and `DEPS.txt`), all equal to the tree. The log folder's second hash list, of the files sent to the build machine, matches the same 142 files.
- **Observation.** The log does not record the Mathlib revision, only the toolchain. This was also the case for version 2.
- **Packaging item.** See Finding 9.

## (e) Draft release description: PASS with nits

The draft is present. Its changes from version 2's release description are confined to the version-3 additions. The following claims were checked and are correct:
- "all 139 Lean files of version 2 are unchanged";
- the module count, 141 = 19 PaperVI + 3 check + 24 PaperIV + 10 TensorRanksII + 37 MLNC + 2 Bridge + 31 PaperIII + 15 PaperVII (counted in the tree);
- "141/141 modules compiled, 0 errors, 0 warnings";
- "220/220 `#print axioms` lines (171, 36, 13)";
- the forbidden-constructs row;
- the build options, "at most four at a time" and "each once all its imports were compiled";
- the two new table rows, and the removal of "constant border ranks" from "Not formalized";
- the description of `border_rank_B` and `border_rank_C`: rows, columns, `B_0`, every field, every point of `ℙ²_{F̄}`.

Wording rules:
- The new text uses "with no named input" throughout.
- No phrase of the excluded kind occurs.
- The two singular uses of "hypothesis" (lines 77 and 179) are unchanged from version 2. Line 179 is the definition of "named input".

The remaining issues are Findings 1–8.

## Findings

1. **Draft release description, lines 39–40 (and line 8).**
   - *Issue:* "over every field `F` the exact values of `M(0), …, M(13)` are …, for Paper III's `M(r)` (`Mmax`)" reads as a statement made separately for every field `F`. In fact `Mmax_values_0_13_final` is about `Mmax`, a single supremum over algebraically closed `K : Type` that does not depend on a field.
     - The field-by-field form is not stated as a theorem.
     - Over finite fields its lower bounds are not formalized, because the witnesses need an infinite field. (The per-field upper bounds do hold over every field, by `ncrk_le_H17s_anyField`.)
     - Line 8 ("All statements are over infinite fields, except …") does not fit the `Mmax` statements either.
   - *Fix:*
     - Reword the bullet, for example: "**The list of Theorem 1.2(1)** for Paper III's `M(r)` (`Mmax`, the supremum over algebraically closed fields `K : Type`): `Mmax_values_0_13_final` states `M(0), …, M(13) = 0, 1, …, 21` as one theorem."
     - Add to "Not formalized" that the list is not stated field by field (and not at all over finite fields).
     - In line 8, say that the `Mmax` statements do not depend on a field.
2. **Draft release description, line 29.**
   - *Issue:* the placeholder `DOI_P6V2` is still there.
   - *Fix:* insert version 2's DOI and concept DOI, as line 48 does for version 1.
3. **Draft release description, lines 147–149 ("Contents and provenance").**
   - *Issue:* this part was not updated for version 3. `AxNoNamedInput.lean` is still marked "(new)", and `AxBorderTable.lean` is not listed.
   - *Fix:* mark `AxNoNamedInput.lean` as new in version 2, and add "`lean/PaperVICheck/AxBorderTable.lean` (new in version 3) for every declaration of `BorderTable.lean`".
4. **Draft release description, line 140 ("Axioms" row).**
   - *Issue:* the coverage clause names only `AxPaperVI` and `AxNoNamedInput`.
   - *Fix:* add "and every declaration of `BorderTable.lean` (`AxBorderTable`)".
5. **Draft release description, line 44.**
   - *Issue:* "the check module of version 2 is unchanged", but version 2 has two check modules.
   - *Fix:* write "both check modules of version 2 (`AxPaperVI.lean`, `AxNoNamedInput.lean`) are unchanged".
6. **`lean/PaperVI/Instanton.lean`, lines 22–24 (an unchanged file), and draft release description, lines 27–44.**
   - *Issue:* the docstring still says "Not formalized: the constant-rank property of `B` and `C` on `ℙ²`", which version 3 now proves. The file must stay byte-identical. The draft's note on superseded docstrings (lines 77–79) names only the version-2 modules.
   - *Fix:* add a sentence to "What is new in version 3" saying that `BorderTable.lean` supersedes that remark in `Instanton.lean`.
7. **Draft release description, line 37.**
   - *Issue:* the text says "If `B v = 0` then `v = 0` (`B0_ker`, …)". But `B0_ker` is the statement for `B_0` (`B_0 (a, b) = 0 ⇒ a = b = 0`). The statement for `B` is derived inside `border_rank_B`, by applying `B0_ker` to both diagonal blocks.
   - *Fix:* write "`B_0 (a, b) = 0` forces `a = b = 0` (`B0_ker`, …), so `B v = 0` forces `v = 0`".
8. **Draft release description, lines 98–100, 142 and 243–247 (optional, or at release).**
   - *Issue:* the headline block for Paper III's `M(r)` lists only the three lower bounds, not the new `Mmax_values_0_13_final`. The "Review" row and the "Review" section do not yet mention the version-3 audit.
   - *Fix:* add `Mmax_values_0_13_final` to that block. Add this audit and its response to `audits/` and to both review entries.
9. **Clean-build log, `RESULTS.txt` line 1 (packaging).**
   - *Issue:* the start line names the build machine. Version 2 shipped this line with the machine name redacted.
   - *Fix:*
     - Redact the line when the log is copied into `build_final/`.
     - For consistency with version 2, ship `SOURCES.sha256` with the Lean files only and without the `./` prefix.
     - Regenerate `VERIFICATION.md` and `SHA256SUMS` for version 3 (141 Lean files; 220 axiom lines = 188 + 32).
     - Set `version` in `lakefile.toml`.

## Overall verdict

**PASS with nits.**

- **The border ranks are correct and faithful.** `border_rank_B` and `border_rank_C` state the paper's constant border ranks `k_R = k_Q = 4` for the paper's exact blocks of the same matrix as `inst_counterexample`. They hold over every field and at every nonzero point, which is more general than the paper's statement on `ℙ²_{F̄}`.
- **The list is correct and faithful.** `Mmax_values_0_13_final` states the printed list exactly, for Paper III's `M(r)` (`Mmax`). It has no named input and rests only on proved results. Its lower bounds through `le_Mmax_of_exists` are sound for the supremum.
- **The tree and build check out.** Byte identity, `DEPS.txt` and the clean build are all as they should be.
- **Before release:** fix Findings 1–7 in the release description, and complete the release items in Findings 8–9.
