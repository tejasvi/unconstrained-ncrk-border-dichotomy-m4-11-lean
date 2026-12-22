# Independent audit: version 2 of the Paper IV and Paper VI Lean 4 records

This is an adversarial, read-only audit by an auditor who did not write the code. It covers version 2 of the
PaperIV Lean record and version 2 of the PaperVI Lean record:

- the new statements against the papers;
- the new proofs;
- byte identity against version 1 and against the Paper VII Lean record, version 2 (Zenodo
  `10.5281/zenodo.25511722`);
- the clean-build logs;
- the two draft release descriptions.

Nothing was built and no Lean tooling was run. Every check below was done by reading the sources, papers and logs,
plus independent Python checks of my own. These computed SHA-256 hashes, parsed `import` lines and `#print axioms`
output, replayed the build order against the import graph, and evaluated the recursions numerically.

Papers: Paper IV, Theorem 1.2 (`main.tex` lines 112–126; proof of part (2) at lines 433–469). Paper VI, Theorem 1.1
(line 84ff., part (2) at line 96) and Theorem 1.2 (lines 103–124), with the bound `H*_13` stated at line 126.

The drafts changed while this audit was running. The versions audited are those last modified at 13:28 UTC on
2026-12-22: SHA-256 `6d3e0f094f7fab78…` for Paper IV (221 lines) and `5590b8dcfda46785…` for Paper VI (210 lines).
Line numbers below refer to these versions.

| Section | Verdict |
|---|---|
| (a) Statements | PASS |
| (b) Proofs | PASS |
| (c) Byte identity | PASS |
| (d) Build | PASS with nits (1 finding) |
| (e) Draft release descriptions | PASS with nits (9 findings) |
| **Overall** | **PASS with nits** |

No finding affects the correctness of any Lean statement or proof. All ten findings concern the release
descriptions and the assembly of the release copies.

---

## (a) Statements — PASS

### Paper IV, Theorem 1.2 (2) (`lean/PaperIV/NoNamedInput.lean`)

| Paper | Lean | Check |
|---|---|---|
| `M(10) ≤ 16` | `ncrk_le_16_final [Infinite K] {m n : Type} … (h10 : crk L = 10) : ncrk L ≤ 16` | matches, over every infinite field, for index types in `Type` |
| `M(r) ≤ H*_12(r)` (line 123) | `ncrk_le_H12s_final [Infinite K] {m n : Type*} … : ncrk L ≤ H12s (crk L)`; `Mmax_le_H12s_final (r : ℕ) : Mmax r ≤ H12s r` | matches; `H12s` is the recursion of line 121 and version 1's `H12s_closed` is the closed form of line 123 (`r ≥ 1`, in `ℤ`) |
| `M(9) = 14`, `M(10) = 16` | `Mmax_nine_eq_final : Mmax 9 = 14`, `Mmax_ten_eq_final : Mmax 10 = 16` | matches |
| `(M(0), …, M(10)) = (0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16)` (line 119) | `Mmax_values_final`, eleven equalities | all eleven values match the table |

### Paper VI (`lean/PaperVI/NoNamedInput.lean`)

| Paper | Lean | Check |
|---|---|---|
| Theorem 1.1 (2), `M(11) = 17` | `ncrk_eleven_exact_final (K : Type) [Field K] [Infinite K]`: every space with `crk = 11` has `ncrk ≤ 17`, and some space has `(crk, ncrk) = (11, 17)`; `Mmax_eleven_eq_final : Mmax 11 = 17` | matches |
| Theorem 1.2 (1), `M(12) = 20`, `M(13) = 21` | `ncrk_twelve_exact_final`, `ncrk_thirteen_exact_final` (same shape), `Mmax_twelve_eq_final`, `Mmax_thirteen_eq_final` | matches |
| Theorem 1.2 (2), `M(14) ≤ 24`, `M(16) ≤ 28`, `M(17) ≤ 29` | `thm12_2_final [Infinite K] {m n : Type} … : (crk L = 14 → ncrk L ≤ 24) ∧ (crk L = 16 → ncrk L ≤ 28) ∧ (crk L = 17 → ncrk L ≤ 29)` | matches |
| Theorem 1.2 (3), `ncrk_F(L) ≤ H*_17(r)` | `ncrk_le_H17s_final` (index types in `Type*`), `Mmax_le_H17s_final` | matches; version 1's `H17s` has the paper's base values at `0, 4, 5, 8–14, 16, 17` and doubling elsewhere, and `H17s_closed` is the formula of line 120 |
| `H*_13(r) = 2r − s₂(r) − I(r; 4, 6) − I(r; 8, 13)` (line 126) | `ncrk_le_H13s_final`, `Mmax_le_H13s_final`, with version 1's `H13s_closed` | matches |

Also checked:

- Version 1's `I(r; a, b)` (`∃ t, a·2^t ≤ r < b·2^t`) agrees with Paper VI's `⌊r/2^k⌋ ∈ [a, b)`.
- An independent numeric evaluation confirms several facts:
  - each recursion `H*_12`, `H*_13`, `H*_17` equals its closed form for `1 ≤ r < 5000`;
  - `H*_12(0..10)` is the table above;
  - on `t ≤ 31`, Paper VII's `smallBound` table differs from `H*_17` only at `10, 11, 21, 22, 23`, as its docstring
    says.

### Each `_holds` theorem has exactly the type of its named input

Every `_holds` theorem has the type `N K`, where `N` is the named input, under the same `variable {K : Type*} [Field K]`
plus `[Infinite K]`. This is the form in which the version-1 theorems consume the input; they all assume `[Infinite K]`.
For the `Mmax` forms, `IsAlgClosed K` supplies `Infinite K`.

| Named input (definition) | Clauses | Discharged by |
|---|---|---|
| `H12Base'` (`lean/PaperIV/Rig4Final.lean`) | `M(5) ≤ 7`, `M(8) ≤ 13`, `M(10) ≤ 16`, `M(12) ≤ 21` | `PaperIV.h12Base'_holds` |
| `H12Base` (`lean/PaperIV/H12.lean`) | the above and `M(9) ≤ 14` | `PaperIV.h12Base_holds` |
| `Base5` (`lean/PaperVI/Statements.lean`) | `M(5) ≤ 7` | `PaperVI.base5_holds` (= `PaperVII.base5`) |
| `NcrkLe17` (same file) | `M(11) ≤ 17` | `PaperVI.ncrkLe17_holds` |
| `Core9` (`lean/PaperVI/Reduction.lean`) | non-existence of the `6 + 3` core | `PaperVI.core9_holds` |
| `H13Base'` (`lean/PaperVI/M11Upper.lean`) | `M(5)`, `M(8)`, `M(10)`, `M(12) ≤ 21` | `PaperVI.h13Base'_holds` |
| `H13Base` (`lean/PaperVI/H13.lean`) | the above and `M(11) ≤ 17` | `PaperVI.h13Base_holds` |
| `H17Base'` (`lean/PaperVI/Exact1213.lean`) | `M(5)`, `M(8)`, `M(10)`, `M(14)`, `M(16)`, `M(17)` | `PaperVI.h17Base'_holds` |
| `H17Base` (`lean/PaperVI/H17.lean`) | `M(5)`, `M(8)`, `M(10)`, `M(12) ≤ 20`, `M(13) ≤ 21`, `M(14)`, `M(16)`, `M(17)` | `PaperVI.h17Base_holds` |

The tuple in each proof has the right length and order, with the right bound in each clause.

### Version-1 theorems unchanged

Every version-1 Lean file is byte-identical in the version-2 tree; see (c). The `#print axioms` output of each
version-1 check module, `lean/PaperIVCheck/AxPaperIV.lean` and `lean/PaperVICheck/AxPaperVI.lean`, is
byte-identical to the corresponding output in the version-1 release build.

### Conventions carried over from version 1 (not findings)

- Matrix-space statements are over infinite fields.
- `Mmax` is the supremum over algebraically closed fields `K : Type`. Its equality with the paper's `M(r)` and
  Lemma 2.1 of Paper III are not formalized.
- Slice-rank consequences and finite fields are not covered.
- `ncrk_le_16_final` and `thm12_2_final` are stated for index types in `Type`, like the named inputs, and both
  drafts say so. Nothing is lost, because the universe-polymorphic `ncrk_le_H12s_final` and `ncrk_le_H17s_final`
  give the same bounds: `H12s 10 = 16`, and `H17s` at `14, 16, 17` is `24, 28, 29`.

No findings.

---

## (b) Proofs — PASS

I re-derived each new proof from the Lean text.

1. **`M(10) ≤ 16`** (`ncrk_le_16_final`, in both records). Let `E` be the full `1 × 1` space.
   - `crk_top_one`: `crk E = 1`, because the rank is at most the width `1` and the identity has rank `1`.
   - `PaperVII.crk_le_ncrk'` gives `ncrk E ≥ crk E = 1`.
   - `crk_dsum` gives `crk (L ⊕ E) = 11`.
   - Paper VI, Theorem 1.1 (2) (`PaperVI.ncrk_le_17`, with `PaperVII.base5` for its only named input `Base5`) gives
     `ncrk (L ⊕ E) ≤ 17`.
   - `ncrk_dsum` gives `ncrk L + ncrk E ≤ 17`, so `ncrk L ≤ 16`.

   The argument is not circular:
   - `ncrk_le_17` (version 1) has `Base5` as its only named input.
   - Paper VI's own proof of `M(11) ≤ 17` uses `M(0..5)`, rank-4 rigidity and Theorem 1.1 (1), not `M(9)` or
     `M(10)`.

   Version 1's `crk_dsum` and `ncrk_dsum` were also read and are sound. For `ncrk_dsum`, the `≥` direction projects a
   compression of the direct sum onto the two summands.
2. **`h12Base'_holds`**. Its clauses come from four sources:
   - `PaperVII.base5`;
   - `PaperVII.base8`;
   - `ncrk_le_16_final`;
   - `PaperIII.ncrkBound_twelve_final : NcrkBound K 12 21` (Paper III, Theorem 1.2 (1); proved in its
     Proposition 3.5).

   The Paper III record's `crk`, `IsCompression` and `ncrk` restate the TensorRanksII definitions word for word. I
   compared them, and the identifications `PaperVII.crk_eq_paperIII` and `PaperVII.ncrk_eq_paperIII` are `rfl`.
   `NcrkBound` quantifies over all index types in `Type`, and `classical` supplies its decidable-equality arguments.
   `h12Base_holds` adds version 1's `ncrk_le_14`.
3. **Paper VI `_holds`**. `base5_holds` is `PaperVII.base5`. `ncrkLe17_holds` and `core9_holds` apply version 1's
   reductions `ncrkLe17_of_base5` and `core9_of_base5`. The base-input theorems are built as follows:

   | Theorem | Clauses |
   |---|---|
   | `h13Base'_holds` | `M(12) ≤ 21` from `ncrk_le_20_final` |
   | `h13Base_holds` | as `h13Base'_holds`, plus `ncrk_le_17_final` |
   | `h17Base'_holds` | the three parts of `thm12_2_final` |
   | `h17Base_holds` | as `h17Base'_holds`, plus `ncrk_le_20_final` and `ncrk_le_21_final` |
4. **`thm12_2_final`**. `PaperVII.ncrk_le_smallBound L (h : crk L ≤ 31) : ncrk L ≤ smallBound (crk L)`. Here
   `smallBound` at `14, 16, 17` is `24, 28, 29`; this is a kernel `decide` on a literal list, not `native_decide`.
   In the included module `lean/PaperVII/SmallRanks.lean`, the proof is a strong induction on `t ≤ 31`:
   - the base ranks come from `base5`, `base8`, `ncrk_le_14`, `ncrk_le_17`, `ncrk_le_20_of_base5` and
     `ncrk_le_21_of_base5`;
   - `special_14`, `special_16` and `special_17` come from Paper VII's master step;
   - the table has `17` at `t = 10`, so the induction does not use `M(10) ≤ 16`.

   Its only hypothesis is `crk L ≤ 31`, so this is Paper VII's master step, a different route from Paper VI's own
   proof.
5. **Lower bounds (Paper IV)**.
   - `PaperVI.exists_dim3_space` gives `L_r` with `crk = r` and `ncrk = ⌊3r/2⌋`.
   - `PaperVI.Xsp` has `crk = 6` and `ncrk = 10`.
   - With `crk_dsum` and `ncrk_dsum`, the spaces `L_r` for `r ≤ 5` give `0, 1, 3, 4, 6, 7`, and the spaces
     `X(2,5) ⊕ L_{r−6}` for `6 ≤ r ≤ 10` give `10, 11, 13, 14, 16`.
   - `PaperVI.le_Mmax_of_exists` proves `BddAbove` through `ncrk ≤ 2r − s₂(r)` before applying `le_csSup` at
     `AlgebraicClosure ℚ`. The lower bounds on the `ℕ`-valued `sSup` are therefore not vacuous.
6. **Vacuity**.
   - The upper bounds on `Mmax` use `csSup_le'`, which is valid for any set.
   - The `_final` theorems assume only `[Infinite K]`.
   - The `_holds` theorems quantify over all index types in `Type`.
   - Nothing is proved from an unsatisfiable hypothesis.
7. **Forbidden constructs**.
   - The four new files contain no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `unsafe`,
     `implemented_by`, `extern` or `opaque`.
   - Across both trees there is no axiom declaration and none of these keywords. The only `set_option` is
     `linter.unusedSectionVars false` in version 1's `lean/MLNC/TightSup.lean`.

No findings.

---

## (c) Byte identity — PASS

| | Paper IV v2 | Paper VI v2 |
|---|---|---|
| Files in the source tree | 137 | 137 |
| Version-1 `.lean` files, byte-identical at the same path | 89 / 89 | 90 / 90 |
| Byte-identical to the same path in the Paper VII record v2 | 45 (29 `PaperIII`, 14 `PaperVI`, 2 `PaperVII`) | 44 (29 `PaperIII`, 15 `PaperVII`) |
| New files | `lean/PaperIV/NoNamedInput.lean`, `lean/PaperIVCheck/AxNoNamedInput.lean` | `lean/PaperVI/NoNamedInput.lean`, `lean/PaperVICheck/AxNoNamedInput.lean` |
| Other | `DEPS.txt` | `DEPS.txt` |

- There are no symbolic or hard links.
- Both trees are consistent with the Paper VII record: every version-1 file that also exists there is identical there
  too (75 of 89 for Paper IV, 90 of 90 for Paper VI). A file shared by the two trees is therefore the same in both.
- The included files are exactly the claimed import closures:
  - Paper IV: the closure of `PaperVII.PaperIIIBase`, `PaperVI.M11Upper` and `PaperVI.Lower`, minus version-1
    files, is the 45 files.
  - Paper VI: the closure of `PaperIII.FinalForms` is the 29 `PaperIII` modules. The closure of
    `PaperVII.PaperIIIBase` and `PaperVII.SmallRanks`, minus version-1 and `PaperIII` files, is the 15 `PaperVII`
    modules.
  - Every included file is in the import closure of the new modules, so there is no unused file.
- Some modules are left out:
  - the Paper IV tree leaves out `PaperVI/InstCert.lean` and `PaperVI/Instanton.lean`, which are not needed;
  - the Paper VI tree keeps version 1's selection: 24 of the 25 `PaperIV` modules, and 2 of the 16 `Bridge`
    modules.
- `DEPS.txt` has 136 entries in each tree. Each entry lists exactly the local imports of its file, including the
  `public import` lines of the module-system `PaperIII` files, and the entries are in a topological order.
- The `BUILD_ORDER.txt` files of the review copies were checked too:
  - Paper IV: 54 waves; Paper VI: 62 waves;
  - at most four files per wave;
  - every file comes after all its imports;
  - all 136 files are listed once.

No findings.

---

## (d) Build — PASS with nits

Both clean-build logs show:

- 136/136 modules with `rc=0`, each compiled exactly once;
- every module started after all its imports had finished (at the one-second resolution of the log);
- at most four modules ran at once;
- every compiler command used Lean `v4.35.0`, `--threads=1`, `-DElab.async=false`, `-DautoImplicit=false` and
  `-DrelaxedAutoImplicit=false`, wrote into a fresh per-build olean directory, and exited with status 0.

The only non-empty compiler outputs are the four axiom checks. Every line is a `#print axioms` result inside
`[propext, Classical.choice, Quot.sound]`, and there is no error or warning line.

| Output | Lines | Breakdown |
|---|---|---|
| Paper IV `AxNoNamedInput` | 23 | all `[propext, Classical.choice, Quot.sound]` |
| Paper IV `AxPaperIV` | 210 | 190 full set, 15 `[propext, Quot.sound]`, 2 `[propext]`, 1 `[Quot.sound]`, 2 with no axioms (identical to version 1) |
| Paper VI `AxNoNamedInput` | 30 | all `[propext, Classical.choice, Quot.sound]` |
| Paper VI `AxPaperVI` | 171 | 141 full set, 27 `[propext, Quot.sound]`, 2 `[propext]`, 1 `[Quot.sound]` (identical to version 1) |

Together the two check modules of each record print every declaration of the v2 `PaperIV` folder (215 by my count)
and of the v2 `PaperVI` folder (194).

`SOURCES.sha256` matches the tree in both logs (137/137). The tool that saved the logs computed this file from the
local tree. The stronger link is the transfer list kept with each log: the SHA-256 of every file sent to the build
machine. It also matches the tree 137/137 in both cases, as does the `DEPS.txt` copied back from the build machine.
This ties the compiled sources to these trees.

**D1.** Location: `RESULTS.txt` and the `*.time` files of both clean-build logs.

- Issue: the first line of `RESULTS.txt` names the build host. The `.time` files contain the absolute paths of the
  build machine. The version-1 release copies show `host (redacted)`, and their `build_final/` holds only
  `RESULTS.txt` and `.out` files.
- Fix: when assembling `build_final/`, redact the host in `RESULTS.txt` and leave out the `.time` files, as in
  version 1.

---

## (e) Draft release descriptions — PASS with nits

### Verified as accurate

- Module counts:
  - Paper IV: 136, made up of 26, 10, 16, 37, 29, 14 and 2 library modules plus 2 check modules.
  - Paper VI: 136, made up of 17, 2, 24, 10, 37, 2, 29 and 15.
- Axiom-line totals: 233 = 210 + 23, and 201 = 171 + 30.
- Paper IV's 54 build waves.
- The lists of included modules and the import-closure statements.
- The `Type` restrictions of `ncrk_le_16_final` and `thm12_2_final`.
- Version 1's lists of named inputs, and the new `_holds` names.
- Both drafts cite the Paper VII Lean record v2 at `10.5281/zenodo.25511722` (concept `10.5281/zenodo.25508795`).
- The version-1 DOIs match the Paper VII record's own citations: PaperIV `10.5281/zenodo.25480026`, PaperVI
  `10.5281/zenodo.25494294` (concept `10.5281/zenodo.25494293`), and the Paper III record version 6
  `10.5281/zenodo.25500860`.
- No placeholder text remains in either draft: the Paper VI version-1 DOI is already filled in, and the audit files
  are cited by name.
- The Paper VI draft's table row for Theorem 1.2 (2) now reads `thm12_2_final`, from
  `PaperVII.ncrk_le_smallBound` (`special_14`, `special_16`, `special_17`), "by Paper VII's master step, a different
  route", with no named input. This matches the code (see (b) 4).
- The "named input" wording is used throughout both drafts. "Hypothesis" appears only in its definitional sense.
- The Paper IV pointer to the KDV Lean record, version 7 (`KDV.p4_thm11_1`, `KDV.p4_thm11_2`) for Theorem 1.1 is
  consistent with the local copy of that record's version 7: both theorems are present there, with no named input.
  The DOI itself could not be checked offline.

### Findings

**E1.** "No named input remains" needs a scope. This applies to both drafts.

- Location:
  - Paper IV draft: line 35, and lines 117–118.
  - Paper VI draft: lines 27–28 ("proves every named input of version 1"), 46, 136 and 172.
- Issue: the sentence is true of each paper's results. But each tree also contains modules of the other record
  whose theorems keep named inputs that are not proved inside that record.
  - Paper IV tree: the included `lean/PaperVI/Exact1213.lean` and `lean/PaperVI/H17.lean` contain
    `ncrk_le_H17s'` and `ncrk_le_H17s`. These need `H17Base'` and `H17Base`, which require the bounds at ranks 14,
    16 and 17; those bounds are not in this tree.
  - Paper VI tree: the vendored `lean/PaperIV/Rig4Final.lean` and `lean/PaperIV/H12.lean` keep `H12Base'` and
    `H12Base`. The vendored `lean/PaperIV/Thm13PR.lean` and `lean/PaperIV/Thm13Part2.lean` keep
    `PaperIII_Thm13`, `MZ_Lemma52` and `MZ_Schur`; the `lean/Bridge/` modules that prove these three are not
    vendored here.
  - None of these is used by the paper's results.
- Fix: say "No named input remains in the results of this paper." Add that modules included from other records keep
  their own named-input forms, which these results do not use, and which are proved in the other record.

**E2.** "All 89 files" and "All 90 files" should say Lean files. This applies to both drafts.

- Location: Paper IV draft line 39; Paper VI draft lines 49–50.
- Issue: version 1's `lean/` folder also holds `lakefile.toml` and `BUILD_ORDER.txt`. Version 2 replaces both: the
  new `lakefile.toml` is version `2.0.0` with three new libraries in the Paper IV case and two in the Paper VI case,
  and the wave lists are new.
- Fix: write "All 89 (resp. 90) Lean files of version 1 are unchanged". Optionally add that `lakefile.toml` and
  `BUILD_ORDER.txt` are replaced.

**E3.** The Paper IV draft does not say where its route and witnesses differ from the paper's.

- Location: Paper IV draft lines 26–28, 31–34 and 173–175.
- Issue:
  - `M(10) ≤ 16` is derived from Paper VI's `M(11) ≤ 17` by adding a `1 × 1` block. The paper's own proof, at lines
    438–466, is not formalized.
  - The lower bounds use `X(2,5) ⊕ L₃` and `X(2,5) ⊕ L₄`. The paper, at line 434, uses `X(2,5) ⊕ Alt₃ ⊕ E₁₁` and
    `X(2,5) ⊕ Alt₃^{⊕2}` in independent variables.
  - The draft describes the Lean route correctly but does not say that it differs from the paper.
- Fix: add "a different route from the paper's (lines 438–466)", and give the paper's witnesses. The Paper VI draft
  already does this for `M(11) ≥ 17` and for Theorem 1.2 (2).

**E4.** The name of the Paper III record is ambiguous, and a DOI is missing. This applies to both drafts.

- Location: Paper IV draft lines 37 and 98–101; Paper VI draft lines 48 and 115–116.
- Issue:
  - "the Paper III Lean record (version 6, …`25500860`)" is ambiguous. The vendored MLNC record is also a Lean record
    of Paper III ([Tom26c]). The Paper VII record calls this one "the Paper III Sections 3–4 Lean record, version 6".
  - The Paper IV draft cites "the Paper VI Lean record" without a DOI.
- Fix: use the Paper VII record's name. Add the Paper VI record's version-1 DOI, `10.5281/zenodo.25494294`.

**E5.** Version-1 docstrings that no longer hold. This applies to both drafts.

- Location:
  - `lean/PaperIV/Rig4Final.lean` lines 22–30 list as not formalized:
    - `M(10) ≤ 16`;
    - the exact values and the table;
    - the base cases of `H12Base'`.
  - `lean/PaperIV/H12.lean` lines 22–27.
  - `lean/PaperVI/Statements.lean` lines 12–13: "`Base5` stays a named hypothesis".
  - `lean/PaperVI/M11Upper.lean` line 259: "cited and not proved in this development".
  - `lean/PaperVI/Exact1213.lean` line 21 ("Not formalized: `M(14) ≤ 24`, …, `M(10) ≤ 16`") and line 62.
- Issue: these files are rightly frozen, but their docstrings now contradict version 2.
- Fix: add one sentence to each draft's "What is new in version 2": "Docstrings of version-1 modules describe
  version 1; where they call an item not formalized or a named hypothesis, `NoNamedInput.lean` supersedes them."

**E6.** The Paper VI draft has outdated contents and status lines.

- Location: Paper VI draft lines 101, 105 and 106.
- Issue:
  - Line 105 reads "`lean/PaperVI/` (16 modules …): the new formalization". There are 17 in version 2, and line 97
    of the same draft says 17.
  - Line 106 says `AxPaperVI.lean` prints `#print axioms` "for every `PaperVI` declaration". It prints only the
    version-1 declarations, and `lean/PaperVICheck/AxNoNamedInput.lean` is not listed.
  - The "Review" row of the Status table (line 101) lists only the version-1 audits. The Paper IV draft's row, and
    the Paper VI draft's own "Review" section, mention version 2.
- Fix: update all three lines.

**E7.** The Paper VI draft's coverage sentence claims too much.

- Location: Paper VI draft lines 3–4; table row at line 157.
- Issue: the draft says "Theorem 1.1, Theorem 1.2(1)–(3) … all with no named input". This overstates the coverage
  in two places.
  - The slice-rank clause of Theorem 1.2 (3) is not formalized; the draft itself lists it under "Not formalized" at
    line 179.
  - The "in particular" list of Theorem 1.2 (1), `M(0), …, M(13)` (paper lines 110–113), is not stated as one
    theorem in this record. The values `r ≤ 10` are `PaperIV.Mmax_values_final` in the PaperIV record v2; only
    `r = 11, 12, 13` are here.
- Fix: write "Theorem 1.2(3) (except its slice-rank clause)", as the Paper IV draft does for its Theorem 1.2(2).
  Add a note on the list to the "exact values" row.

**E8.** Some files the drafts refer to are missing or not final, and the audit file name differs. This applies to
both drafts.

- Location: Paper IV draft lines 75, 77, 102 and 217–220; Paper VI draft lines 99, 112 and 204.
- Issue: the drafts point to files that are missing or not yet final.
  - `VERIFICATION.md` does not exist yet for either version 2. It should hold the hashes of the included files.
  - Paper IV's `REPORT.md` is described as a declaration-by-declaration map of the `PaperIV` modules. A version-2
    draft appeared during the audit (13:29 UTC, SHA-256 `6ce45ee5b270a023…`). Compared with version 1, it adds a
    `NoNamedInput.lean` section listing all 12 new declarations with their docstrings, and changes nothing else. Its
    line 5 still says "named hypotheses", where the release description now says "named inputs". Its `H12Base'`
    entry repeats the version-1 docstring "that remain unproved" (see E5).
  - The Paper IV draft describes `build_final/RESULTS.txt` as having "per-module exit codes and source hashes". The
    clean-build `RESULTS.txt` has exit codes and times only; the hashes are in `SOURCES.sha256`. Version 1 merged the
    two.
  - The drafts cite `audits/AUDIT_V2_P4P6.md` and `audits/AUDIT_V2_P4P6_RESPONSE.md`, but this report is filed as
    `AUDIT_P4P6V2.md`.
- Fix: produce or update these files when assembling the release, and say "named inputs" in line 5 of `REPORT.md`.
  Copy this report under the cited name, or change the citation.

**E9.** Minor wording; optional.

- Paper IV draft:
  - Line 60 is a blank line inside the "Headline results" list.
  - Lines 61–64 place `Mmax_nine_eq_final`, `Mmax_ten_eq_final` and `Mmax_values_final` under "Over every infinite
    field" without "for Paper III's `M(r)` (`Mmax`)".
- Paper VI draft:
  - Lines 49 and 117 say "the master-step modules they import", but the list includes `Statements` and `LogArith`.
    Better: "and the modules they import".
  - The table header "Premises" (line 146) could read "Named inputs", to match the wording of the rest of the draft.
- Fix: as indicated.

---

## Overall verdict — PASS with nits

Both version-2 records do what they claim.

- The version-1 trees are unchanged, and every added module is byte-identical to the Paper VII Lean record v2,
  apart from the two new files per record.
- The new modules prove every named input of the paper's own version-1 modules (`PaperIV`, resp. `PaperVI`), each
  with exactly its type.
- The resulting statements match Paper IV, Theorem 1.2 (2) and Paper VI, Theorems 1.1 (2) and 1.2 (1)–(3) within
  the conventions carried over from version 1. Those conventions are infinite fields, `Mmax` as a supremum over
  algebraically closed fields, and no slice-rank clauses.
- Both clean builds compiled all 136 modules with only the three standard axioms.

The ten findings are documentation and assembly nits:

- D1 and E8 should be handled when the release copies are assembled.
- E1, E2, E4, E6 and E7 are one-line corrections to the drafts.
- E3, E5 and E9 are recommended but optional.
