# Final audit of the PaperVI Lean 4 companion record, version 1: delta check after fixes

Scope: this audit compares the regenerated release copy with the pre-fix release copy that the first final audit
(`audits/AUDIT_P6V1_FINAL_1.md`) examined. It checks the fixes described in `audits/AUDIT_P6V1_FINAL_1_RESPONSE.md`
and repeats every mechanical check. It was read-only: nothing was built or run from the release. The new build record
in `build_final/` was taken as recorded and cross-checked for internal consistency.

## Verdict

**PASS.**

| Severity | Count |
|---|---:|
| MUST | 0 |
| SHOULD | 0 |
| NOTE | 4 (all optional) |

- All 2 MUST and 5 SHOULD findings of the first final audit are resolved.
- Eight of the nine NOTEs were handled as the response says, and the ninth was kept by choice, as the response states.
- The Lean changes touch only comments and docstrings.
- Every mechanical claim in `README.md` and `VERIFICATION.md` recomputes on the regenerated copy.

## (1) Resolution of the first final audit's findings

| Finding | Status | Evidence |
|---|---|---|
| MUST-1 (internal script name in `InstCert.lean`) | **Resolved** | The `lean/PaperVI/InstCert.lean` header now says only that the inverses were computed by exact rational arithmetic and are checked by `inst_S_mul` and `inst_Z_mul`. No script or file name remains anywhere in `lean/`. The fix was followed by a new recorded build and regenerated hashes |
| MUST-2 (premise of `M(r) ≤ H*_17(r)` presented as a cited result) | **Resolved** | See "MUST-2 fix in detail" below this table |
| SHOULD-1 (`Δ_Q = 0 ⇒ p = 0` clause) | **Resolved** | Lemma 3.1(1) is split into two coverage rows: "the two inequalities" and "the clause `Δ_Q = 0 ⇒ p = 0` — not formalized as a separate statement". The clause is in the "Not formalized" list. `audits/AUDIT_SUMMARY.md` is now consistent with the README |
| SHOULD-2 (proof-route gaps, undefined `L₅`) | **Resolved** | The headline defines `X(2,5)` and `L₅ = (Alt₃ ⊗ I₂) ⊕ E₁₁`. "Proof route" lists the different `M(11) ≥ 17` witness and the blow-up choice `R_y = [[1,1],[0,1]]` (the paper uses `[[0,1],[1,1]]`), and the `InstCert.lean` header records the `R_y` difference. The claim that both blow-ups are invertible agrees with the first audit's independent recomputation (determinant `+1` for each) |
| SHOULD-3 (final audit absent from `audits/`) | **Resolved** | `audits/` holds `AUDIT_P6V1_FINAL_1.md` and `AUDIT_P6V1_FINAL_1_RESPONSE.md`, byte-identical to the audit-folder originals. The README names both, and `SHA256SUMS` covers both. The sentence at `audits/AUDIT_SUMMARY.md:52` is now true |
| SHOULD-4 (renaming artifacts) | **Resolved** | `H13.lean` and `M11Upper.lean` cite `H*_13` as "the paragraph after Theorem 1.2". `H12s_sub_H13s` is described as "a derived identity … (not a statement of the paper)". No "the bound H*_13" or "last sentence" remains |
| SHOULD-5 (`H13Base'` docstring) | **Resolved** | The docstring says the first three components are cited, and that `M(12) ≤ 21` also follows from `M(5) ≤ 7` by `ncrk_le_20_of_base5` (module `PaperVI.Core9`). The README says the same. The reference is correct |
| NOTE-1 (`univ_comp` form) | Handled | The coverage row says "stated for abstract block families; the paper's setting is an instance" |
| NOTE-2 (`axiom` in a comment) | Handled | The comment now reads "add no axioms". No whole-word forbidden token remains in any of the 90 files, comments included |
| NOTE-3 (step labels from the notes) | Handled | "Step A1" and "Steps A2–A3" were replaced in `CompIneq.lean`, `Core9.lean` and `Reduction.lean` by paper-based descriptions, which match the paper's Part (1) structure. None remain |
| NOTE-4 ("trichotomy") | Handled | The row label is now "the three alternatives" |
| NOTE-5 (build threading) | Handled | The README now reads "one thread (`--threads=1`) … at most four files at a time". `build_final/RESULTS.txt` shows at most 4 concurrent compilations |
| NOTE-6 (vendored file name) | Handled | The README describes the omitted module by its role. The description matches that module's header ("Theorem 1.3 without named hypotheses") |
| NOTE-7 (`crk` over finite `K`) | Handled | The `Instanton.lean` header now explains the finite-field reading and the instance `K = F̄`. The explanation is correct |
| NOTE-8 ("Also" block) | Handled | The field scope and the premises of `ncrk_le_H17s'` and `ncrk_le_H13s'` are stated |
| NOTE-9 (Paper III source line number) | Kept, as the response states | Optional, and consistent with the vendored files |

**MUST-2 fix in detail.** Every place the first audit flagged now names Theorem 1.2(2) as part of the premise:
- `README.md:3–6`: the opening paragraph says some results are proved from named hypotheses, that Theorem 1.2(3)
  rests on cited base cases together with Theorem 1.2(2) (not formalized), and gives the field scope.
- `README.md:92`: "named hypothesis" is redefined as a result not formalized here, with `H17Base'` named as the
  exception that contains Theorem 1.2(2).
- `README.md:45–48` and the coverage row at `README.md:116`: the premise reads "`H17Base'` (cited base cases and
  Theorem 1.2(2), not formalized)".
- The `H17Base'` docstring (`lean/PaperVI/Exact1213.lean:60–62`) says the same.

## (2) The Lean diffs touch only comments and docstrings

The comparison is against the pre-fix release copy:
- 82 of the 90 Lean files are byte-identical.
- The other 8 are `CompIneq`, `Core9`, `Exact1213`, `H13`, `InstCert`, `Instanton`, `M11Upper` and `Reduction`.

For these 8 files:
- With all `/- … -/` blocks (including `/--` and `/-!`) and `--` line comments removed, the code is identical.
- Every diff hunk was also read line by line. Each changed line lies inside a module docstring, a declaration
  docstring, or a `--` comment.
- The two tactic-block comments (`Core9.lean:146,152`) keep their bullet prefix `  · --` unchanged.
- No declaration, statement, proof, indentation or import changed.

Consistently, `build_final/PaperVICheck_AxPaperVI.out` is byte-identical to the pre-fix one.

## (3) README and VERIFICATION claims, including the new build wording

The new build wording (`README.md:61`, `README.md:83–86`) is accurate as recorded.
- **Every module recompiled from source:**
  - `build_final/RESULTS.txt` lists all 90 modules with `rc=0`, and their 90 source hashes equal the current files.
  - It also records a single run, from `START` to `ALLDONE`.
- **Dependency order:** for every module, every non-Mathlib import finished at or before the time the module started.
  This matches `lean/BUILD_ORDER.txt`: waves of at most 4 files, each importing only from earlier waves.
- **"Each module imported only oleans written earlier in the same run":** this is supported, because every one of the
  90 modules was recompiled in that order, and every import of the 90 files is one of the 90 or Mathlib.
- **"An earlier build went into an empty olean directory; its sources differed from these only in comments":**
  confirmed by (2). The earlier build's recorded hashes were verified against the pre-fix sources in the first audit.

The README's other claims still hold:
- The headline and coverage claims match the code. Only comments changed, so the statement-faithfulness verdicts of the
  first audit carry over unchanged.
- The module counts, toolchain, Mathlib revision, citations and the "Not formalized" list are accurate.

`VERIFICATION.md` is accurate:
- 90 rows, with hashes and line counts matching.
- The total, 18356 lines, is correct.
- The forbidden-token count is 0, now true even including comments.
- 90/90 modules exited with code 0, and the library outputs are empty.
- 171/171 axiom lines are within the allowed set.
- 90/90 source hashes equal the build record.
- 73/73 vendored files are byte-identical.

## (4) Hygiene

A full-text search of all release files found:
- no filesystem paths, user or host names, or internal work vocabulary or numbering;
- no script names and no names of AI models or vendors.

No result is labelled "unconditional", and the README now avoids that word in file names too. The generative-AI
acknowledgement is unchanged and present. The response file is clean.

## (5) Recomputed checks

| Check | Result |
|---|---|
| Lean files | 90 (16 `PaperVI`, 1 `PaperVICheck`, 24 `PaperIV`, 10 `TensorRanksII`, 37 `MLNC`, 2 `Bridge`) |
| `SHA256SUMS` | 191 entries (the previous 189 plus the two audit files), all match; every release file is listed except `SHA256SUMS` itself |
| `VERIFICATION.md` file table | 90/90 hashes and line counts match; the total of 18356 lines matches |
| Build record | 90 recorded source hashes equal the current files; 90/90 `rc=0`; 90 `.out` files; 89 library outputs empty (0 errors, 0 warnings); dependency order respected; at most 4 concurrent compilations |
| Vendored code | 73/73 files byte-identical to the PaperIV Lean 4 companion record version 1 |
| Axiom-check coverage | 171 `PaperVI` declarations; all 171 are printed in `AxPaperVI.lean`, with no extra names; output order equals print order |
| Axiom lines | 171/171 within `[propext, Classical.choice, Quot.sound]`: 141 use all three, 27 `[propext, Quot.sound]`, 2 `[propext]`, 1 `[Quot.sound]` |
| Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`) | 0 whole-word occurrences in all 90 files, comments included |
| Other kernel-relevant options | none; the only `set_option` is `linter.unusedSectionVars false` in vendored `MLNC/TightSup.lean` |

## Remaining notes (optional)

**NOTE-A. `README.md:31`: the headline label for Lemma 3.1(1).** It still reads "Lemma 3.1(1), the universal
compression inequality" without the qualifier "the two inequalities". The opening paragraph and the coverage table do
carry it. Consider adding it here for consistency.

**NOTE-B. `README.md:64`, `README.md:158`: "a final audit of this release copy".** `AUDIT_P6V1_FINAL_1.md` examined the
pre-fix copy, and this delta check examines the regenerated one. If this report is added to `audits/`:
- mention it in both README places and in `audits/AUDIT_SUMMARY.md:52`;
- regenerate `SHA256SUMS`.

**NOTE-C. `README.md:85–86`: the olean directory of the final build is not named.** The Building section implies, but
does not say, that the final build wrote into the olean directory of the earlier build. The safety argument ("each
module imported only oleans written earlier in the same run") is correct and supported by the record. Saying it
outright would leave nothing to infer.

**NOTE-D. `audits/AUDIT_P6V1_FINAL_1.md`: the copied first audit.**
- It refers to line numbers of the pre-fix README.
- It quotes the word "unconditional" once (to say no result is so labelled), and it quotes the vendored file name
  that the README no longer uses.

This is normal for an audit record kept with its response, and no action is needed.
