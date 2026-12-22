# Response to the audit of version 2 of the PaperIV and PaperVI Lean records

The audit found the statements, proofs, byte identity and builds correct (verdict PASS with nits). All ten findings
concern the release descriptions or the assembly of the release copies; none concerns a Lean statement or proof. All
were applied; no Lean file changed, so the audited builds are the shipped ones.

- **D1 (build host and `.time` files).** `build_final/RESULTS.txt` shows `host (redacted)`, and `build_final/` holds
  only `RESULTS.txt`, `SOURCES.sha256` (the SHA-256 of the compiled sources) and the `.out` files, as in version 1.
- **E1 (scope of "no named input remains").** Both descriptions now say that no named input remains in the results of
  the paper, and that modules included from other records keep their own forms with named inputs, which these results
  do not use and which the other record proves (in the PaperIV record: `ncrk_le_H17s'`, `ncrk_le_H17s` with
  `H17Base'`, `H17Base`; in the PaperVI record: `H12Base'`, `H12Base` and the three inputs of Paper IV, Theorem 1.3).
- **E2 ("files" of version 1).** Both descriptions now say "Lean files of version 1" and that `lean/lakefile.toml`
  and `lean/BUILD_ORDER.txt` are replaced.
- **E3 (route and witnesses of Paper IV).** The PaperIV description now says that `M(10) ≤ 16` is derived by a
  different route from the paper's own proof (lines 438–466, not formalized), and gives the paper's witnesses
  `X(2,5) ⊕ Alt₃ ⊕ E₁₁` and `X(2,5) ⊕ Alt₃^{⊕2}` (line 434) next to the Lean ones.
- **E4 (record names, DOI).** Both descriptions now name "the Paper III Sections 3–4 Lean record (version 6)", and the
  PaperIV description gives the PaperVI record's version-1 DOI, `10.5281/zenodo.25494294`.
- **E5 (version-1 docstrings).** Both descriptions now say that docstrings of version-1 modules describe version 1,
  and that where they call an item not formalized or a named hypothesis, `NoNamedInput.lean` supersedes them;
  `REPORT.md` of the PaperIV record says the same.
- **E6 (PaperVI contents and status).** The PaperVI description now says 17 `PaperVI` modules, that `AxPaperVI`
  covers the version-1 declarations and `AxNoNamedInput` the new ones, and its "Review" row mentions version 2.
- **E7 (PaperVI coverage).** The opening sentence now excludes the slice-rank clause of Theorem 1.2(3), and the
  "exact values" row says that the list `M(0), …, M(13)` is not one theorem here (`r ≤ 10` is
  `PaperIV.Mmax_values_final` in the PaperIV record, version 2; `r = 11, 12, 13` are in this record).
- **E8 (files cited).** `VERIFICATION.md` is generated for each release copy (with the hashes of the included files
  and of all Lean sources); line 5 of `REPORT.md` now says "named inputs"; the `build_final/` description says
  `RESULTS.txt` has the exit codes and `SOURCES.sha256` the source hashes; and this report is shipped as
  `audits/AUDIT_V2_P4P6.md`, with this response as `audits/AUDIT_V2_P4P6_RESPONSE.md`.
- **E9 (wording).** Applied: the blank line in the PaperIV "Headline results" list is removed and the `Mmax` results
  say "for Paper III's `M(r)` (`Mmax`)"; the PaperVI description says "and the modules they import" and its table
  header reads "Named inputs".
