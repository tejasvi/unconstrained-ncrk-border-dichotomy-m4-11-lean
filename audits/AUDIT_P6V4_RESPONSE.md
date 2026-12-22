# Response to the audit of Theorem 1.3(1), case δ = 0 (version 4 of the PaperVI Lean record)

The audit (`AUDIT_P6V4.md`) found the statement faithful and the proofs complete (all sections PASS or PASS with nits;
no finding affects correctness or faithfulness). The findings are handled as follows.

| # | Finding | Action |
|---|---|---|
| 1 | Two unused lemmas (`mapC_coeff_zero`, `eq_mapC_of_coeffs`) in `BorderPoly.lean`; `rowPick` had its lemma named `rowSel_mul`. | Applied: both lemmas removed, the lemma renamed `rowPick_mul`; the check module now prints the 67 remaining declarations. |
| 2 | Packaging: `BUILD_ORDER.txt`, `LICENSE`, `lakefile.toml`, `lean-toolchain` not in the source tree; the release description still listed Theorem 1.3(1)–(2) as not formalized. | Applied at assembly: the release adds them, `BUILD_ORDER.txt` lists the three new modules, `lakefile.toml` is replaced, and the release description lists Theorem 1.3(1) for `δ = 0` as formalized and the case `δ = 1` and Theorem 1.3(2) as not formalized. |
| 3 | The clean-build log names the host, has timing files with absolute paths and an extra hash list, and does not record the Mathlib revision. | Applied at assembly, as for version 3: the published `build_final/` holds the redacted `RESULTS.txt`, `SOURCES.sha256` and the `.out` files only; the Mathlib revision is in the release description and `lean/lakefile.toml`. |
| 4 | Paper line citations: Theorem 1.3 part (1) is lines 130–141 (statement 130–155), and the `ncrk` step is at line 447. | Applied in both module docstrings and in the docstring of `thm13_1_delta0`. |
| 5 | The docstring of `sysMat_mulVec_eq_zero` said "iff". | Applied: it now states the one direction proved. |
| 6 | (optional) The module docstring skipped the downward induction. | Applied: the docstring of `BorderDelta0.lean` mentions it. |

After these changes a new clean build of all 144 modules was run (see the release's `build_final/`).
