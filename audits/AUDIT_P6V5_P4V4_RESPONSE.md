# Response to the audit of the every-field modules (PaperVI Lean record version 5, PaperIV Lean record version 4)

The audit (`AUDIT_P6V5_P4V4.md`) found both statements faithful and both proofs complete (sections (a), (b) PASS;
(c)–(e) PASS with nits; no finding is blocking). The findings are handled as follows.

| # | Finding | Action |
|---|---|---|
| 1 | Packaging: the source trees lack `BUILD_ORDER.txt`, `LICENSE`, `lakefile.toml`, `lean-toolchain`; the not-formalized items of both release descriptions must be updated. | Applied at assembly: each release adds them, `BUILD_ORDER.txt` lists the new modules, `lakefile.toml` is replaced; both release descriptions update their not-formalized items (Paper VI: the finite-field item no longer lists Theorem 1.2(1); Paper IV: the `Mmax` item now states what remains). |
| 2 | The clean-build logs are not publishable as they stand. | Applied at assembly, as for the released logs: the published `build_final/` holds the redacted `RESULTS.txt`, `SOURCES.sha256` and the `.out` files only; the Mathlib revision is in the release descriptions and `lean/lakefile.toml`. |
| 3 | `lean/PaperVI/EveryField.lean`: paper line numbers (`M(r)` at lines 71–75, the "every value and bound" sentence at line 69, the list at lines 110–112). | Applied in the module docstring and in the docstrings of `MF` and `MF_values`. |
| 4 | `lean/PaperIV/EveryField.lean`: `MF` cited the lines that define `M(r)` over all fields, and the per-field reading was not explained. | Applied: the module docstring explains that Theorem 1.2 (line 114) defines `M(r)` over all fields and that part (2) (lines 117–120) is read as the statement over each single field `F`, and that the values for every `F : Type` give the same values for the maximum over all fields `F : Type`; the docstring of `MF` cites lines 117–120. |
| 5 | `lean/PaperIV/EveryField.lean`: the values are at lines 117–120; the witnesses at `r = 9, 10` and the source of the upper bounds differ from the paper's proof. | Applied: line numbers corrected; the module docstring says that the upper bounds come from `M(r) ≤ H*_12(r)` over every field, not from lines 436–466, and that at `r = 9, 10` the witnesses are `X(2, 5) ⊕ L₃`, `X(2, 5) ⊕ L₄`, not the direct sums of line 434. |
| 6 | (optional) Say that Lean's `ncrk L` is the minimal compression size over `F`, equal to that over `F̄` by `PaperIII.ncrk_bc_eq`. | Applied in both module docstrings. |

The changes are docstrings only; new clean builds of both trees followed (see each release's `build_final/`).
