# Summary of the development audits (PaperVI Lean record, version 1)

Three independent statement-faithfulness audits were run while the `PaperVI` modules were developed, under
working names that were later renamed. Each auditor was an AI agent that did not write the code. Each was asked
to compare the Lean statements with the source statements of Paper VI, look for hidden hypotheses and over-claims,
and check axiom-check coverage.

All three returned PASS-with-fixes, with no MUST items. Every SHOULD item was addressed before this release, as
summarized below. Module names are given as in this release.

## Audit 1: statements of Theorem 1.1 and the bound `H*_13` (`Statements.lean`, `H13.lean`)

**Verdict:** PASS-with-fixes. 0 MUST, 4 SHOULD, 11 NOTE.

- **The proof of Theorem 1.1(2) uses the shape analysis of minimal compressions** from the proof of Theorem 1.1(1).
  Fixed: added `SpanShapes`, proved as `spanShapes_holds`.
- **The source uses the `Alt₃` normal form and Paper III Lemma 3.2.** Resolved: the Lean proofs avoid both, and no
  hypothesis standing in for them appears; the final audit of Theorem 1.1 confirmed this.
- **The `H*_13` base-case bundle contained `M(11) ≤ 17`.** Fixed: added `H13Base'` and `ncrk_le_H13s'`, whose
  hypotheses omit it.
- **The header over-claimed.** Fixed: added "Not formalized" lists.

## Audit 2: the full development of Theorem 1.1 (`GenCases`, `Seven`, `Span`, `Residual`, `M11QFacts`, `M11Upper`)

**Verdict:** PASS-with-fixes. 0 MUST, 2 SHOULD, 11 NOTE.

- **There was no `Mmax`-level form of the `H*_13` bound.** Fixed: added `Mmax_le_H13s'`.
- **One docstring of an unused lemma (`gen_plane_contra`) was inaccurate.** Fixed: the docstring was reworded.
- **Confirmed:**
  - every headline statement matches the source;
  - `Base5` (`M(5) ≤ 7`) is the only named hypothesis of `M(11) ≤ 17`, and the source uses it in the same two places;
  - the vendored `PaperIV`/`TensorRanksII` files match the published record.

## Audit 3: lower bounds, `H*_17`, Lemma 3.1(1), Theorem 1.2(1) and Theorem 1.3(3) (`Lower`, `H17`, `InstCert`, `Instanton`, `CompIneq`, `Reduction`, `Core9`, `Exact1213`)

**Verdict:** PASS-with-fixes. 0 MUST, 5 SHOULD, 7 NOTE.

- **Stale "not formalized" entries for `M(11) ≥ 17`.** Fixed.
- **`inst_counterexample` assumed an infinite field.** Fixed: it now holds over every field. The case `t = 0` uses the
  kernel vectors `e₁` and `(0, y², −xy, x², 0, …)`.
- **The lower-bound statements did not say they are over infinite fields.** Fixed: the module headers now say so.
- **The constant-rank property of the borders in Theorem 1.3(3) is not formalized.** Fixed: this is now stated
  explicitly; only the rank data `crk = 10`, `ncrk = 12` are formalized.
- **The "Not formalized" lists were incomplete.** Fixed: they now include Lemma 3.1(2), the clause
  "`Δ_Q = 0 ⇒ p = 0`" and Theorem 1.3(1)–(2).
- **Confirmed:**
  - all 432 entries of the `12 × 12` coefficient matrices match the paper's `P`, `B`, `C`, `B₀` and `C₂`;
  - `Core9` is neither circular nor vacuous;
  - `decide +kernel` adds no axiom;
  - the axiom check covers every declaration.

The final audit of the release copy (`AUDIT_P6V1_FINAL_1.md`), the response to it (`AUDIT_P6V1_FINAL_1_RESPONSE.md`) and a delta check of the fixed copy (`AUDIT_P6V1_FINAL_2.md`) are in this folder.
