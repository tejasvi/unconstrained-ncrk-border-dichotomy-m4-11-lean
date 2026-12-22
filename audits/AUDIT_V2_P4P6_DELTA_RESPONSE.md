# Response to the delta audit of version 2 of the PaperIV and PaperVI Lean records

The delta audit of the slice-rank and every-field forms found the delta, statements, proofs and builds correct
(verdict PASS with nits) and raised seven findings, all on the release descriptions. All were applied; no Lean file
changed, so the audited builds are the shipped ones.

- **F1 (Lemma 2.1 in the PaperIV "Not formalized" list).** The entry now lists only the equality of `Mmax` with the
  paper's `M(r)`, notes that the bounds over every field are stated directly, and says that the equality
  `ncrk_F(L) = ncrk(L_{F̄})` is in the included Paper III modules (`PaperIII.ncrk_bc_eq`), while the identity
  `PR_F = ncrk_F` of that lemma is not formalized here.
- **F2 (superseded docstrings).** Both descriptions and `REPORT.md` now name `NoNamedInput.lean` and
  `AnyFieldSR.lean`; `REPORT.md` refers to "the last two sections".
- **F3 (PaperVI table, "File" column).** The rows for Theorem 1.2(3) and `H*_13` now include `AnyFieldSR`.
- **F4 (PaperVI "Headline results").** A paragraph "Over every field `F` (index types in `Type`), with no named
  input" lists `ncrk_le_H17s_anyField`, `sliceRank_le_H17s` and `ncrk_le_H13s_anyField`.
- **F5 (Axioms rows).** Both rows now say "the included modules that the new modules use" (PaperIV) and "the
  included modules that they use" (PaperVI).
- **F6 (Conventions).** Both conventions paragraphs now say that the forms in `AnyFieldSR.lean` hold over every field
  `F`, with `r = crk(L_{F̄})`.
- **F7 (PaperVI "Not formalized").** The entry on other slice-rank corollaries is removed; the paper states none.

The report is shipped as `audits/AUDIT_V2_P4P6_DELTA.md` and this response as
`audits/AUDIT_V2_P4P6_DELTA_RESPONSE.md`; the shipped build logs are redacted as before (host removed, no `.time`
files).
