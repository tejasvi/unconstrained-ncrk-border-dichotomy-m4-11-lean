# Response to the audit of version 3 of the PaperVI Lean record

The audit found the statements, proofs, byte identity and build correct (verdict PASS with nits). All nine findings
concern the release description or the assembly of the release copy; none concerns a Lean statement or proof, and no
Lean file changed.

1. **"Over every field" for the list of Theorem 1.2(1).** The release description now says that the list is stated
   for Paper III's `M(r)` (`Mmax`, a supremum over algebraically closed fields), and "Not formalized" lists the list
   over each finite field.
2. **The version-2 DOI.** The placeholder is filled with the DOI of version 2 when the release copy is assembled,
   after version 2 is published.
3. **The check modules in "Contents".** `AxNoNamedInput.lean` is marked as version 2, and `AxBorderTable.lean`
   (version 3) is listed.
4. **The "Axioms" row** now says that `AxBorderTable` covers every declaration of `BorderTable.lean`.
5. **"Both check modules of version 2 are unchanged."** Corrected.
6. **The docstring of `Instanton.lean`.** The release description now says that `BorderTable.lean` supersedes its
   remark that the constant-rank property is not formalized (the file stays byte-identical to version 2).
7. **`B0_ker`.** The release description now says that `B v = 0 ⇒ v = 0` is proved inside `border_rank_B`, with the
   lemma `B0_ker` applied to each copy of `B_0`.
8. **Headline results and review.** `Mmax_values_0_13_final` is listed under the headline results, and the review
   entries cite this audit and this response.
9. **Packaging.** The release copy is assembled as for version 2: the build host is redacted in
   `build_final/RESULTS.txt`, `build_final/SOURCES.sha256` holds the hashes of the compiled sources, and
   `VERIFICATION.md`, `SHA256SUMS` and the `lakefile.toml` version are generated for version 3.
