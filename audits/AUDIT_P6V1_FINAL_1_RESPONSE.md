# Response to the final audit of the PaperVI Lean 4 companion record, version 1

Verdict received: PASS-with-fixes (2 MUST, 5 SHOULD, 9 NOTE). Every finding was addressed as below. No statement
and no proof changed: the Lean edits are to comments and docstrings only. After the edits every module was
recompiled from source in dependency order: 90/90 modules compiled, with 0 errors and 0 warnings, and 171/171
`#print axioms` lines are within `[propext, Classical.choice, Quot.sound]` (`build_final/`). `VERIFICATION.md` and
`SHA256SUMS` were regenerated.

## MUST

- **MUST-1 (fixed).** The `lean/PaperVI/InstCert.lean` header no longer names a generating script. It now says the
  inverses were computed by exact rational arithmetic and that `inst_S_mul` and `inst_Z_mul` check them.
- **MUST-2 (fixed).** In `README.md`:
  - The opening paragraph now says that some results are proved from named hypotheses. It says Theorem 1.2(3) is
    proved from cited base cases together with Theorem 1.2(2), which is not formalized. It also states the field
    scope.
  - "Named hypothesis" is now defined as a result not formalized here. The definition notes that `H17Base'` also
    contains Theorem 1.2(2) of this paper.
  - The Theorem 1.2(3) item and coverage row now read "`H17Base'` (cited base cases and Theorem 1.2(2), not
    formalized)".
  - The `H17Base'` docstring says the same.

## SHOULD

- **SHOULD-1 (fixed).** The coverage table now splits Lemma 3.1(1) into two rows. One row is "the two inequalities"
  and maps to `univ_comp` and `univ_comp_codim`. The other row is the clause `Δ_Q = 0 ⇒ p = 0`, marked not formalized
  as a separate statement. The clause has also been added to the README's "Not formalized" list.
- **SHOULD-2 (fixed).**
  - The headline now defines `X(2,5)` and `L₅ = (Alt₃ ⊗ I₂) ⊕ E₁₁`, with `crk = 5` and `ncrk = 7`.
  - "Proof route" gained two items: the `M(11) ≥ 17` witness `X(2,5) ⊕ L₅` (the paper uses `X(2,5) ⊕ Alt₃ ⊕ Alt₃ ⊕ E₁₁`
    in independent variables), and the blow-up choice `R_y = [[1, 1], [0, 1]]` (the paper uses
    `[[0, 1], [1, 1]]`).
  - The `InstCert.lean` header also records the `R_y` difference.
- **SHOULD-3 (fixed).** This report and this response are now in `audits/`, and the README names both files.
- **SHOULD-4 (fixed).**
  - `H13.lean` and `M11Upper.lean` now cite `H*_13` as "the paragraph after Theorem 1.2".
  - `H12s_sub_H13s` is described as a derived identity, not a statement of the paper.
- **SHOULD-5 (fixed).** The `H13Base'` docstring now says that its first three components are cited and not proved
  here, and that `M(12) ≤ 21` also follows from `M(5) ≤ 7` by `ncrk_le_20_of_base5`. The README says the same. No
  variant theorem was added.

## NOTE

1. Addressed: the Lemma 3.1(1) row says it is stated for abstract block families and that the paper's setting is an
   instance.
2. Addressed: the `InstCert.lean` comment now reads "both are checked by the kernel and add no axioms". No whole-word
   `axiom` remains in `lean/PaperVI`.
3. Addressed: "Step A1" and "Steps A2–A3" were replaced in `CompIneq.lean`, `Core9.lean` and `Reduction.lean`. The new
   wording is "uniqueness of `(0, q)` in the proof of Theorem 1.2(1)" and "the cases `r_{Q_Q} = 2, 3` of the paper's
   proof".
4. Addressed: the row label is now "the three alternatives".
5. Addressed: the README build description now reads "one thread per file, at most four files at a time". It also
   says the final build recompiled every module from source in dependency order. An earlier build, from sources that
   differed only in comments, went into an empty olean directory.
6. Addressed: the README describes the omitted vendored file by its role instead of its file name.
7. Addressed: the `Instanton.lean` header explains `crk` over finite `K` and says the paper's statement is the
   instance `K = F̄`.
8. Addressed: the "Also" block states the field scope and the premises of `ncrk_le_H17s'` and `ncrk_le_H13s'`.
9. Kept as is: source line numbers follow the convention of the vendored files.
