# Final audit of the PaperVI Lean 4 companion record, version 1

Scope: the release copy (`README.md`, `VERIFICATION.md`, `SHA256SUMS`, `lean/`, `build_final/`, `audits/`) read against
the LaTeX source of the paper (Theorems 1.1–1.4, Lemma 3.1, bibliography). Read-only audit: nothing was built or run
from the release. The build record in `build_final/` was taken as recorded and cross-checked for internal consistency.
The vendored code was checked for byte identity with the PaperIV Lean 4 companion record version 1, not re-audited.

## Verdict

**PASS-with-fixes.**

| Severity | Count |
|---|---:|
| MUST | 2 |
| SHOULD | 5 |
| NOTE | 9 |

Every formal statement in the coverage table is a faithful statement, or a faithful generalization, of the paper
result or part it is mapped to. The integer data of Theorem 1.3(3) match the paper entry by entry, and every mechanical
claim in `VERIFICATION.md` recomputes. Both MUST items are documentation fixes:
- one internal file name has leaked into a Lean docstring;
- the README describes the premise of the `H*_17` bound as a "cited result", but that premise contains the paper's own
  unformalized Theorem 1.2(2).

Fixing MUST-1 changes `lean/PaperVI/InstCert.lean`. Its hash is recorded by the build, so the fix needs a new recorded
build and regenerated `VERIFICATION.md` and `SHA256SUMS`.

## Coverage table: faithfulness verdicts

| README row | Lean | Verdict |
|---|---|---|
| Theorem 1.1(1), trichotomy | `span_dichotomy`, `spanDichotomy_holds` | **Faithful.** Over every infinite `K`, `crk Q = 5 → ncrk Q = 7 → dQ Q ≤ 9 ∨ HasComp Q 6 1 ∨ HasComp Q 3 4`. At `K = F̄` this is exactly the paper's statement; for other infinite `K` it is a generalization. `HasComp` matches the paper's convention: `p = dim Y` covered rows, `q = codim U` covered columns, and a `(c−p)×(b−q)` zero block. See NOTE-4 on the label. |
| Theorem 1.1(1), "in particular" | `span_dichotomy_unique`, `spanDichotomyUnique_holds` | **Faithful.** "`(0,7)` is the unique minimal compression" is encoded as "no `(p,q)`-compression with `p ≥ 1`, `p+q = 7`". Given `ncrk = 7`, this is equivalent to the paper's definition. |
| Theorem 1.1(1), transposed | `span_dichotomy_unique_row`, `spanDichotomyUniqueRow_holds` | **Faithful.** Here `q ≥ 1` is excluded, and `dQrow = dQ ∘ trSp` is the row-span dimension. |
| Proof of 1.1(1): shapes of size-7 compressions | `comp_shapes`, `spanShapes_holds` | **Faithful to the proof.** The shapes are `(0,7)`, `(6,1)` or `(3,4)`, or else `d_Q ≤ 7`. This matches the paper's case list `(7,0)`, `(4,3)`, `(1,6)` ⇒ `d ≤ 7`, with `(5,2)` and `(2,5)` impossible. |
| Theorem 1.1(2), `M(11) ≤ 17` | `ncrk_le_17`, `ncrkLe17_of_base5`, `Mmax_eleven_le` | **Faithful given `Base5`.** `Base5 K` is exactly "`crk L = 5 → ncrk L ≤ 7` over `K`" (Paper III, Proposition 3.3; the numbering was checked against the Paper III source). It is no stronger than the cited input. |
| Theorem 1.1(2), `M(11) ≥ 17` | `exists_crk11_ncrk17`, `seventeen_le_Mmax_eleven` | **Faithful.** The witness differs from the paper's (see SHOULD-2). |
| Theorem 1.1(2), `M(11) = 17` | `ncrk_eleven_exact`, `Mmax_eleven_eq` | **Faithful given `Base5`.** It holds over each infinite `K`, or for `Mmax` given `Base5` over every algebraically closed `K : Type`. |
| Theorem 1.2(1), `M(12) ≤ 20`, `M(13) ≤ 21` | `ncrk_le_20_of_base5`, `ncrk_le_21_of_base5` | **Faithful given `Base5`.** `Core9` is discharged by `core9_of_base5`, so it is not an extra premise. |
| Theorem 1.2(1), lower bounds | `exists_crk12_ncrk20`, `exists_crk13_ncrk21`, `twenty_le_Mmax_twelve`, `twentyone_le_Mmax_thirteen` | **Faithful.** The witnesses are `X(2,5)^{⊕2}` and `X(2,5)^{⊕2} ⊕ E₁₁`, as in the paper. In the code, `E₁₁` is the `r = 1` three-generator space, which is the `1 × 1` space spanned by `[1]`. |
| Theorem 1.2(1), exact values | `ncrk_twelve_exact`, `ncrk_thirteen_exact`, `Mmax_twelve_eq`, `Mmax_thirteen_eq` | **Faithful given `Base5`.** |
| Theorem 1.2(2) | — | **Honestly listed** as not formalized. |
| Theorem 1.2(3), closed form of `H*_17` | `H17s_closed`, `H17s_strictMono`, `H17s_values_1_25` | **Faithful.** `H17s` is defined by the recursion with base values. `H17s_closed` gives exactly `2r − s₂(r) − I(r;4,6) − I(r;8,12) − 2I(r;12,14) − I(r;14,15) − I(r;16,18)` for `r ≥ 1`, and `H17s 0 = 0`. `I` is defined via `a·2^t ≤ r < b·2^t`, which `IndP_iff_floor` shows equivalent to the paper's floor form. The values for `r = 1..24` agree with the paper's table. |
| Theorem 1.2(3), `M(r) ≤ H*_17(r)` | `ncrk_le_H17s'`, `Mmax_le_H17s'` | **Faithful as a conditional statement, but the README labelling is misleading (MUST-2).** `H17Base'` contains `M(14) ≤ 24`, `M(16) ≤ 28` and `M(17) ≤ 29`, which are Theorem 1.2(2) of this paper (not formalized), together with the cited `M(5)`, `M(8)` and `M(10)`. The slice-rank part and finite fields are honestly listed as not formalized. |
| `H*_13` (after Theorem 1.2) | `H13s_closed`, `H12s_sub_H13s`, `ncrk_le_H13s'`, `Mmax_le_H13s'` | **Faithful.** The closed form `2r − s₂(r) − I(r;4,6) − I(r;8,13)` matches the paper, and the values agree with the paper's table. `H13Base'` contains only cited inputs. Its `M(12) ≤ 21` part is redundant (SHOULD-5). |
| Lemma 3.1(1) | `univ_comp`, `univ_comp_codim` | **Faithful for both inequalities**, in an abstract block-family form (NOTE-1). The pointwise bound `r_min + 2 dim Q(X₀)U + r_R ≤ r + p` gives `p ≥ 2crk(Q₁₂) − Δ_Q`, and `r_min + 2r_Q + r_R ≤ r + p + 2q` gives `p + 2q ≥ 2r_Q − Δ_Q`. The "in particular" clause `Δ_Q = 0 ⇒ p = 0` is not formalized as a separate statement, and the README does not say so (SHOULD-1). |
| Lemma 3.1(2) | — | **Honestly listed** as not formalized and not needed. |
| Theorem 1.3(3), `crk = 10`, `ncrk = 12` | `inst_counterexample` | **Faithful.** `instSpace K = span{A_t, A_x, A_y}`. All 432 entries of `instAt`, `instAx` and `instAy` were checked by hand against the paper's `P`, `B = diag(B₀,B₀)`, `C = diag(B₀ᵀ,B₀ᵀ)`, `B₀` and `C₂`; all agree. The `10 × 10` minor matches the paper: rows 3–12 and columns 1–4, 7–12 of `M(1,0,1)`, i.e. rows {1,2} and columns {5,6} deleted. The `t ≠ 0` kernel vectors were checked by hand against `B₀ᵀ`, and so were the `t = 0` vectors. |
| Theorem 1.3(1)–(2), constant border ranks | — | **Honestly listed** as not formalized. |
| Theorem 1.4 | — | **Honestly listed** as not formalized. |

**Headline results.**
- All headline claims match the code, with these exceptions:
  - the `H17Base'` description (MUST-2);
  - the undefined `L₅` (SHOULD-2);
  - the "Also" block, which does not state the field (NOTE-8).
- The field hypotheses are as claimed:
  - `[Infinite K]` on Theorem 1.1, Lemma 3.1(1), the witnesses and the `Base5` results;
  - an arbitrary field on `inst_counterexample`;
  - `IsAlgClosed K` (for all `K : Type`) on the `Mmax` forms.
- No hypothesis is unsatisfiable or trivializing:
  - `Base5`, `H13Base'` and `H17Base'` are true statements, given Papers III/IV and Theorem 1.2(2);
  - `Core9` is proved;
  - `hmin` in `univ_comp` is satisfied by the paper's `r_min`;
  - `hRQ` and `hRPQ` are discharged in `Reduction.lean` via `block_core` and `block_core_RPQ`.

## Findings

### MUST

**MUST-1. `lean/PaperVI/InstCert.lean:10`: internal file name in a docstring (release-hygiene leak).**
- **Issue:** the module docstring says the certificates were generated by a script under `scripts/` and gives that
  script's internal file name. The name carries an internal work-item number, and the script is not part of the
  release, so the reference dangles.
- **Fix:** replace the line with a neutral sentence, e.g. "The integer inverses were computed by exact rational
  arithmetic; both are integral, and their correctness is what `inst_S_mul` and `inst_Z_mul` check." Then:
  - redo the recorded build, since `build_final/RESULTS.txt` records the file's hash;
  - regenerate the hash rows in `VERIFICATION.md` and `SHA256SUMS`.

**MUST-2. `README.md:3`, `README.md:42`, `README.md:82`, `README.md:106`: the premise of `M(r) ≤ H*_17(r)` is presented as a cited result, but it contains this paper's own unformalized Theorem 1.2(2).**
- **Issue:**
  - `README.md:82` defines "named hypothesis" as "a cited result taken as an explicit premise".
  - `H17Base'` (`lean/PaperVI/Exact1213.lean:62–65`) bundles the cited `M(5) ≤ 7`, `M(8) ≤ 13` and `M(10) ≤ 16`
    with `M(14) ≤ 24`, `M(16) ≤ 28` and `M(17) ≤ 29`. Those three bounds are Theorem 1.2(2) of this paper, which the
    README itself lists as not formalized.
  - The opening sentence (`README.md:3`) says the record is "a formalization of … Theorem 1.2(1) and (3)", with no
    qualifier.
  - Together these read as "Theorem 1.2(3) is formalized modulo prior literature". It is in fact formalized modulo
    prior literature *and* Theorem 1.2(2) of the same paper.
  - The individual base cases are listed correctly (`README.md:42`, `README.md:116`), so this is a wording defect, not
    a hidden hypothesis.
- **Fix:**
  - At `README.md:82`, define a named hypothesis as "a result not formalized here (cited from Papers III/IV, or, in
    `H17Base'`, Theorem 1.2(2) of this paper) taken as an explicit premise".
  - In the Theorem 1.2(3) row (`README.md:106`) and the "Also" block, write "`H17Base'` (cited base cases and Theorem
    1.2(2), not formalized)".
  - At `README.md:3`, qualify the claim, e.g. "Theorem 1.2(3) given Theorem 1.2(2) and cited base cases; some parts
    conditional on named hypotheses, all over infinite fields except Theorem 1.3(3)".
  - Optionally, add the same remark to the `H17Base'` docstring.

### SHOULD

**SHOULD-1. `README.md:108`, `README.md:117–125`: the "in particular" clause of Lemma 3.1(1) is not formalized, and the README does not say so.**
- **Issue:**
  - The coverage row "Lemma 3.1(1)" is unqualified, but only the two inequalities are formalized.
  - The clause "if `Δ_Q = 0`, every minimal compression has `p = 0`" has no separate statement.
  - The header of `lean/PaperVI/Exact1213.lean:23–24` says so, and `audits/AUDIT_SUMMARY.md:44–45` asserts that the
    "Not formalized" lists include this clause. The README list does not.
- **Fix:** label the row "Lemma 3.1(1), the two inequalities", and add "the clause `Δ_Q = 0 ⇒ p = 0` of Lemma 3.1(1)
  as a separate statement" to the README's "Not formalized" list.

**SHOULD-2. `README.md:25–27`, `README.md:127–139`: the list of proof-route differences is incomplete, and `L₅` is undefined.**
- **Issue 1: the `M(11) ≥ 17` witness differs from the paper's.**
  - The paper uses `X(2,5) ⊕ Alt₃ ⊕ Alt₃ ⊕ E₁₁` in independent variables.
  - The Lean uses `X(2,5) ⊕ L₅`, with `L₅ = (Alt₃ ⊗ I₂) ⊕ E₁₁` sharing variables (from MLNC `thm_dim3_exact`). This is
    documented only in the `lean/PaperVI/Lower.lean` header.
  - The README headline names `L₅` without defining it.
- **Issue 2: the `ncrk ≥ 12` certificate uses a different blow-up matrix.**
  - `lean/PaperVI/InstCert.lean:15,106` uses `R_y = [[1,1],[0,1]]`.
  - The paper's proof uses the symmetric `R_y = [[0,1],[1,1]]`.
  - An independent exact-integer recomputation, done outside Lean, gives determinant `+1` for both blow-ups. So this is
    purely a documentation gap, not a mathematical issue.
- **Fix:**
  - Define `L₅` in the headline.
  - Add both differences to "Proof route (differences from the paper)".
  - Optionally note in `InstCert.lean` that `R_y` differs from the paper's choice.

**SHOULD-3. `README.md:55`, `README.md:142`, `audits/AUDIT_SUMMARY.md:52`: the final audit is said to be in `audits/`, but it is not there.**
- **Issue:** the release copy's `audits/` contains only `AUDIT_SUMMARY.md`. The sentence "The final audit of this
  release copy, and the response to it, are in this folder" is not yet true.
- **Fix:** add this report and its response to `audits/` before publishing. Then regenerate `SHA256SUMS`, which already
  covers `README.md`, `VERIFICATION.md` and `audits/AUDIT_SUMMARY.md`. Otherwise, reword the three sentences.

**SHOULD-4. `lean/PaperVI/H13.lean:8,112,120,153` and `lean/PaperVI/M11Upper.lean:10,19,265`: leftover renaming artifacts in docstrings.**
- **Issue:**
  - The phrases "(Paper VI, the bound H*_13)", "(the bound H*_13)" and "**the bound H*_13: …**" read like a mechanical
    substitution for an earlier numbered result.
  - "(the bound H*_13, last sentence)" at `H13.lean:120` is a dangling reference. The paper has no numbered statement
    about `H*_13`, and it does not state `H*_12 − H*_13 = I(r;11,12)`.
- **Fix:** refer to "the paragraph after Theorem 1.2 (`H*_13`)". Describe `H12s_sub_H13s` as a derived identity, not a
  statement of the paper.

**SHOULD-5. `lean/PaperVI/M11Upper.lean:258–259`: the `H13Base'` docstring is inaccurate, and the hypothesis is redundant.**
- **Issue:**
  - The docstring calls its components "the base cases … not proved in this development".
  - Its component `M(12) ≤ 21` does follow inside the development from its own `M(5) ≤ 7` component, via
    `ncrk_le_20_of_base5`.
  - `ncrk_le_H17s'` already drops the analogous bounds in this way. Nothing is wrong logically, and the hypothesis is
    not stronger than the cited inputs.
- **Fix:** reword the docstring ("…`M(12) ≤ 21` is also a consequence of `M(5) ≤ 7` via `ncrk_le_20_of_base5`, proved
  in a later module"). Optionally, add an `H*_13` variant in `Exact1213.lean` whose premise is only `M(5)`, `M(8)` and
  `M(10)`.

### NOTE

**NOTE-1. `lean/PaperVI/CompIneq.lean:67–76`: `univ_comp` is stated for abstract block families.**
- `univ_comp` and `univ_comp_codim` take `pf`, `qf` and `rf` with pointwise `R Q = 0` and `R P Q = 0`, all compressions
  of size `≥ r + N`, and a parameter `rmin` such that every space with `ncrk ≥ N` has `crk ≥ rmin`.
- They do not require `crk L = r`, `b, c > r` or `N ≥ 1`. This makes them a generalization of the paper's lemma, which
  the paper's setting instantiates through Paper III Lemma 3.1(1) (`block_core`, `block_core_RPQ`).
- Consider one sentence in the README row saying so.

**NOTE-2. `lean/PaperVI/InstCert.lean:17`, `VERIFICATION.md:5`: the word "axiom" appears once in a comment.**
- The comment reads "(kernel-checked; no extra axiom)". This is the only whole-word occurrence of any forbidden token
  in the 90 files, and there is no axiom declaration.
- "Forbidden tokens … 0" is therefore true only for code. When `InstCert.lean` is edited for MUST-1, reword the comment
  (e.g. "adds no axioms"), or state in `VERIFICATION.md` that comments are excluded.

**NOTE-3. References to unpublished notes.**
- The README (`README.md:12–14`) explains "source note, line N".
- It does not explain the step labels "Step A1" and "Steps A2–A3 (of the source)". These appear at
  `CompIneq.lean:15,291`, `Core9.lean:18,20,146,152` and `Reduction.lean:11,18,31,209`, and they do not exist in the
  paper.
- Consider mapping them to the paper: "Part (1) of the proof of Theorem 1.2: uniqueness of `(0, q)`" and "Cases
  `r_{Q_Q} = 2` and `r_{Q_Q} = 3`".

**NOTE-4. `README.md:94`: the label "trichotomy".** The paper calls the result a "span dichotomy", and its three
alternatives are not exclusive ("at least one of"). The Lean disjunction is correct. Consider "three alternatives".

**NOTE-5. `README.md:75`: "It was single-threaded".** `build_final/RESULTS.txt` shows up to four files compiling
concurrently, consistent with `README.md:76`. Consider "each file was compiled with one thread; up to four files ran
concurrently".

**NOTE-6. `README.md:62`: the file name `Thm13Uncond.lean`.** This is the name of a file in the earlier published
record and does not label any result here. It is harmless, but the house style avoids that word; "the unused module
for Paper IV Theorem 1.3" would avoid it.

**NOTE-7. `inst_counterexample` over finite fields.**
- For finite `K`, the Lean `crk (instSpace K)` is the maximum over `K`-points, not the paper's `crk_F`, which is the
  `F̄`-generic rank. Both equal 10.
- The paper's statement follows from the instance `K = F̄`, because the coefficients are integral.
- One sentence in the `Instanton.lean` header would make this explicit.

**NOTE-8. `README.md:41–43`: the "Also" block omits the field qualifier.** `ncrk_le_H17s'` and `ncrk_le_H13s'` are over
infinite `K`, and the `Mmax_*` forms require the premise over every algebraically closed `K : Type`.

**NOTE-9. `lean/PaperVI/Statements.lean:18`: a line number in Paper III's LaTeX source.**
- The docstring cites "Paper III `main.tex`, line 80". It is correct (that line defines `(p, q)`-compressions), but
  readers of the PDF cannot use a source line number.
- The vendored files use the same convention, so this is optional.

## Recomputed checks

| Check | Result |
|---|---|
| Lean files in `lean/` | 90: 16 `PaperVI`, 1 `PaperVICheck`, 24 `PaperIV`, 10 `TensorRanksII`, 37 `MLNC`, 2 `Bridge`; matches README and `VERIFICATION.md` |
| `SHA256SUMS` | 189 entries, all match; every file of the release is listed except `SHA256SUMS` itself |
| `VERIFICATION.md` file table | 90 rows. All SHA-256 values and line counts match, and the total is 18349 lines, as stated |
| `build_final/RESULTS.txt` | 90 recorded source hashes equal the current files; 90 modules with `rc=0`; 90 `.out` files, one per module |
| `lean/BUILD_ORDER.txt` | 90 files, at most 4 per wave; every non-Mathlib import is from an earlier wave |
| Compiler output | the 89 library `.out` files are empty (0 errors, 0 warnings); `PaperVICheck_AxPaperVI.out` has 171 lines and no error or warning |
| Vendored code | 73/73 files byte-identical to the PaperIV Lean 4 companion record version 1; omitted from it: `PaperIV/Thm13Uncond.lean` and 14 of 16 `Bridge` modules, as stated |
| Axiom-check coverage | 171 top-level `PaperVI` declarations (89 `theorem`, 35 `lemma`, 47 `def`); all 171 printed in `AxPaperVI.lean`, with no extra names; output order equals print order |
| Axiom lines | 171/171 within `[propext, Classical.choice, Quot.sound]`: 141 use all three, 27 `[propext, Quot.sound]`, 2 `[propext]`, 1 `[Quot.sound]` |
| Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`) | 0 in code; one whole-word `axiom` in a comment (NOTE-2) |
| Other kernel-relevant options | none; the only `set_option` is `linter.unusedSectionVars false` in vendored `MLNC/TightSup.lean` |
| Integer certificates | `inst_S_mul` (`decide`) asserts `S · S⁻¹ = I₁₀` for the stated minor; `inst_Z_mul` (`decide +kernel`) asserts `Z · Z⁻¹ = I₂₄` for the blow-up. Both identities hold under an independent exact-integer recomputation done outside Lean, with `det S = det Z = 1`; the paper's symmetric `R_y` also gives `det = 1` |
| `instSpace` against the paper | 432/432 coefficient entries agree with Theorem 1.3(3) |
| Citations | Paper VI Zenodo `10.5281/zenodo.25489400`, concept `10.5281/zenodo.25489399` and aiXiv `2612.08214v1` agree with the publication record. Papers III/IV/V DOIs `…25458155`, `…25468760` and `…25482901` match the paper's bibliography. The vendored-record DOIs agree with the PaperIV record's delivery data |
| Theorem numbers | Theorems 1.1–1.4 and Lemma 3.1 match the paper's labels. Paper III Proposition 3.3 (`M(5)`), Lemma 2.1 (field invariance) and Lemma 3.2 (`Alt₃` syzygy) match Paper III's numbering |
| Toolchain | `lean/lean-toolchain` is `v4.35.0`, and the Mathlib revision in `lean/lakefile.toml` equals the README's |
| Hygiene | one leak (MUST-1). Apart from it, no filesystem paths, user or host names, internal work vocabulary, or AI model or vendor names. No result is labelled "unconditional" (house style "with no named hypotheses" is used). The generative-AI acknowledgement is present and matches the paper's wording |
