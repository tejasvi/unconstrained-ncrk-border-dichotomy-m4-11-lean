# PaperVI — Lean 4 companion record (version 1)

A Lean 4 / Mathlib formalization of Theorem 1.1, Theorem 1.2(1), Theorem 1.2(3), the two inequalities of
Lemma 3.1(1) and the rank data of Theorem 1.3(3) of the paper below. Some of these results are proved from named
hypotheses, listed with each result: Theorem 1.2(3) is proved from cited base cases together with Theorem 1.2(2), which
is not formalized. All statements are over infinite fields, except Theorem 1.3(3), which holds over every field.

> Tejasvi Singh Tomar, *Unconstrained Non-Commutative Rank Maxima Through Rank 13, a Constant-Rank Border
> Dichotomy on ℙ², and Exact M_{F,4}(11) = 16* (2026). Zenodo `10.5281/zenodo.25489400` (concept
> `10.5281/zenodo.25489399`); aiXiv `2612.08214v1`.

Theorem and lemma numbers refer to that paper.

Some docstrings also cite "source note, line N" or "note line N". These point to the author's written theorem
notes from which Sections 2–4 of the paper were drafted. They record provenance only; the table under "What is
formalized" maps every Lean statement to the paper's numbered results.

"[Tom26c]" is Paper III (Zenodo `10.5281/zenodo.25458155`), "[Tom26d]" is Paper IV (`10.5281/zenodo.25468760`) and
"[Tom26e]" is Paper V (`10.5281/zenodo.25482901`).

License: Apache-2.0 (see `LICENSE`).

## Headline results

**Over every infinite field `K`, with no named hypotheses:**
- **Theorem 1.1(1)**, the rank-5 span dichotomy: `span_dichotomy`, `span_dichotomy_unique` and `span_dichotomy_unique_row`.
- **Witnesses for the lower bounds**: `exists_crk11_ncrk17`, `exists_crk12_ncrk20` and `exists_crk13_ncrk21` give
  spaces with `(crk, ncrk) = (11, 17)`, `(12, 20)` and `(13, 21)`. They are the direct sums `X(2,5) ⊕ L₅`,
  `X(2,5)^{⊕2}` and `X(2,5)^{⊕2} ⊕ E₁₁`. Here `X(2,5)` is the exterior space (`crk = 6`, `ncrk = 10`) and `L₅` is the
  three-generator space `(Alt₃ ⊗ I₂) ⊕ E₁₁` (`crk = 5`, `ncrk = 7`) of the MLNC record.
- **Lemma 3.1(1)**, the two inequalities of the universal compression inequality: `univ_comp` and `univ_comp_codim`.

**For Paper III's `M(r)` (`Mmax`, a supremum over algebraically closed fields), with no named hypotheses:**
- `seventeen_le_Mmax_eleven : 17 ≤ Mmax 11`, `twenty_le_Mmax_twelve : 20 ≤ Mmax 12` and
  `twentyone_le_Mmax_thirteen : 21 ≤ Mmax 13`, from the witnesses above.

**Over every field `K`, with no named hypotheses:**
- **Theorem 1.3(3)**: `inst_counterexample`. The explicit `12 × 12` space of the paper has `crk = 10` and `ncrk = 12`.

**Given `M(5) ≤ 7` over `K`** (the named hypothesis `Base5 K`; Paper III, Proposition 3.3):
- **Theorem 1.1(2)**: `ncrk_le_17` and `ncrk_eleven_exact`, so `M(11) = 17`. For Paper III's `M(r)`, given `Base5 K` for every algebraically closed `K : Type`, this is `Mmax_eleven_eq : Mmax 11 = 17`.
- **Theorem 1.2(1)**: `ncrk_le_20_of_base5`, `ncrk_le_21_of_base5`, `ncrk_twelve_exact`, `ncrk_thirteen_exact`, and, given `Base5 K` for every algebraically closed `K : Type`, `Mmax_twelve_eq : Mmax 12 = 20` and `Mmax_thirteen_eq : Mmax 13 = 21`.

**Also:**
- **Theorem 1.2(3)**: the closed form of `H*_17` (`H17s_closed`) and its strict monotonicity, with no hypotheses.
  Also `M(r) ≤ H*_17(r)` over every infinite field `K` (`ncrk_le_H17s'`; `Mmax_le_H17s'` for Paper III's `M(r)`),
  from the named hypothesis `H17Base'`. It consists of the cited base cases `M(5) ≤ 7`, `M(8) ≤ 13` and `M(10) ≤ 16`,
  together with this paper's Theorem 1.2(2): `M(14) ≤ 24`, `M(16) ≤ 28` and `M(17) ≤ 29`, which is not formalized here.
- **The intermediate bound `H*_13`** (the paragraph after Theorem 1.2): `H13s_closed` and the derived identity
  `H12s_sub_H13s`. Also `M(r) ≤ H*_13(r)` over every infinite field `K` (`ncrk_le_H13s'`), from the named hypothesis
  `H13Base'`: `M(5) ≤ 7`, `M(8) ≤ 13`, `M(10) ≤ 16` and `M(12) ≤ 21`. The last of these also follows from the first,
  by `ncrk_le_20_of_base5`.

## Status

| | |
|---|---|
| Toolchain | Lean `v4.35.0` (`lean/lean-toolchain`) |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Modules | 90: 16 `lean/PaperVI/*.lean` (namespace `PaperVI`), 1 check module `lean/PaperVICheck/AxPaperVI.lean`, and the vendored 24 `PaperIV`, 10 `TensorRanksII`, 37 `MLNC` and 2 `Bridge` modules |
| Build | full build from source, every module recompiled in dependency order: 90/90 modules compiled, 0 errors, 0 warnings (`build_final/`) |
| Axioms | 171/171 `#print axioms` lines depend only on `[propext, Classical.choice, Quot.sound]` or a subset; they cover every `PaperVI` declaration |
| Forbidden constructs | no `sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque` |
| Review | three development audits (`audits/AUDIT_SUMMARY.md`) and a final audit of the release copy, its response and a delta check of the fixed copy (`audits/AUDIT_P6V1_FINAL_*.md`) |

## Contents and provenance

- `lean/PaperVI/` (16 modules, namespace `PaperVI`): the new formalization.
- `lean/PaperVICheck/AxPaperVI.lean`: prints `#print axioms` for every `PaperVI` declaration.
- **Vendored unchanged from the PaperIV Lean 4 companion record version 1** (Zenodo `10.5281/zenodo.25480026`, concept `10.5281/zenodo.25480024`). Each file is byte-identical to the file of the same path in that record:
  - `lean/PaperIV/`: 24 of its 25 modules. The unused module for the premise-free forms of Paper IV Theorem 1.3 is not included.
  - `lean/TensorRanksII/`: its 10 `Ncrk*` modules, which come from the TensorRanksII Lean record version 2, concept `10.5281/zenodo.25467098`.
  - `lean/MLNC/`: its 37 modules from the MLNC Lean record version 2, `10.5281/zenodo.25475235`, concept `10.5281/zenodo.25468399`.
  - `lean/Bridge/Iface.lean` and `lean/Bridge/Mmax.lean`: 2 of its 16 bridge modules.
  - Hashes are listed in `VERIFICATION.md`.
- **What the new modules use from the vendored code:**
  - `rank4_rigidity`, `dQ_le_three`, `rank2_structure` and the block identities from `PaperIV`/`TensorRanksII`;
  - `MLNC.thm_tight_ranks`, `MLNC.thm_dim3_exact` and `MLNC.lem_field_invariance` from MLNC;
  - `MLNCBridge.crk_span_eq` and `MLNCBridge.ncrk_span_eq` from the bridge.

## Building

The recorded build compiled each file directly with `lean` against a prebuilt Mathlib at the commit above.
- Each file was compiled with one thread (`--threads=1`) and the options `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false`, at most four files at a time.
- Every module was compiled from source, in the dependency order of `lean/BUILD_ORDER.txt`: waves of at most four files, each depending only on earlier waves. So each module imported only oleans written earlier in the same run, plus the prebuilt Mathlib.
- The final build wrote into the olean directory of an earlier build, overwriting the olean of every module. That earlier build went into an empty olean directory, from sources that differed from these only in comments.

`lean/lakefile.toml` is provided for convenience (`lake exe cache get && lake build`), but the recorded build did not go through Lake.

## What is formalized

"Named hypothesis" means a result not formalized here, taken as an explicit premise (a `Prop`-valued definition) of the theorems that use it. Most are cited results of Papers III and IV. The exception is `H17Base'`, which also contains Theorem 1.2(2) of this paper.

**Conventions:**
- **Matrix spaces** use the TensorRanksII definitions: `crk` is the maximum rank over the points of the space, and `ncrk` is the minimal compression size.
  - Over an infinite field `crk` is the generic rank. So the results are stated over every infinite field `K`, where the paper works over `F̄` and transfers by Paper III Lemma 2.1.
  - For a field that is infinite but not algebraically closed, discharging `Base5 K` from Paper III Proposition 3.3 (stated over `F̄`) also needs that lemma, which is not formalized.
- **`d^col` and `d^row`** are `dQ` and `dQrow`.
- **`M(r)`** is `Mmax r` (`PaperIV.Thm13PR`): the supremum over algebraically closed fields `K : Type`.
- **`HasComp Q p q`**: `Q` has a `(p, q)`-compression, with `p = dim Y` and `q = codim U`.

| Paper VI | Lean (namespace `PaperVI`) | Premises | File |
|---|---|---|---|
| Theorem 1.1(1), the three alternatives | `span_dichotomy`, `spanDichotomy_holds` | none (infinite `K`) | `Span` |
| Theorem 1.1(1), "in particular" | `span_dichotomy_unique`, `spanDichotomyUnique_holds` | none | `Span` |
| Theorem 1.1(1), transposed | `span_dichotomy_unique_row`, `spanDichotomyUniqueRow_holds` | none | `Span` |
| proof of 1.1(1): shapes of size-7 compressions | `comp_shapes`, `spanShapes_holds` | none | `Span` |
| Theorem 1.1(2), `M(11) ≤ 17` | `ncrk_le_17`, `ncrkLe17_of_base5`, `Mmax_eleven_le` | `Base5` | `M11Upper` |
| Theorem 1.1(2), `M(11) ≥ 17` | `exists_crk11_ncrk17`, `seventeen_le_Mmax_eleven` | none | `Lower` |
| Theorem 1.1(2), `M(11) = 17` | `ncrk_eleven_exact`, `Mmax_eleven_eq` | `Base5` | `Lower` |
| Theorem 1.2(1), `M(12) ≤ 20`, `M(13) ≤ 21` | `ncrk_le_20_of_base5`, `ncrk_le_21_of_base5` | `Base5` | `Core9` |
| Theorem 1.2(1), `M(12) ≥ 20`, `M(13) ≥ 21` | `exists_crk12_ncrk20`, `exists_crk13_ncrk21`, `twenty_le_Mmax_twelve`, `twentyone_le_Mmax_thirteen` | none | `Lower` |
| Theorem 1.2(1), exact values | `ncrk_twelve_exact`, `ncrk_thirteen_exact`, `Mmax_twelve_eq`, `Mmax_thirteen_eq` | `Base5` | `Exact1213` |
| Theorem 1.2(2) | — | not formalized | |
| Theorem 1.2(3), closed form of `H*_17` | `H17s_closed`, `H17s_strictMono`, `H17s_values_1_25` | none | `H17` |
| Theorem 1.2(3), `M(r) ≤ H*_17(r)` | `ncrk_le_H17s'`, `Mmax_le_H17s'` | `H17Base'` (cited base cases and Theorem 1.2(2), not formalized) | `Exact1213` |
| `H*_13` (the paragraph after Theorem 1.2) | `H13s_closed`, `H12s_sub_H13s` (derived identity), `ncrk_le_H13s'`, `Mmax_le_H13s'` | `H13Base'` (bound only) | `H13`, `M11Upper` |
| Lemma 3.1(1), the two inequalities (stated for abstract block families; the paper's setting is an instance) | `univ_comp`, `univ_comp_codim` | none | `CompIneq` |
| Lemma 3.1(1), the clause `Δ_Q = 0 ⇒ p = 0` | — | not formalized as a separate statement | |
| Lemma 3.1(2) | — | not formalized (not needed; see "Proof route") | |
| Theorem 1.3(3), `crk = 10`, `ncrk = 12` | `inst_counterexample` | none (every field) | `Instanton` |
| Theorem 1.3(1)–(2); constant border ranks in 1.3(3) | — | not formalized | |
| Theorem 1.4 | — | not formalized | |

Named hypotheses: `Base5 K` (`M(5) ≤ 7` over `K`, `Statements.lean`); `H13Base' K` (`M(5)`, `M(8)`, `M(10)`, `M(12) ≤ 21`;
`M11Upper.lean`); `H17Base' K` (`M(5)`, `M(8)`, `M(10)`, `M(14)`, `M(16)`, `M(17)`; `Exact1213.lean`).

**Not formalized:**
- Theorem 1.2(2): `M(14) ≤ 24`, `M(16) ≤ 28`, `M(17) ≤ 29`.
- Theorem 1.3(1)–(2), and the constant-rank property of the borders in Theorem 1.3(3).
- Theorem 1.4: `M_{F,4}(11) = 16`.
- The base cases `M(5) ≤ 7`, `M(8) ≤ 13`, `M(10) ≤ 16`.
- The clause `Δ_Q = 0 ⇒ p = 0` of Lemma 3.1(1), as a separate statement.
- The Schur-complement reduction of Lemma 3.1(2). It is not needed: see the proof route below.
- The slice-rank corollaries.
- The density remarks.
- Finite fields, for the statements over infinite fields.

**Proof route (differences from the paper):**
- **Theorem 1.1(1):** the hardest subcase uses neither the `Alt₃` normal form nor the `W ∈ GL₃` identity. `rank2_structure` gives a common kernel vector, and a general common-kernel argument finishes it (`gen_caseA`).
- **Theorem 1.1(2):**
  - It uses the residual compression inequality ([Tom26d, Lemma 2.1]; [Tom26e, Lemma 2.1]) in its sharp pointwise form (`residual`).
  - In the case that rests on Paper III Lemma 3.2, the argument goes instead through the rank-1 structure of `R₁`, rank-4 rigidity and `dQ_le_three`.
- **Lower bound `M(11) ≥ 17`:**
  - The witness is `X(2,5) ⊕ L₅`, whose `crk` and `ncrk` are computed directly in the MLNC record (`MLNC.thm_dim3_exact`).
  - The paper uses `X(2,5) ⊕ Alt₃ ⊕ Alt₃ ⊕ E₁₁` in independent variables.
- **Theorem 1.2(1):**
  - After the uniqueness step (`uniq_min`) and the reduction to a `6 + 3`-column core (`Core9`, in `Reduction.lean`), the core is proved without the paper's Schur-complement analysis and without `Alt₃`.
  - For a compression `(W, Z)`, `restr_bound` compresses the restriction `L|_W`. Lemma 3.1(1) bounds `dim X(W) ≤ (dim Z + 1)/2`. Then `M(0..5)` or rank-4 rigidity gives a compression that contradicts minimality (`core9_of_base5`).
- **Theorem 1.3(3):**
  - `crk ≤ 10` uses explicit kernel vectors on two charts.
  - `crk ≥ 10` and `ncrk ≥ 12` use integer inverses of the `10 × 10` minor and of the `24 × 24` blow-up. These are checked by `decide` and `decide +kernel`. Both checks are done by the kernel and add no axioms.
  - The blow-up uses `R_y = [[1, 1], [0, 1]]`, where the paper uses the symmetric `R_y = [[0, 1], [1, 1]]`. Both blow-ups are invertible.
  - `ncrk ≥ 12` also uses an elementary blow-up bound (`rank_blowup_le`).

## Review

The record was reviewed by three independent statement-faithfulness audits of the new modules (summarized in `audits/AUDIT_SUMMARY.md`) and by a final audit of the release copy (`audits/AUDIT_P6V1_FINAL_1.md`, with the response `audits/AUDIT_P6V1_FINAL_1_RESPONSE.md`). A delta check of the fixed copy (`audits/AUDIT_P6V1_FINAL_2.md`) confirmed that every finding was resolved and that the Lean changes were to comments only.

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the work and
takes full responsibility for its content. The audit reports in `audits/` are independent readings of the Lean
sources against the paper by AI agents that did not write the code.
