# PaperVI — Lean 4 companion record (version 5)

A Lean 4 / Mathlib formalization of Theorem 1.1, Theorem 1.2(1)–(3) (including the slice-rank clause of Theorem 1.2(3)),
the two inequalities of Lemma 3.1(1), Theorem 1.3(1) in the case `δ = 0`, and the rank data and constant border ranks
of Theorem 1.3(3) of the paper below, all with no named input. Version 1 proved some of these results from
named inputs (the cited base cases and Theorem 1.2(2)); version 2 proves those inputs, from modules of the Paper VII
Lean record included byte-identically (see "What is new in version 2"). Theorem 1.2(2) is proved there by Paper VII's
master step, a different route from this paper's. All statements are over infinite fields, except Theorem 1.3(1)
for `δ = 0`, which is stated over every algebraically closed field (the paper's `F̄`), Theorem 1.3(3), which holds over
every field, the list of Theorem 1.2(1), which is also stated for `M(r)` over every field `F` (version 5), and the bounds `M(r) ≤ H*_17(r)` (with the slice-rank clause) and `M(r) ≤ H*_13(r)`,
which are also stated over every field.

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

## What is new in version 5

Version 4 of this record is Zenodo `10.5281/zenodo.25546504` (concept `10.5281/zenodo.25494293`). Version 5 adds, with
no named input, one module, `lean/PaperVI/EveryField.lean`, with the check module `lean/PaperVICheck/AxEveryField.lean`.
All 144 Lean files of version 4 are unchanged (`lean/lakefile.toml` and `lean/BUILD_ORDER.txt` are replaced).

- **The list of Theorem 1.2(1) over every field** (`MF_values`, lines 103–113). For a field `F : Type`, `MF F r` is the
  paper's `M(r)` over `F` (lines 64, 71–75): the largest `ncrk_F(L)` over matrix spaces `L ⊆ Mat_{m×n}(F)` (index types in
  `Type`) whose commutative rank over `F̄` is `r` (`crk (PaperIII.bc (AlgebraicClosure F) L)`). For every field `F`,
  finite or infinite, `MF F 0, …, MF F 13` are 0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16, 17, 20, 21.
  - The upper bounds are the bounds over every field, `ncrk_F(L) ≤ H*_17(crk(L_{F̄}))` (`ncrk_le_H17s_anyField`).
  - The lower bounds are spaces defined over `F` itself: the three-generator spaces `L_r` of the MLNC record (built over
    every field; `crk = r` over `F̄`, `ncrk = ⌊3r/2⌋`, `wit_dim3`) and `X(2, 5)` (`crk = 6` over `F̄`, `crk_bc_Xsp`;
    `ncrk = 10`), combined as `L_r` (`r ≤ 5`), `X(2, 5) ⊕ L_{r−6}` (`6 ≤ r ≤ 11`), `X(2, 5) ⊕ X(2, 5)` (`r = 12`) and `X(2, 5) ⊕ X(2, 5) ⊕ L₁` (`r = 13`). Their commutative rank over `F̄` comes from the base change of a span and of a direct sum
    (`bc_span`, `bc_dsum`) and `MLNCBridge.crk_span_eq`.
- This removes the list of Theorem 1.2(1) over each finite field from "Not formalized". The remark in "What is new in
  version 3" that the lower bounds over each finite field are not formalized describes version 3.

## What is new in version 4

Version 3 of this record is Zenodo `10.5281/zenodo.25544202` (concept `10.5281/zenodo.25494293`). Version 4 adds, with
no named input, two modules, `lean/PaperVI/BorderPoly.lean` and `lean/PaperVI/BorderDelta0.lean`, with the check module
`lean/PaperVICheck/AxBorderDelta0.lean`. All 141 Lean files of version 3 are unchanged (`lean/lakefile.toml` and
`lean/BUILD_ORDER.txt` are replaced).

- **Theorem 1.3(1) in the case `δ = 0`** (`thm13_1_delta0`, lines 130–141). Let `K` be an algebraically closed field
  (the paper's `F̄`) and `M = (P B; C 0)` a linear matrix in three variables, given by the coefficient matrices `P i`,
  `B i`, `C i` (`i : Fin 3`; at `z ∈ K³` the matrices are `∑ i, z i • P i`, etc.). If `B(z)` has rank `k_R`
  (constant column rank) and `C(z)` has rank `k_Q` (constant row rank) at every `z ≠ 0`, and `crk M ≤ k_Q + k_R`,
  that is `δ = crk M − (k_Q + k_R) = 0`, then `P = B W + A C` for constant matrices `W`, `A`, and
  `ncrk M ≤ k_Q + k_R`. Here `crk M` and `ncrk M` are those of the matrix space spanned by the three coefficient
  matrices of `M`. Empty borders (`k_R = 0` or `k_Q = 0`) are allowed.
- **Proof route.** The paper proves this case with the vanishing `H¹(ℙ², 𝒪(d)) = 0` (lines 428–436; the bound on
  `ncrk` is the compression of line 447). The Lean proof
  uses no sheaf cohomology:
  - `exists_poly_left_inv`: a matrix over `K[X]` that is injective at every point of `K` has a polynomial left
    inverse (its maximal minors have no common root, so they generate the unit ideal of `K[X]`);
  - `pencil_exists`, `pencil_unique`: on a pencil (two variables) with borders of constant full rank, a decomposition
    `P = A C + B W` with constant `A`, `W` exists (a polynomial decomposition on one chart, whose degree is lowered
    using the full rank of the borders at the remaining point) and is unique;
  - `border_delta0`: on the lines `span(e₀ + c e₁, e₂)` the unique decompositions solve a linear system that is
    affine in `c`, so they are polynomial in `c`; their coefficients of positive degree solve the homogeneous system
    on `span(e₁, e₂)` and vanish, so one constant decomposition serves all lines;
  - `ker_sub_range_of_rank_le`: `δ = 0` means `P(z)(ker C(z)) ⊆ im B(z)` at every `z ≠ 0`.
- The case `δ = 1` of Theorem 1.3(1) and Theorem 1.3(2) are not formalized. The docstrings of the unchanged
  `lean/PaperVI/Exact1213.lean` and `lean/PaperVI/Instanton.lean` still call Theorem 1.3(1) not formalized;
  `BorderDelta0.lean` supersedes them for the case `δ = 0`.

## What is new in version 3

Version 2 of this record is Zenodo `10.5281/zenodo.25539235` (concept `10.5281/zenodo.25494293`). Version 3 adds, with no named input, one module,
`lean/PaperVI/BorderTable.lean`, with its check module `lean/PaperVICheck/AxBorderTable.lean`; all 139 Lean files of
version 2 are unchanged.

- **The constant border ranks of Theorem 1.3(3)**: for the `12 × 12` linear matrix `M(t, x, y)` of
  `inst_counterexample`, the border `B` (rows 1–8, columns 9–12; `B = diag(B_0, B_0)`) and the border `C` (rows 9–12,
  columns 1–8; `C = diag(B_0^T, B_0^T)`), with `B_0 = [[t, 0], [x, t], [y, x], [0, y]]`, have rank `4` at every point
  `(t, x, y) ≠ 0`, over every field `K` (`border_rank_B`, `border_rank_C`), in particular at every point of `ℙ²_{F̄}`.
  Inside `border_rank_B`, `B v = 0` forces `v = 0`, by the case analysis on `t`, `x`, `y` behind the paper's
  `2 × 2` minors `t²`, `x²`, `y²` (applied to each copy of `B_0` by the lemma `B0_ker`); and `C = B^T`
  (`borderC_eq`). The docstring of the unchanged `lean/PaperVI/Instanton.lean` still calls the constant-rank property not
  formalized; `BorderTable.lean` supersedes it.
- **The list of Theorem 1.2(1)**: the exact values of `M(0), …, M(13)` are
  0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16, 17, 20, 21, for Paper III's `M(r)` (`Mmax`, a supremum over algebraically
  closed fields `K : Type`), as one theorem (`Mmax_values_0_13_final`). The paper states the list over every field
  `F`; the lower bounds over each finite field are not formalized. The upper bounds are `M(r) ≤ H*_17(r)` (`Mmax_le_H17s_final`); the lower bounds come from
  the three-generator spaces `L_r` (`r ≤ 5`), from `X(2,5) ⊕ L_{r−6}` (`6 ≤ r ≤ 10`) and from the witnesses of
  `M(11) ≥ 17`, `M(12) ≥ 20` and `M(13) ≥ 21`.
- `lean/lakefile.toml` and `lean/BUILD_ORDER.txt` are replaced; both check modules of version 2 are unchanged.

## What version 2 added

Version 1 of this record is Zenodo `10.5281/zenodo.25494294` (concept `10.5281/zenodo.25494293`). Version 2 proves every named input of version 1, over every infinite
field, so that all its results hold with no named input. No statement or proof of version 1 changed: its theorems keep
their named inputs, and the new module `lean/PaperVI/NoNamedInput.lean` proves the inputs and states the results
without them (names ending in `_final` or `_holds`).

- `Base5 K` (`M(5) ≤ 7`, Paper III, Proposition 3.3): `base5_holds`, from `PaperVII.base5`, which transfers the
  Paper III Sections 3–4 Lean record's proof over every infinite field.
- `M(8) ≤ 13` (Paper III, Proposition 3.5): `PaperVII.base8`.
- `M(10) ≤ 16`: `ncrk_le_16_final` (for index types `m n : Type`, as for the named inputs). Adding a `1 × 1` block
  to a space with `crk = 10` gives a space with `crk = 11` and one more in `ncrk` (`crk_dsum`, `ncrk_dsum`), so
  Theorem 1.1(2), `M(11) ≤ 17`, gives `M(10) ≤ 16`.
- **Theorem 1.2(2)**, `M(14) ≤ 24`, `M(16) ≤ 28`, `M(17) ≤ 29`: `thm12_2_final` (for index types `m n : Type`), from
  `PaperVII.ncrk_le_smallBound` (`special_14`, `special_16`, `special_17`), proved in the Paper VII Lean record by
  Paper VII's master step, a different route from this paper's.
- Hence `ncrkLe17_holds`, `core9_holds`, `h13Base'_holds`, `h13Base_holds`, `h17Base'_holds` and `h17Base_holds`, and
  with no named input: Theorem 1.1(2) (`ncrk_le_17_final`, `ncrk_eleven_exact_final`, `Mmax_eleven_eq_final`),
  Theorem 1.2(1) (`ncrk_le_20_final`, `ncrk_le_21_final`, `ncrk_twelve_exact_final`, `ncrk_thirteen_exact_final`,
  `Mmax_twelve_eq_final`, `Mmax_thirteen_eq_final`), the bound `M(r) ≤ H*_13(r)` (`ncrk_le_H13s_final`,
  `Mmax_le_H13s_final`) and Theorem 1.2(3), `M(r) ≤ H*_17(r)` (`ncrk_le_H17s_final`, `Mmax_le_H17s_final`).
- Over every field and for slice rank (`lean/PaperVI/AnyFieldSR.lean`): `ncrk_le_H17s_anyField`, Theorem 1.2(3)
  over every field `F`, `ncrk_F(L) ≤ H*_17(r)` with `r = crk(L_{F̄})`; `sliceRank_le_H17s`, the slice-rank clause of
  Theorem 1.2(3): every order-3 tensor `T` over `F` has `SR_F(T) ≤ H*_17(r)` with `r = max_{x ∈ F̄^{n_1}} rank M(x)`;
  and `ncrk_le_H13s_anyField`. Index types are in `Type`. They follow from the bounds over the algebraically closed
  field `F̄`, Paper III, Lemma 2.1 (`ncrk_F(L) ≤ ncrk(L_{F̄})`) and `SR_F(T) ≤ ncrk_F` of the slice pencil, from the
  included modules `PaperIII.AnyField` and `PaperIII.SliceRank`.
- No named input remains in the results of this paper. Modules included from other records keep their own forms
  with named inputs (in the vendored `PaperIV` modules, `H12Base'`, `H12Base` and the three inputs of Paper IV,
  Theorem 1.3, `PaperIII_Thm13`, `MZ_Lemma52` and `MZ_Schur`); the results of this paper do not use them, and the
  PaperIV Lean record proves those inputs.
- Docstrings of version-1 modules describe version 1; where they call an item not formalized or a named hypothesis
  (for example in `Statements.lean`, `M11Upper.lean` and `Exact1213.lean`), `NoNamedInput.lean` and `AnyFieldSR.lean`
  supersede them.
- The new modules use 46 modules included byte-identically from the Paper VII Lean record, version 2 (Zenodo
  `10.5281/zenodo.25511722`): 31 `PaperIII` modules (from the Paper III Sections 3–4 Lean record that it includes) and
  15 `PaperVII` modules (`PaperIIIBase`, `SmallRanks` and the modules they import). All 90 Lean files of version 1 are
  unchanged, including the check module `lean/PaperVICheck/AxPaperVI.lean` (`lean/lakefile.toml` and
  `lean/BUILD_ORDER.txt` are replaced); the new files are
  `lean/PaperVI/NoNamedInput.lean`, `lean/PaperVI/AnyFieldSR.lean` and the check module
  `lean/PaperVICheck/AxNoNamedInput.lean`, which prints the axioms of the new declarations and of the theorems of the included modules that they use.

## Headline results

**Over every infinite field `K`, with no named input:**
- **Theorem 1.1(1)**, the rank-5 span dichotomy: `span_dichotomy`, `span_dichotomy_unique` and `span_dichotomy_unique_row`.
- **Witnesses for the lower bounds**: `exists_crk11_ncrk17`, `exists_crk12_ncrk20` and `exists_crk13_ncrk21` give
  spaces with `(crk, ncrk) = (11, 17)`, `(12, 20)` and `(13, 21)`. They are the direct sums `X(2,5) ⊕ L₅`,
  `X(2,5)^{⊕2}` and `X(2,5)^{⊕2} ⊕ E₁₁`. Here `X(2,5)` is the exterior space (`crk = 6`, `ncrk = 10`) and `L₅` is the
  three-generator space `(Alt₃ ⊗ I₂) ⊕ E₁₁` (`crk = 5`, `ncrk = 7`) of the MLNC record.
- **Lemma 3.1(1)**, the two inequalities of the universal compression inequality: `univ_comp` and `univ_comp_codim`.

**For Paper III's `M(r)` (`Mmax`, a supremum over algebraically closed fields), with no named input:**
- `seventeen_le_Mmax_eleven : 17 ≤ Mmax 11`, `twenty_le_Mmax_twelve : 20 ≤ Mmax 12` and
  `twentyone_le_Mmax_thirteen : 21 ≤ Mmax 13`, from the witnesses above.
- (New in version 3.) The list of Theorem 1.2(1): `Mmax_values_0_13_final`, `M(0), …, M(13)` =
  0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16, 17, 20, 21.

**Over every field `K`, with no named input:**
- **Theorem 1.3(3)**: `inst_counterexample`. The explicit `12 × 12` space of the paper has `crk = 10` and `ncrk = 12`;
  and (new in version 3) its borders `B` and `C` have rank `4` at every point `(t, x, y) ≠ 0` (`border_rank_B`,
  `border_rank_C`).

**Over every infinite field `K`, with no named input (new in version 2):**
- **Theorem 1.1(2)**: `ncrk_le_17_final` and `ncrk_eleven_exact_final`, so `M(11) = 17`; for Paper III's `M(r)`,
  `Mmax_eleven_eq_final : Mmax 11 = 17`. Version 1's forms with the named input `Base5 K` (`ncrk_le_17`,
  `ncrk_eleven_exact`, `Mmax_eleven_eq`) are kept, and `Base5 K` is proved (`base5_holds`).
- **Theorem 1.2(1)**: `ncrk_le_20_final`, `ncrk_le_21_final`, `ncrk_twelve_exact_final`, `ncrk_thirteen_exact_final`,
  and `Mmax_twelve_eq_final : Mmax 12 = 20`, `Mmax_thirteen_eq_final : Mmax 13 = 21` (version 1's forms with
  `Base5 K` are kept).
- **Theorem 1.2(2)**: `thm12_2_final`: `M(14) ≤ 24`, `M(16) ≤ 28` and `M(17) ≤ 29` (by Paper VII's master step, in the
  included modules of the Paper VII Lean record).

**Over every field `F` (index types in `Type`), with no named input (new in version 2):**
- **Theorem 1.2(3)**: `ncrk_le_H17s_anyField`, `ncrk_F(L) ≤ H*_17(r)` with `r = crk(L_{F̄})`; and its slice-rank clause
  `sliceRank_le_H17s`, `SR_F(T) ≤ H*_17(r)` with `r = max_{x ∈ F̄^{n_1}} rank M(x)`.
- **The bound `H*_13`**: `ncrk_le_H13s_anyField`, `ncrk_F(L) ≤ H*_13(r)` with `r = crk(L_{F̄})`.

**Also:**
- **Theorem 1.2(3)**: the closed form of `H*_17` (`H17s_closed`) and its strict monotonicity, with no named input,
  and `M(r) ≤ H*_17(r)` over every infinite field `K` with no named input (`ncrk_le_H17s_final`; `Mmax_le_H17s_final`
  for Paper III's `M(r)`). Version 1's forms `ncrk_le_H17s'`, `Mmax_le_H17s'` with the named input `H17Base'` are
  kept; `H17Base'` (the cited base cases `M(5) ≤ 7`, `M(8) ≤ 13`, `M(10) ≤ 16` and Theorem 1.2(2)) is proved
  (`h17Base'_holds`).
- **The intermediate bound `H*_13`** (the paragraph after Theorem 1.2): `H13s_closed` and the derived identity
  `H12s_sub_H13s`, and `M(r) ≤ H*_13(r)` over every infinite field `K` with no named input (`ncrk_le_H13s_final`,
  `Mmax_le_H13s_final`); version 1's forms with `H13Base'` are kept, and `H13Base'` is proved (`h13Base'_holds`).

## Status

| | |
|---|---|
| Toolchain | Lean `v4.35.0` (`lean/lean-toolchain`) |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Modules | 146: 22 `lean/PaperVI/*.lean` (namespace `PaperVI`; `NoNamedInput.lean` and `AnyFieldSR.lean` are new in version 2, `BorderTable.lean` in version 3, `BorderPoly.lean` and `BorderDelta0.lean` in version 4, `EveryField.lean` in version 5), 5 check modules (`lean/PaperVICheck/AxPaperVI.lean`, `AxNoNamedInput.lean`, `AxBorderTable.lean`, `AxBorderDelta0.lean` and the new `AxEveryField.lean`), the vendored 24 `PaperIV`, 10 `TensorRanksII`, 37 `MLNC` and 2 `Bridge` modules of version 1, and 31 `PaperIII` and 15 `PaperVII` modules included from the Paper VII Lean record, version 2 |
| Build | clean from-scratch build into an empty olean directory: 146/146 modules compiled, 0 errors, 0 warnings (`build_final/`) |
| Axioms | 296/296 `#print axioms` lines (171 in `AxPaperVI`, 36 in `AxNoNamedInput`, 13 in `AxBorderTable`, which covers every declaration of `BorderTable.lean`, 67 in `AxBorderDelta0`, which covers every declaration of `BorderPoly.lean` and `BorderDelta0.lean`, and 9 in `AxEveryField`, which covers every declaration of `EveryField.lean`) depend only on `[propext, Classical.choice, Quot.sound]` or a subset; they cover every `PaperVI` declaration of version 1 (`AxPaperVI`), and every declaration of `NoNamedInput.lean` and `AnyFieldSR.lean` with the theorems of the included modules that they use (`AxNoNamedInput`) |
| Forbidden constructs | no `sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque` |
| Review | version 1: three development audits (`audits/AUDIT_SUMMARY.md`) and a final audit of the release copy, its response and a delta check of the fixed copy (`audits/AUDIT_P6V1_FINAL_*.md`); version 2: an independent audit of the new module and the documentation changes, with response (`audits/AUDIT_V2_P4P6.md`, `audits/AUDIT_V2_P4P6_RESPONSE.md`), and a delta audit of the slice-rank and every-field forms (`audits/AUDIT_V2_P4P6_DELTA.md`, `audits/AUDIT_V2_P4P6_DELTA_RESPONSE.md`); version 3: an independent audit of the new module and the documentation (`audits/AUDIT_P6V3.md`, `audits/AUDIT_P6V3_RESPONSE.md`); version 4: an independent audit of the two new modules and the documentation (`audits/AUDIT_P6V4.md`, `audits/AUDIT_P6V4_RESPONSE.md`); version 5: an independent audit of the new module, together with the corresponding module of the PaperIV Lean record (`audits/AUDIT_P6V5_P4V4.md`, `audits/AUDIT_P6V5_P4V4_RESPONSE.md`) |

## Contents and provenance

- `lean/PaperVI/` (22 modules, namespace `PaperVI`; `NoNamedInput.lean` and `AnyFieldSR.lean` are new in version 2, `BorderTable.lean` in version 3, `BorderPoly.lean` and `BorderDelta0.lean` in version 4, `EveryField.lean` in version 5): the new formalization.
- `lean/PaperVICheck/AxPaperVI.lean`: prints `#print axioms` for every `PaperVI` declaration of version 1;
  `lean/PaperVICheck/AxNoNamedInput.lean` (version 2) for every declaration of `NoNamedInput.lean` and `AnyFieldSR.lean`
  and the theorems of the included modules that they use; `lean/PaperVICheck/AxBorderTable.lean` (version 3) for every
  declaration of `BorderTable.lean`; `lean/PaperVICheck/AxBorderDelta0.lean` (version 4) for every declaration of
  `BorderPoly.lean` and `BorderDelta0.lean`; `lean/PaperVICheck/AxEveryField.lean` (version 5) for every declaration of
  `EveryField.lean`.
- **Vendored unchanged from the PaperIV Lean 4 companion record version 1** (Zenodo `10.5281/zenodo.25480026`, concept `10.5281/zenodo.25480024`). Each file is byte-identical to the file of the same path in that record:
  - `lean/PaperIV/`: 24 of its 25 modules. The unused module for the forms of Paper IV Theorem 1.3 with no named input is not included.
  - `lean/TensorRanksII/`: its 10 `Ncrk*` modules, which come from the TensorRanksII Lean record version 2, concept `10.5281/zenodo.25467098`.
  - `lean/MLNC/`: its 37 modules from the MLNC Lean record version 2, `10.5281/zenodo.25475235`, concept `10.5281/zenodo.25468399`.
  - `lean/Bridge/Iface.lean` and `lean/Bridge/Mmax.lean`: 2 of its 16 bridge modules.
  - Hashes are listed in `VERIFICATION.md`.
- **Included unchanged from the Paper VII Lean 4 companion record version 2** (Zenodo `10.5281/zenodo.25511722`,
  concept `10.5281/zenodo.25508795`). Each file is byte-identical to the file of the same path in that record:
  - `lean/PaperIII/`: 31 modules of the Paper III Sections 3–4 Lean record that it includes (version 6, Zenodo
    `10.5281/zenodo.25500860`), the import closure of `PaperIII.FinalForms` and `PaperIII.SliceRank`;
  - `lean/PaperVII/`: 15 modules, `PaperIIIBase`, `SmallRanks` and the modules they import (`Adapt`,
    `Laurent`, `LogArith`, `MasterAbs`, `MasterAbs1`, `MasterAux`, `MasterBlk`, `MasterPencil`, `MasterPt`,
    `MasterSchur`, `Statements`, `Step1`, `Step2`).
- **What the new modules use from the vendored code:**
  - `rank4_rigidity`, `dQ_le_three`, `rank2_structure` and the block identities from `PaperIV`/`TensorRanksII`;
  - `MLNC.thm_tight_ranks`, `MLNC.thm_dim3_exact` and `MLNC.lem_field_invariance` from MLNC;
  - `MLNCBridge.crk_span_eq` and `MLNCBridge.ncrk_span_eq` from the bridge.

## Building

The recorded build compiled each file directly with `lean` against a prebuilt Mathlib at the commit above.
- Each file was compiled with one thread (`--threads=1`) and the options `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false`, at most four files at a time.
- Every module was compiled from source, each once all its imports were compiled, at most four at a time; `lean/BUILD_ORDER.txt` lists a dependency order in waves of at most four files. So each module imported only oleans written earlier in the same run, plus the prebuilt Mathlib.
- The recorded build of version 5 started from an empty olean directory.

`lean/lakefile.toml` is provided for convenience (`lake exe cache get && lake build`), but the recorded build did not go through Lake.

## What is formalized

"Named input" means a result taken as an explicit hypothesis (a `Prop`-valued definition) of the theorems that use it. Version 1 had the named inputs `Base5`, `H13Base'` and `H17Base'` (and the derived `Core9`, `NcrkLe17`, `H13Base`, `H17Base`); version 2 proves all of them (`base5_holds`, `core9_holds`, `ncrkLe17_holds`, `h13Base'_holds`, `h13Base_holds`, `h17Base'_holds`, `h17Base_holds`). No named input remains.

**Conventions:**
- **Matrix spaces** use the TensorRanksII definitions: `crk` is the maximum rank over the points of the space, and `ncrk` is the minimal compression size.
  - Over an infinite field `crk` is the generic rank. So the results are stated over every infinite field `K`, where the paper works over `F̄` and transfers by Paper III Lemma 2.1. The forms in `AnyFieldSR.lean` hold over every field `F`, with `r = crk(L_{F̄})`.
  - `Base5 K` is proved over every infinite field (`base5_holds`): the included Paper III Sections 3–4 Lean record proves Paper III, Proposition 3.3 over every infinite field.
- **`d^col` and `d^row`** are `dQ` and `dQrow`.
- **`M(r)`** is `Mmax r` (`PaperIV.Thm13PR`): the supremum over algebraically closed fields `K : Type`.
- **`HasComp Q p q`**: `Q` has a `(p, q)`-compression, with `p = dim Y` and `q = codim U`.

| Paper VI | Lean (namespace `PaperVI`) | Named inputs | File |
|---|---|---|---|
| Theorem 1.1(1), the three alternatives | `span_dichotomy`, `spanDichotomy_holds` | none (infinite `K`) | `Span` |
| Theorem 1.1(1), "in particular" | `span_dichotomy_unique`, `spanDichotomyUnique_holds` | none | `Span` |
| Theorem 1.1(1), transposed | `span_dichotomy_unique_row`, `spanDichotomyUniqueRow_holds` | none | `Span` |
| proof of 1.1(1): shapes of size-7 compressions | `comp_shapes`, `spanShapes_holds` | none | `Span` |
| Theorem 1.1(2), `M(11) ≤ 17` | `ncrk_le_17_final`, `ncrkLe17_holds`; version 1: `ncrk_le_17`, `ncrkLe17_of_base5`, `Mmax_eleven_le` | none (version 1: `Base5`) | `NoNamedInput`, `M11Upper` |
| Theorem 1.1(2), `M(11) ≥ 17` | `exists_crk11_ncrk17`, `seventeen_le_Mmax_eleven` | none | `Lower` |
| Theorem 1.1(2), `M(11) = 17` | `ncrk_eleven_exact_final`, `Mmax_eleven_eq_final`; version 1: `ncrk_eleven_exact`, `Mmax_eleven_eq` | none (version 1: `Base5`) | `NoNamedInput`, `Lower` |
| Theorem 1.2(1), `M(12) ≤ 20`, `M(13) ≤ 21` | `ncrk_le_20_final`, `ncrk_le_21_final`; version 1: `ncrk_le_20_of_base5`, `ncrk_le_21_of_base5` | none (version 1: `Base5`) | `NoNamedInput`, `Core9` |
| Theorem 1.2(1), `M(12) ≥ 20`, `M(13) ≥ 21` | `exists_crk12_ncrk20`, `exists_crk13_ncrk21`, `twenty_le_Mmax_twelve`, `twentyone_le_Mmax_thirteen` | none | `Lower` |
| Theorem 1.2(1), exact values | `ncrk_twelve_exact_final`, `ncrk_thirteen_exact_final`, `Mmax_twelve_eq_final`, `Mmax_thirteen_eq_final`; the list `M(0), …, M(13)` as one theorem: `Mmax_values_0_13_final` (version 3), and over every field `F` for `M(r)` over `F`: `MF_values` (version 5); version 1: `ncrk_twelve_exact`, `ncrk_thirteen_exact`, `Mmax_twelve_eq`, `Mmax_thirteen_eq` | none (version 1: `Base5`) | `NoNamedInput`, `Exact1213`, `BorderTable`, `EveryField` |
| Theorem 1.2(2), `M(14) ≤ 24`, `M(16) ≤ 28`, `M(17) ≤ 29` | `thm12_2_final`, from `PaperVII.ncrk_le_smallBound` (`special_14`, `special_16`, `special_17`), by Paper VII's master step, a different route | none | `NoNamedInput`; included `PaperVII/SmallRanks` |
| Theorem 1.2(3), closed form of `H*_17` | `H17s_closed`, `H17s_strictMono`, `H17s_values_1_25` | none | `H17` |
| Theorem 1.2(3), `M(r) ≤ H*_17(r)` | `ncrk_le_H17s_final`, `Mmax_le_H17s_final`; over every field `ncrk_le_H17s_anyField`; slice-rank clause `sliceRank_le_H17s` (over every field); version 1: `ncrk_le_H17s'`, `Mmax_le_H17s'` | none (version 1: `H17Base'`, proved by `h17Base'_holds`) | `NoNamedInput`, `Exact1213`, `AnyFieldSR` |
| `H*_13` (the paragraph after Theorem 1.2) | `H13s_closed`, `H12s_sub_H13s` (derived identity), `ncrk_le_H13s_final`, `Mmax_le_H13s_final`, `ncrk_le_H13s_anyField` (every field); version 1: `ncrk_le_H13s'`, `Mmax_le_H13s'` | none (version 1: `H13Base'` for the bound, proved by `h13Base'_holds`) | `H13`, `M11Upper`, `NoNamedInput`, `AnyFieldSR` |
| Lemma 3.1(1), the two inequalities (stated for abstract block families; the paper's setting is an instance) | `univ_comp`, `univ_comp_codim` | none | `CompIneq` |
| Lemma 3.1(1), the clause `Δ_Q = 0 ⇒ p = 0` | — | not formalized as a separate statement | |
| Lemma 3.1(2) | — | not formalized (not needed; see "Proof route") | |
| Theorem 1.3(3), `crk = 10`, `ncrk = 12` | `inst_counterexample` | none (every field) | `Instanton` |
| Theorem 1.3(3), constant border ranks `k_R = k_Q = 4` | `border_rank_B`, `border_rank_C` (rank `4` at every `(t, x, y) ≠ 0`) | none (every field) | `BorderTable` |
| Theorem 1.3(1), case `δ = 0`: `P = B W + A C` with constant `W`, `A`, and `ncrk M ≤ k_Q + k_R` | `thm13_1_delta0` (also `border_delta0`, from `P(z)(ker C(z)) ⊆ im B(z)`) | none (every algebraically closed field) | `BorderDelta0`, `BorderPoly` |
| Theorem 1.3(1), case `δ = 1`; Theorem 1.3(2) | — | not formalized | |
| Theorem 1.4 | — | not formalized | |

Named inputs of version 1, all proved in version 2 (`NoNamedInput.lean`): `Base5 K` (`M(5) ≤ 7` over `K`,
`Statements.lean`; `base5_holds`); `H13Base' K` (`M(5)`, `M(8)`, `M(10)`, `M(12) ≤ 21`; `M11Upper.lean`;
`h13Base'_holds`); `H17Base' K` (`M(5)`, `M(8)`, `M(10)`, `M(14)`, `M(16)`, `M(17)`; `Exact1213.lean`;
`h17Base'_holds`). No named input remains.

**Not formalized:**
- Theorem 1.3(1) in the case `δ = 1`, and Theorem 1.3(2).
- Theorem 1.4: `M_{F,4}(11) = 16`.
- The clause `Δ_Q = 0 ⇒ p = 0` of Lemma 3.1(1), as a separate statement.
- The Schur-complement reduction of Lemma 3.1(2). It is not needed: see the proof route below.
- The density remarks.
- Finite fields, for the statements over infinite fields other than those also stated over every field (the bounds `M(r) ≤ H*_17(r)` with the slice-rank clause, `M(r) ≤ H*_13(r)`, and, from version 5, the list of Theorem 1.2(1) for `M(r)` over `F`, `MF_values`).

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

Version 2: the new module and the documentation changes were reviewed by an independent auditor that did not write the code (`audits/AUDIT_V2_P4P6.md`, with the response `audits/AUDIT_V2_P4P6_RESPONSE.md`). The report covers version 2 of this record and of the PaperIV Lean record. A delta audit checked the slice-rank and every-field forms added afterwards (`audits/AUDIT_V2_P4P6_DELTA.md`, with the response `audits/AUDIT_V2_P4P6_DELTA_RESPONSE.md`).

Version 3: the new module `BorderTable.lean` and the documentation changes were reviewed by an independent auditor that did not write the code (`audits/AUDIT_P6V3.md`, with the response `audits/AUDIT_P6V3_RESPONSE.md`).

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the work and
takes full responsibility for its content. The audit reports in `audits/` are independent readings of the Lean
sources against the paper by AI agents that did not write the code.
