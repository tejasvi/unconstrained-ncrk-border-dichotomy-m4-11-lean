# Independent delta audit: slice-rank and every-field forms in version 2 of the Paper IV and Paper VI Lean 4 records

This is an adversarial, read-only audit by an auditor who did not write the code. An earlier audit of version 2 of
both records passed with nits (published as `audits/AUDIT_V2_P4P6.md`, with its response). Since then each record has
gained one module with the slice-rank and every-field forms of its main bound. This audit covers only that change:

- the new modules `lean/PaperIV/AnyFieldSR.lean` and `lean/PaperVI/AnyFieldSR.lean`;
- the two added Paper III files `lean/PaperIII/AnyField.lean` and `lean/PaperIII/SliceRank.lean`;
- the changed check modules `lean/PaperIVCheck/AxNoNamedInput.lean` and `lean/PaperVICheck/AxNoNamedInput.lean`, and
  `DEPS.txt`;
- the clean-build logs of the current trees;
- the changed passages of the two draft release descriptions and of the Paper IV `REPORT.md`.

Nothing was built and no Lean tooling was run. Every check below was done by reading the sources, papers and logs,
plus independent Python checks of my own. These computed SHA-256 hashes, parsed `import` lines, `#print axioms` output
and the build logs, replayed the build order against the import graph, and regenerated the build waves.

Papers:

- Paper IV, Theorem 1.2 (2): `main.tex` lines 117–125. The bound `M(r) ≤ H*_12(r)` is at line 123, the slice-rank
  sentence at line 125, and its proof at line 468.
- Paper VI, Theorem 1.2 (3): lines 118–122, with the slice-rank clause at the end of line 122 and its proof at line
  384. `H*_13` is defined at line 126.

The draft release descriptions changed while this audit was running. The versions audited are listed below; line
numbers refer to them.

| Draft | Last modified (UTC, 2026-12-22) | Lines | SHA-256 (prefix) |
|---|---|---|---|
| Paper IV release description | 15:18 | 242 | `aad9b547dcf1bfeb` |
| Paper VI release description | 15:18 | 225 | `878a6137c0d5efe5` |
| Paper IV `REPORT.md` | 14:50 | 363 | `fead50dcd0224d19` |

Compared with the 14:50 versions, which I read first, the 15:18 drafts change only two things, and every other line
is unchanged:

- the "Review" entries (Paper IV line 95; Paper VI lines 114 and 219);
- the Paper IV wave count (line 127).

| Section | Verdict |
|---|---|
| 1. The delta | PASS |
| 2. Statements against the papers | PASS |
| 3. Proofs | PASS |
| 4. Build | PASS |
| 5. Drafts | PASS with nits (7 findings) |
| **Overall** | **PASS with nits** |

No finding affects a Lean statement or proof. All seven findings concern the drafts.

---

## 1. The delta — PASS

The trees audited earlier are identified by the `SOURCES.sha256` files of their clean builds. The local copies of those
trees match them, 137/137 files each.

| | Paper IV | Paper VI |
|---|---|---|
| Files now / before | 140 / 137 | 140 / 137 |
| Byte-identical to the earlier audited tree | 135 | 135 |
| Added | `PaperIII/AnyField.lean`, `PaperIII/SliceRank.lean`, `PaperIV/AnyFieldSR.lean` | `PaperIII/AnyField.lean`, `PaperIII/SliceRank.lean`, `PaperVI/AnyFieldSR.lean` |
| Changed | `PaperIVCheck/AxNoNamedInput.lean`, `DEPS.txt` | `PaperVICheck/AxNoNamedInput.lean`, `DEPS.txt` |
| Removed | none | none |

So every Lean file other than the check module is unchanged, and no version-1 or version-2 statement changed. Neither
tree has symbolic or hard links.

**The two added Paper III files.**

- In both trees they are byte-identical to the files at the same paths in the local copy of the Paper VII Lean
  record, version 2 (`10.5281/zenodo.25511722`):
  - `lean/PaperIII/AnyField.lean`: 412 lines, SHA-256 `8610915405da559e…`;
  - `lean/PaperIII/SliceRank.lean`: 245 lines, SHA-256 `1bbed927e8918ce1…`.
- The same hashes are listed in that record's `SHA256SUMS` and `VERIFICATION.md`. That record includes all 38
  `PaperIII` modules of the Paper III Sections 3–4 Lean record, version 6.
- Every file that a tree shares with that copy of the Paper VII record is identical there: 122 files for Paper IV
  and 136 for Paper VI.

**The check modules.** Each diff against the earlier tree has exactly three parts:

- one import line, `import PaperIV.AnyFieldSR` (resp. `import PaperVI.AnyFieldSR`);
- the docstring, which now names both new modules;
- new `#print axioms` lines:
  - Paper IV: `ncrk_le_H12s_anyField` and `sliceRank_le_H12s`;
  - Paper VI: `ncrk_le_H17s_anyField`, `sliceRank_le_H17s` and `ncrk_le_H13s_anyField`;
  - both: `PaperIII.ncrk_le_ncrk_bc`, `PaperIII.sliceRank_le_ncrk` and `PaperIII.genRank_eq_crk`.

**`DEPS.txt`.** Each tree's file has 139 entries, one per Lean file.

- Each entry lists exactly the local imports of its file, including the `public import` lines of the
  module-system `PaperIII` files.
- The entries are in a topological order.
- Against the earlier file, three entries are new, and the check-module entry gains `AnyFieldSR`. A few unchanged
  entries moved within the file (one in the Paper IV tree, two in the Paper VI tree); the order is still
  topological.

**Included modules.**

- Paper IV: the 47 included modules (31 `PaperIII`, 14 `PaperVI`, 2 `PaperVII`) are exactly the part of the import
  closure of `PaperVII.PaperIIIBase`, `PaperVI.M11Upper`, `PaperVI.Lower` and `PaperIII.SliceRank` that lies in
  these three folders.
- Paper VI:
  - the 31 `PaperIII` modules are exactly the import closure of `PaperIII.FinalForms` and `PaperIII.SliceRank`;
  - the 15 `PaperVII` modules are the `PaperVII` part of the closure of `PaperVII.PaperIIIBase` and
    `PaperVII.SmallRanks`.
- In both trees, every included module is in the import closure of the two new modules of the record, so no
  included file is unused.

No findings.

---

## 2. Statements against the papers — PASS

The new statements:

| Paper | Lean | Check |
|---|---|---|
| IV, Thm 1.2 (2), line 123: `M(r) ≤ H*_12(r)`, with `M(r)` over all fields | `PaperIV.ncrk_le_H12s_anyField (F : Type*) [Field F] {p q : Type} … (L : Submodule F (Matrix p q F)) : ncrk L ≤ H12s (crk (PaperIII.bc (AlgebraicClosure F) L))` | matches, for every field `F` |
| IV, line 125: `T ∈ F^{a×b×c}` with `r := max_{x ∈ F̄^a} rank M(x) ≥ 1` has `SR_F(T) ≤ H*_12(r)` | `PaperIV.sliceRank_le_H12s (F : Type*) [Field F] {a b c : Type} … (T : a → b → c → F) : PaperIII.sliceRank T ≤ H12s (PaperIII.genRank (AlgebraicClosure F) T)` | matches, and holds for every `r` |
| VI, Thm 1.2 (3), line 122: `crk(L) = r ≥ 0` gives `ncrk_F(L) ≤ H*_17(r)` | `PaperVI.ncrk_le_H17s_anyField` (same shape, `H17s`) | matches |
| VI, end of line 122: `SR_F(T) ≤ H*_17(r)` with `r := max_{x ∈ F̄^{n_1}} rank M(x)` | `PaperVI.sliceRank_le_H17s` (same shape, `H17s`) | matches |
| VI, line 126 and the caption of the table at line 402 (over an arbitrary field): `M(r) ≤ H*_13(r)` | `PaperVI.ncrk_le_H13s_anyField` (same shape, `H13s`) | matches |

The four questions of this check:

- **Field of the slice rank.** `PaperIII.sliceRank T` is the least `s` such that `T` is a sum of `s` tensors of the
  form `u ⊗ M` along one of the three modes, with `u` and `M` over `F`. The decomposition is attained
  (`sliceRank_spec`). This is `SR_F(T)`.
- **Closure for `crk`, and the definition of `r`.**
  - `crk` is taken over Mathlib's `AlgebraicClosure F`. `PaperIII.bc K L` is the `K`-span of the image of `L` in
    `Mat(K)`, that is `L ⊗_F K`.
  - `crk (bc F̄ L)` is the largest rank of a matrix in `L_{F̄}`. Both papers take this as `crk(L)`: Paper VI says so
    at line 64, and Paper IV defines it as the rank over `F(x)` (lines 71 and 74), which is the same number. Any
    infinite extension gives the same value, so the choice of algebraic closure does not matter.
  - `PaperIII.genRank K T` is `sSup` over `x : a → K` of the rank of `∑ᵢ xᵢ T_{i,·,·}`. The set is bounded by the
    width, so this is `max_{x ∈ F̄^a} rank M(x)`, with the slices taken along the first index as in both papers.
    `genRank_eq_crk` identifies it with `crk` of the base-changed slice pencil.
  - `ncrk L` is the minimal compression size over `F` itself, that is `ncrk_F(L)`. Since
    `ncrk(L_{F̄}) ≤ ncrk_F(L)` (`PaperIII.ncrk_bc_le`), bounding `ncrk_F(L)` is the stronger form.
- **Range of `r`.** No hypothesis on `r` is made. Paper IV states the slice-rank bound for `r ≥ 1`; the Lean form also
  covers `r = 0`, where `H12s 0 = 0` and `T = 0`. Paper VI allows `r ≥ 0`, as does the Lean form.
- **Universes.**
  - The index types `p q` (resp. `a b c`) are in `Type`; the field `F : Type*` is in any universe. The restriction
    comes from `PaperIII.bc` and Lemma 2.1, which are stated for `{m n : Type}`.
  - The module docstrings state "index types in `Type`" for each new theorem except `ncrk_le_H13s_anyField`, whose
    signature has the same binders. The drafts state it at Paper IV lines 42, 81 and 194 and Paper VI line 50.
  - The statements also take `[DecidableEq]` instances on the index types. `PaperIII.bc` carries them as unused
    section arguments, so they do not change the meaning, and classical instances always exist.

Also checked:

- **Name resolution.** The tree defines `crk` and `ncrk` only in `TensorRanksII` and `PaperIII`. The new modules open
  `TensorRanksII` and not `PaperIII`, so their unqualified `crk` and `ncrk` are the TensorRanksII definitions. The
  `PaperIII` definitions are word-for-word copies of them.
- **Bound functions.** `H12s`, `H17s` and `H13s` are the unchanged version-1 recursions. The earlier audit checked
  them against the papers' definitions and closed forms.
- **Conventions changed by this delta.** The earlier audit listed "slice-rank consequences and finite fields are
  not covered" among the conventions carried over from version 1. That now holds only for the statements outside
  the two new modules. `Mmax` is still a supremum over algebraically closed fields `K : Type`.

No findings.

---

## 3. Proofs — PASS

I re-derived each proof from the Lean text.

1. **The new theorems.**
   - `ncrk_le_H12s_anyField`:
     - `ncrk_le_H12s_final` over `AlgebraicClosure F` gives `ncrk(L_{F̄}) ≤ H12s(crk(L_{F̄}))`. It needs
       `Infinite (AlgebraicClosure F)`, which Mathlib provides.
     - `PaperIII.ncrk_le_ncrk_bc` gives `ncrk_F(L) ≤ ncrk(L_{F̄})`.
     - Two rewrites by `PaperVII.ncrk_eq_paperIII` turn the Paper III `ncrk` on each side into the TensorRanksII
       one, and the two inequalities compose.
   - `sliceRank_le_H12s`:
     - `genRank_eq_crk` and `PaperVII.crk_eq_paperIII` rewrite `r` as `crk((pencil T)_{F̄})`.
     - `PaperIII.sliceRank_le_ncrk` gives `SR_F(T) ≤ ncrk_F(pencil T)`, which is then composed with
       `ncrk_le_H12s_anyField` at `pencil T`.
   - The three Paper VI theorems are the same argument with `ncrk_le_H17s_final` and `ncrk_le_H13s_final`.
   - This is the route of both papers: line 468 of Paper IV cites [Tom26c, Lemma 2.1], and line 384 of Paper VI
     cites [Tom26c, Theorem 1.2 (4) and Lemma 2.1].
2. **Lemma 2.1, descent (`PaperIII.ncrk_le_ncrk_bc`, for algebraic `K/F`).**
   - Take a minimal compression `(U*, Y*)` of `L_K`, with `u = dim U*` and `w = dim Y*`. It exists because
     `(⊤, ⊤)` is a compression.
   - Write `A_l u_i = ∑_k c_{lik} y_k` for bases of `L`, `U*` and `Y*`. Let `K₀` be the field generated over `F` by all
     coordinates of the `u_i` and `y_k` and all `c_{lik}`. It is finite over `F` because `K/F` is algebraic.
   - Over `K₀`, the lifted vectors span `U` with `dim U = u` (linear independence descends along `K₀ ⊆ K`) and `W`
     with `dim W ≤ w`. Every `A ∈ L` maps `U` into `W`.
   - The filtration inequality (`blowup`, with `V = K₀`) gives `e·u + e·ncrk_F(L) ≤ e·dim W + e·n`, where
     `e = [K₀ : F] > 0`.
   - Hence `ncrk_F(L) ≤ w + (n − u) = ncrk(L_K)`.
   - `blowup` itself is an induction on the dimension of the subspace `S ⊆ V` holding the entries. Pick a linear form
     `f` that is nonzero on `S`. Projecting by `f` gives a compression `(π(U), π(W))` of `L` over `F`, which accounts
     for one copy of `n − ncrk(L)`. The kernels `U ∩ ker π` and `W ∩ ker π` carry the induction.
   - This is a form of the filtration argument in Paper III's proof of its Lemma 2.1. The converse
     `PaperIII.ncrk_bc_le` uses the spans of the images of bases of a minimal compression.
3. **`PaperIII.sliceRank_le_ncrk`.**
   - Take a minimal compression `(U, Y)` of the pencil over `F` and a complement `U'` of `U`. Write
     `e_k = α_k + β_k` with `α_k ∈ U` and `β_k ∈ U'`.
   - Then `T_{ijk} = (T_i α_k)_j + (T_i β_k)_j`. Expanding `T_i α_k ∈ Y` in a basis of `Y` gives `dim Y` slices
     along the second mode. Expanding `β_k` in a basis of `U'` gives `dim U' = c − dim U` slices along the third mode.
   - The total is the compression size, and `sliceRank_le_card` closes the proof.
4. **`PaperIII.genRank_eq_crk`.**
   - `bc K (pencil T)` equals the `K`-span of the mapped slices; this is proved by two span inductions.
   - Its elements are exactly the values `∑ᵢ xᵢ (T_i)_K` (`Submodule.mem_span_range_iff_exists_fun`).
   - The two `sSup`s therefore range over the same set of ranks.
5. **Transfers.** `PaperVII.crk_eq_paperIII` and `PaperVII.ncrk_eq_paperIII` are `rfl`. I compared the two pairs of
   definitions: `sSup` of ranks over the space, and `sInf` of `dim Y + (card n − dim U)` over compressions
   `A(U) ⊆ Y`. They are identical, with the same binders and instance arguments. Both lemmas are in the unchanged
   module `lean/PaperVII/PaperIIIBase.lean`.
6. **Forbidden constructs.**
   - The six added or changed Lean files contain no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`,
     `unsafe`, `implemented_by`, `extern` or `opaque`. They also contain no `instance`, `macro`, `elab`,
     `notation`, `#eval` or `private` declaration.
   - Across both trees there is no axiom declaration. The only `set_option` is version 1's
     `linter.unusedSectionVars false` in `lean/MLNC/TightSup.lean`, as the earlier audit noted.

No findings.

---

## 4. Build — PASS

Both new clean-build logs show the following:

| | Paper IV | Paper VI |
|---|---|---|
| Run (UTC, 2026-12-22) | 15:01:02–15:08:37 | 15:08:47–15:17:05 |
| Modules with `rc=0` | 139/139, each compiled once | 139/139, each compiled once |
| Started before an import finished (one-second resolution) | none | none |
| Most modules running at once | 4 | 4 |

- Every compiler command used:
  - Lean `v4.35.0`;
  - `--threads=1`, `-DElab.async=false`, `-DautoImplicit=false` and `-DrelaxedAutoImplicit=false`;
  - a fresh per-build olean directory.

  Every command exited with status 0.
- The added Paper III modules and the new modules compiled with empty output.

**Outputs.** The only non-empty compiler outputs are the four axiom checks. Every line is a `#print axioms` result
inside `[propext, Classical.choice, Quot.sound]`; there is no error, warning or `sorry` line.

| Output | Lines | Breakdown | Against the earlier build |
|---|---|---|---|
| Paper IV `AxNoNamedInput` | 28 | all `[propext, Classical.choice, Quot.sound]` | the earlier 23 lines unchanged, plus the 5 new lines |
| Paper IV `AxPaperIV` | 210 | 190 full set, 15 `[propext, Quot.sound]`, 2 `[propext]`, 1 `[Quot.sound]`, 2 with no axioms | identical |
| Paper VI `AxNoNamedInput` | 36 | all `[propext, Classical.choice, Quot.sound]` | the earlier 30 lines unchanged, plus the 6 new lines |
| Paper VI `AxPaperVI` | 171 | 141 full set, 27 `[propext, Quot.sound]`, 2 `[propext]`, 1 `[Quot.sound]` | identical |

Together, the two check modules of each record print every declaration of its own folder: 217 `PaperIV`
declarations (215 + 2) and 197 `PaperVI` declarations (194 + 3), by my count.

**Sources.**

- `SOURCES.sha256` matches the current tree in both logs, 140/140.
- So does the transfer list kept with each log, which holds the SHA-256 of every file sent to the build machine.
- The `DEPS.txt` copied back from the build machine is identical to the tree's.
- This ties the compiled sources to the audited trees.

As for the earlier audit's D1, the raw logs name the build host, and the `.time` files contain absolute paths of the
build machine. The release copies must again be redacted when they are assembled.

No findings.

---

## 5. Drafts — PASS with nits

### Verified as accurate

- **Module counts.**
  - Paper IV: 139 = 27 `PaperIV` + 10 + 16 + 37 + 31 `PaperIII` + 14 `PaperVI` + 2 `PaperVII` library modules + 2
    check modules.
  - Paper VI: 139 = 18 `PaperVI` + 2 check + 24 + 10 + 37 + 2 + 31 `PaperIII` + 15 `PaperVII`.
- **Included modules.** 47 = 31 + 14 + 2 (Paper IV) and 46 = 31 + 15 (Paper VI), with the import-closure statements
  checked in section 1. "All 89 (resp. 90) Lean files of version 1 are unchanged" still holds.
- **Build and axiom lines.** The build rows say 139/139 with no errors or warnings. The axiom totals are
  238 = 210 + 28 and 207 = 171 + 36, matching section 4.
- **Wave count.** The Paper IV draft (line 127) now says 55 waves.
  - The new module adds one level to the import graph: the longest import chain grows from 40 to 41 modules (Paper
    VI: from 52 to 53).
  - I regenerated the waves greedily: each wave takes the first (at most four) files in `DEPS.txt` order whose
    imports are all in earlier waves.
  - This rule reproduces the earlier `BUILD_ORDER.txt` files exactly (54 and 62 waves).
  - For the current trees it gives 55 and 63 waves, identical wave by wave to the regenerated `BUILD_ORDER.txt` files
    of the new review packages. The Paper VI draft gives no count.
  - In those packages, the SHA-256 tables match the trees (139/139). The lists of included files (47 and 46) match
    both the trees and the copy of the Paper VII record.
- **The new bullets and table entries.**
  - These are Paper IV lines 39–44, 81–83 and 194–196, and Paper VI lines 47–52 and 175–176.
  - They give the right names, `r = crk(L_{F̄})`, `r = max_{x ∈ F̄^a} rank M(x)` (`F̄^{n_1}` for Paper VI) and the
    `Type` restriction.
  - Paper IV adds the note that the paper states the slice-rank bound for `r ≥ 1` and the Lean form holds for every
    `r`.
  - The route they describe matches section 3.
- **Coverage claims.**
  - Paper IV, lines 3–4 and 19: "Theorem 1.2(2), including its slice-rank consequence".
  - Paper VI, lines 3 and 7–9: "including the slice-rank clause of Theorem 1.2(3)", with the every-field forms named
    as the exceptions to "over infinite fields".
  - Both are consistent with section 2 and with the conventions the earlier audit accepted (`Mmax` over
    algebraically closed fields).
- **"Not formalized" lists.**
  - Paper IV correctly drops the slice-rank consequence.
  - Paper VI, line 196, correctly restricts the finite-field exclusion. Line 194 is finding F7.
- **Review entries.** Both now cite this delta audit and a response (Paper IV line 95; Paper VI lines 114 and 219).
  This report is filed under a different name from the cited `audits/AUDIT_V2_P4P6_DELTA.md`. As with the earlier
  audit, ship it under the cited name.
- **`REPORT.md`.** It lists the two new declarations, in a new last section, with docstrings identical to the Lean
  docstrings. Its 217 table rows are exactly the 217 `PaperIV` declarations, and nothing else changed.
- **Wording.** The changed passages use "no named input" and contain none of the words that the wording rules
  exclude. They contain no paths outside the record, no host names and no build-round tags.

### Findings

**F1.** The Paper IV draft lists Lemma 2.1 of Paper III as not formalized, but the record proves it.

- Location: Paper IV draft, "Not formalized", lines 223–225.
- Issue:
  - The item reads "the equality `ncrk_F(L) = ncrk(L_{F̄})` ([Tom26c, Lemma 2.1])". The included module
    `lean/PaperIII/AnyField.lean` proves exactly this equality: `PaperIII.ncrk_bc_eq` gives
    `ncrk_K(L_K) = ncrk_F(L)` for every algebraic extension `K/F`. It is compiled in the build, with empty output.
  - Paper III's Lemma 2.1 (its `main.tex` line 224) reads `PR_F(L) = ncrk_F(L) = ncrk_{F̄}(L)`. What is not
    formalized is its first equality, `PR_F(L) = ncrk_F(L)`, which Paper III cites from [MZ26, Fact 6.1].
  - Paper IV's introduction (line 74) also states invariance under arbitrary, not only algebraic, extensions,
    citing [FR04]. Only the inequality `ncrk_K(L_K) ≤ ncrk_F(L)` (`ncrk_bc_le`) is proved for those.
  - The pre-change draft's wording ("the field-extension invariance of `ncrk`") was accurate when `AnyField.lean`
    was not in the tree.
- Fix: for example, "the equality of `Mmax` with the paper's `M(r)`, and the part `PR_F(L) = ncrk_F(L)` of
  [Tom26c, Lemma 2.1]. The equality `ncrk_F(L) = ncrk(L_{F̄})` is proved in the included module `PaperIII.AnyField`
  (`ncrk_bc_eq`); the bounds over every field use only the inequality `ncrk_F(L) ≤ ncrk(L_{F̄})`
  (`PaperIII.ncrk_le_ncrk_bc`)."

**F2.** The sentence on superseded version-1 docstrings names only `NoNamedInput.lean`. This applies to both drafts
and to `REPORT.md`.

- Location: Paper IV draft lines 48–49; Paper VI draft lines 57–58; `REPORT.md` lines 5–7.
- Issue:
  - Several version-1 docstrings call items not formalized that are now covered, at least in part, by
    `AnyFieldSR.lean` and the included `PaperIII.AnyField`, not by `NoNamedInput.lean`:
    - the slice-rank consequence or corollary, now `sliceRank_le_H12s` (resp. `sliceRank_le_H17s`):
      `lean/PaperIV/H12.lean` line 30, `lean/PaperIV/Rig4Final.lean` line 28, `lean/PaperVI/M11Upper.lean` line 23,
      `lean/PaperVI/Exact1213.lean` line 22, `lean/PaperVI/H17.lean` lines 21–22;
    - finite fields and the transfer by Paper III, Lemma 2.1, now done for the bounds `H*_12`, `H*_13` and `H*_17`:
      `lean/PaperIV/Rig4Final.lean` lines 29–30, `lean/PaperVI/Statements.lean` lines 37–38,
      `lean/PaperVI/M11Upper.lean` line 23, `lean/PaperVI/Exact1213.lean` line 22.
  - `REPORT.md` also calls `NoNamedInput.lean` the "last section". `AnyFieldSR.lean` is now the last section.
- Fix: write "`NoNamedInput.lean` and `AnyFieldSR.lean` supersede them" in both drafts. In `REPORT.md`, write "(the
  last two sections)".

**F3.** The Paper VI table omits the new module from its "File" column.

- Location: Paper VI draft, table rows at lines 175 and 176.
- Issue: the rows for Theorem 1.2(3) and for `H*_13` name `ncrk_le_H17s_anyField`, `sliceRank_le_H17s` and
  `ncrk_le_H13s_anyField`, but their "File" column lists only `NoNamedInput`, `Exact1213` (resp. `H13`, `M11Upper`,
  `NoNamedInput`).
- Fix: add `AnyFieldSR` to both rows.

**F4.** The Paper VI draft's "Headline results" do not list the new forms.

- Location: Paper VI draft, lines 94–102.
- Issue: the Theorem 1.2(3) and `H*_13` bullets mention only the forms over infinite fields. The Paper IV draft adds a
  headline block "Over every field `F` (index types in `Type`), with no named input (new in version 2)" at lines
  81–83.
- Fix: add the same block, with `ncrk_le_H17s_anyField`, `sliceRank_le_H17s` and `ncrk_le_H13s_anyField`.

**F5.** The Axioms rows of the Status tables were only partly updated. This applies to both drafts.

- Location: Paper IV draft line 93; Paper VI draft line 112.
- Issue:
  - Paper IV says "the theorems of the included modules that the new module uses"; there are now two new modules.
  - Paper VI says "the theorems of the included Paper VII modules that it uses". The check module now also prints
    three `PaperIII` theorems, and line 121 of the same draft already says "the included modules that they use".
  - Optional: the `rfl` transfers `PaperVII.crk_eq_paperIII` and `PaperVII.ncrk_eq_paperIII` are used but not
    printed. This is harmless, because `#print axioms` of the new theorems already includes everything they use.
- Fix: write "the new modules use" (Paper IV) and "the included modules that they use" (Paper VI).

**F6.** The "Conventions" paragraphs say the matrix-space results are stated over infinite fields. This applies to
both drafts.

- Location: Paper IV draft lines 146–148; Paper VI draft lines 154–155.
- Issue: the new forms are stated over every field `F`, with `crk` taken of `L_{F̄}` (base change to
  `AlgebraicClosure F`). The Paper VI line also says that the paper "transfers by Paper III Lemma 2.1"; that transfer
  is now formalized for the new forms.
- Fix: add one sentence, for example: "The forms over every field (`AnyFieldSR.lean`) take `r = crk(L_{F̄})` and
  transfer by Paper III, Lemma 2.1 (`PaperIII.ncrk_le_ncrk_bc`)."

**F7.** The Paper VI "Not formalized" list names slice-rank results that the paper does not contain.

- Location: Paper VI draft line 194: "The slice-rank corollaries other than the slice-rank clause of Theorem
  1.2(3)."
- Issue:
  - The paper has no other slice-rank statement. `SR_F` occurs only at line 101, in the clause at line 122 and in
    its proof at line 384, and the paper states no corollary.
  - The item seems to come from `lean/PaperVI/Statements.lean` line 35. That line lists "the slice-rank corollary
    `SR_F(T) ≤ H*_13(r)` (note line 54)", from the author's notes, not from the paper.
- Fix: delete the item, or name it: "the slice-rank form `SR_F(T) ≤ H*_13(r)` of the author's notes, which the
  paper does not state".

### Remarks (no change needed)

- Several bounds over every field are instances of the new theorems:
  - Paper IV: `H12s` at 9 and 10 is 14 and 16, so `M(9) ≤ 14` and `M(10) ≤ 16` follow from
    `ncrk_le_H12s_anyField`.
  - Paper VI: `H17s` at 10, 11, 12, 13, 14, 16 and 17 is 16, 17, 20, 21, 24, 28 and 29, so the upper bounds of
    Theorems 1.1 (2), 1.2 (1) and 1.2 (2) follow from `ncrk_le_H17s_anyField`.

  The drafts may say so. They are not stated as separate theorems, so Paper VI line 196 is accurate as written.
- The "What is new" openings (Paper IV lines 19–21, Paper VI lines 29–31) give the naming rule of
  `NoNamedInput.lean` (`_final`, `_holds`). The new names (`…_anyField`, `sliceRank_le_…`) are introduced in the
  bullets that follow, which is enough.

---

## Overall verdict — PASS with nits

The change is exactly as described.

- One new module per record and the two Paper III files were added; the Paper III files are byte-identical to the
  Paper VII Lean record, version 2.
- Only the check modules and `DEPS.txt` changed, so no version-1 or version-2 statement changed.

The new theorems state Paper IV, Theorem 1.2 (2) and its slice-rank consequence over every field, and Paper VI,
Theorem 1.2 (3) with its slice-rank clause and the bound `H*_13` over every field.

- They are faithful to the papers.
- Slice rank is over `F`, and `r` is the commutative rank over `F̄`.
- Paper IV's restriction `r ≥ 1` is not needed.
- The index types are in `Type`, as stated.

The proofs are sound and follow the papers' own route, through Paper III's Lemma 2.1 and its covering step. Both
clean builds compiled all 139 modules with only the three standard axioms, from the audited sources.

The seven findings are documentation nits in the drafts:

- F1 to F3 correct statements that are inaccurate: Lemma 2.1, superseded docstrings, and the table's file column.
- F4 to F7 are completeness and consistency edits.
