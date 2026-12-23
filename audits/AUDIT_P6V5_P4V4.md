# Audit: the values of `M(r)` over every field, Paper VI and Paper IV

**Modules audited:**
- Paper VI record: `lean/PaperVI/EveryField.lean` (219 lines) and its check module `lean/PaperVICheck/AxEveryField.lean` (18 lines).
- Paper IV record: `lean/PaperIV/EveryField.lean` (206 lines) and its check module `lean/PaperIVCheck/AxEveryField.lean` (18 lines).

**Papers:**
- Paper VI, `main.tex` (SHA-256 `cdc5dc58…`, as listed in the paper's `SHA256SUMS`).
  - Line 64 defines `crk(L)` (the largest rank over `L_{F̄}`) and `ncrk(L) := ncrk_{F̄}(L_{F̄}) = ncrk_F(L)`.
  - Line 69: "every value and bound for `M(r)` and `M_{F,4}(r)` stated below holds over every such `F`".
  - Lines 71–75 define `M(r)` over the field `F`, with the formula at line 73.
  - Theorem 1.2 starts at line 103. Part (1) is at lines 106–113: the list sentence is at line 110 and the values at line 112.
- Paper IV, `main.tex` (SHA-256 `043a91b1…`).
  - Line 74 defines `crk(L) := CR(M)` and `ncrk(L) := ncrk_{F̄}(L)`, and notes `ncrk_F(L) = ncrk(L)` over every field.
  - Line 114: "Set `M(r) := max_{crk(L) = r} ncrk(L)` over all fields and matrix formats."
  - Theorem 1.2(2) is at lines 117–125: the values are at lines 117–120, the bound `H*_12` at lines 121–124, and slice rank at line 125.
  - The proof of part (2) is at lines 433–469. Line 434 gives the lower bounds "over every field" and passes to `L_{F̄}`; the upper bounds follow at lines 436–466, and line 468 treats `H*_12`.
- Paper III, `main.tex`, lines 65 and 80. The Paper IV module cites them.

**Method:** read-only. No Lean tooling was run. Small Python tools did the mechanical work:
- computed SHA-256 hashes, declaration lists and dependency lists;
- parsed both clean-build logs;
- recomputed `H*_17`, `H*_12` and the `(crk, ncrk)` values of every witness.

I re-derived by hand every proof listed under (b).

## Verdicts

| Section | Verdict |
|---|---|
| (a) Statements | PASS |
| (b) Proofs | PASS |
| (c) Byte identity | PASS with nits |
| (d) Build | PASS with nits |
| (e) Docstrings | PASS with nits |
| **Overall** | **PASS with nits** |

No finding affects the correctness of `PaperVI.MF_values` or `PaperIV.MF_values`, or their faithfulness to the papers.

## (a) Statements: PASS

**The definition.** `MF F r` is the same in both modules (line 153 of each `EveryField.lean`):

`sSup {s | ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (L : Submodule F (Matrix m n F)), crk (PaperIII.bc (AlgebraicClosure F) L) = r ∧ ncrk L = s}`.

- **Spaces over `F`.** `L` ranges over all `F`-subspaces of `m × n` matrices over `F`, for every pair of finite index types in `Type`. These are the paper's `L ⊆ Mat_{c×b}(F)` over all formats.
- **`crk` over `F̄`.** `PaperIII.bc K L` (`lean/PaperIII/AnyField.lean`, line 39) is the `K`-span of the entrywise images of the members of `L`, i.e. `L ⊗_F K` inside `Mat(K)`. `TensorRanksII.crk` is the largest rank of a member (`lean/TensorRanksII/NcrkDefs.lean`, line 35).
  - So the condition is `crk(L_{F̄}) = r`.
  - This is the paper's `crk(L)`: Paper VI line 64 and Paper III line 80 state that it is the largest rank over `L_{F̄}`. Over the infinite field `F̄`, this equals the generic rank `CR` of Paper IV line 74.
- **`ncrk = ncrk_F`.** `ncrk L` is the minimal compression size `dim Y + codim U` over `F` itself, i.e. `ncrk_F(L)`.
  - Both papers state `ncrk(L) = ncrk_F(L)` (Paper VI line 64, Paper IV line 74), by Paper III Lemma 2.1. That lemma is in both trees as `PaperIII.ncrk_bc_eq`.
  - As in the released records, `ncrk` is defined as the minimal compression size. Its identification with the non-commutative rank over the free skew field (Fortin–Reutenauer) is not formalized. This is a convention of the records, not something new in these modules.
- **`sSup` as a maximum.** `MF_eq` turns a bound for every space plus a witness into an exact value. So each value proved is an attained maximum, not an artefact of the convention `sSup ∅ = 0`.

**The values.** I compared the statements token by token with the papers.
- `PaperVI.MF_values` (line 184) states `MF F r` for `r = 0, …, 13` as `0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16, 17, 20, 21`. This is exactly Paper VI line 112.
- `PaperIV.MF_values` (line 184) states `MF F r` for `r = 0, …, 10` as `0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16`. This is exactly Paper IV line 119.
- Each theorem takes only `(F : Type) [Field F]`. Nothing restricts the characteristic or the size of `F`, so finite and infinite fields are both covered. There is no named input.

**Universes.** Restricting to `F : Type` and to index types in `Type` is acceptable.
- Index types lose nothing. The paper's formats are `Fin c × Fin b`, which lie in `Type`. Every witness is indexed by `Fin` types, and the upper bound covers all index types in `Type`.
- `F : Type` matches how the released records state results over fields: `Mmax` ranges over `K : Type`, and the MLNC record, which supplies the witnesses, is stated for `F : Type`. The released every-field bounds are even universe-polymorphic in `F`, so only the witnesses require `Type`.
- The restriction is mathematically inessential.
  - A space over a field outside `Type` is defined over a countable subfield, which has a copy in `Type`.
  - Under base extension, `ncrk` does not increase (`PaperIII.ncrk_bc_le`, for every extension) and `crk(L_{F̄})` does not change.
  - The witnesses exist over every field.
  - But fields outside `Type` are not covered by the Lean statement, so the release description should keep saying "every field `F : Type`".

**Paper VI.** Lines 69 and 71–75 define `M(r)` for a fixed field `F` and say that every value holds over every such `F`. `MF F r` is this `M(r)`, and `PaperVI.MF_values` is Theorem 1.2(1) as printed.

**Paper IV, the per-field reading.** Line 114 defines `M(r)` as a maximum "over all fields and matrix formats", but Theorem 1.2(2) (line 117) says "Over every field `F`, `M(9) = 14` and `M(10) = 16`". Reading this per field, as `MF F r` does, is justified:
- Under the all-fields definition, "over every field `F`" would add nothing. Read per field, it says that the maximum over spaces over `F` takes the stated value for every `F`.
- The paper reads it per field itself. The abstract (line 61) says the maxima are determined "over every field". Line 411 says `M(9)` and `M(10)` "are then determined …, over every field". The proof (line 434) proves the lower bounds "over every field" with explicit direct sums whose entries are integers, then passes to `L_{F̄}` for the upper bounds; this is a per-field argument.
- The companion Paper VI defines `M(r)` per field (lines 69, 71–75). Its line 76 attributes "exact `M(9) = 14` and `M(10) = 16`" to this paper (its reference [Tom26d], Theorem 1.2) in that setting.
- The per-field form implies the all-fields form. The maximum over all fields is the supremum of the per-field maxima, so it takes the same values. For algebraically closed fields, the released record already states this as `Mmax_values_final`.

So the Lean statement is at least as strong as either reading of line 114.

**Stronger or weaker than the papers.** Neither, beyond the universe convention above.
- `PaperVI.MF_values` contains all of Theorem 1.2(1), including `M(12) = 20` and `M(13) = 21`.
- `PaperIV.MF_values` contains the full tuple of Theorem 1.2(2). The bound `H*_12` and the slice-rank clause of the same part (lines 121–125) are not restated here. The released `ncrk_le_H12s_anyField` and `sliceRank_le_H12s` already state them.

## (b) Proofs: PASS

The two modules share their first seven declarations word for word: `bc_span`, `bc_dsum`, `crk_bc_spanM`, `wit_dim3`, `crk_bc_Xsp`, `MF` and `MF_eq`. `MF_ub` differs only in using `H12s` in place of `H17s`. `MF_values` differs in the range of `r` and in having the two extra witnesses for `r = 12, 13` in Paper VI. I re-derived each proof:

1. **`bc_span`** (lines 40–65): `(span_F S)_K = span_K φ(S)`, where `φ` maps entries by `algebraMap F K`.
   - `⊆`: by induction on membership in `span_F S`. Here `φ` sends `0` to `0` and sums to sums, and `φ(a • x) = algebraMap F K a • φ(x)`, so `φ(span_F S) ⊆ span_K φ(S)`.
   - `⊇`: `φ(S) ⊆ φ(span_F S) ⊆ (span_F S)_K` (`PaperIII.map_mem_bc`).
2. **`bc_dsum`** (lines 68–110): `(L₁ ⊕ L₂)_K = (L₁)_K ⊕ (L₂)_K`, with `⊕` the block-diagonal `PaperVI.dsum`.
   - `⊆`: `φ(diag(A₁, A₂)) = diag(φA₁, φA₂)`, checked block by block.
   - `⊇`: `diag(B₁, B₂) = diag(B₁, 0) + diag(0, B₂)`.
   - The map `B ↦ diag(B, 0)` sends `(L₁)_K = span_K φ(L₁)` into `(L₁ ⊕ L₂)_K`, because `diag(φA, 0) = φ(diag(A, 0))` and `diag(A, 0) ∈ L₁ ⊕ L₂` (`Submodule.map_span`). The second block is the same.
3. **`crk_bc_spanM`** (lines 121–130): for an `ℳ₁`-matrix `M` over `F`, `crk((spanM M)_{F̄}) = CR(M)`.
   - `spanM M` is the `F`-span of the coefficient matrices (`lean/PaperVI/Lower.lean`, line 250).
   - By `bc_span`, its base change is the `F̄`-span of their images. The image of a range is the range of the composite, and `algebraMap F F` is the identity.
   - `MLNCBridge.crk_span_eq` (`lean/Bridge/Mmax.lean`, line 126) for the infinite field `E = F̄` then gives `CR(M)`: the members of the span are the evaluations `M(p)`, `p ∈ F̄^n`, and over an infinite field their largest rank is the generic rank.
4. **`wit_dim3`** (lines 133–140). `MLNC.thm_dim3_exact F r` holds over every field `F` and gives an `ℳ₁`-matrix `M` with at most three generators. It has `CR(M) = r` and `ncrk_{F̄} = ⌊3r/2⌋` on the coefficient matrices (`lean/MLNC/Spec5.lean`, line 17).
   - `MLNC.lem_field_invariance` gives `PR_F(M) = ncrk_F = ncrk_{F̄}` on them (`lean/MLNC/Spec2.lean`, line 23).
   - `ncrk_spanM` (no `Infinite` assumption) gives `ncrk(spanM M) = PR_F(M)`.
   - With item 3, `spanM M` is a space over `F` with `crk(L_{F̄}) = r` and `ncrk_F(L) = ⌊3r/2⌋`. The `let`-bound matrices of the invariance lemma are `coeffMats M` by definition.
5. **`crk_bc_Xsp`** (lines 143–145). `Xsp F` is the span of the coefficient matrices of `M_{2,1} = X(2, 5)`, re-indexed by `Fin`.
   - Item 3 and `commRank_reidxM` give `CR(M_{2,1})`.
   - `MLNC.thm_tight_ranks F 2 1`, over every field, gives `CR = C(4, 2)^1`. `decide` (the kernel's, not `native_decide`) checks `C(4, 2)^1 = 6`.
   - The released `ncrk_Xsp` gives `ncrk = C(5, 2) = 10` over every field.
6. **`MF_eq`** (lines 158–173). Suppose every space with `crk = r` has `ncrk ≤ s`, and some space has `crk = r` and `ncrk = s`. Then `s` is in the set and bounds it from above: `csSup_le` (the set is nonempty) and `le_csSup` (it is bounded above and contains `s`) give `MF F r = s`.
7. **`MF_ub`** (lines 176–180). `classical` supplies the `DecidableEq` instances that `ncrk_le_H17s_anyField` (`lean/PaperVI/AnyFieldSR.lean`, line 29) and `ncrk_le_H12s_anyField` (`lean/PaperIV/AnyFieldSR.lean`, line 29) take. Rewriting `crk(L_{F̄}) = r` then gives `ncrk_F(L) ≤ H*(r)`.
   - Both bounds are released results over every field with no named input. Their derivations belong to the released records and are outside this audit.
   - As the Paper IV release description already notes, its route to `M(10) ≤ 16` differs from the paper's own proof (lines 438–466).
8. **`MF_values`** (lines 184–217 and 184–204). For each `r`, `key` combines `MF_eq` with `MF_ub` and the value `H*(r) = s`:
   - Paper VI: `H17s_values_1_25`, destructured into 13 named parts plus the rest, and `H17s_base.1` for `r = 0`.
   - Paper IV: `H12s_values_0_12`, destructured into 11 named parts plus two discarded ones.

   The witnesses are all defined over `F`. Write `X = X(2, 5)` and let `L_k` be the space of item 4. Then `crk` and `ncrk` are additive on `⊕` (`crk_dsum`, `ncrk_dsum`, valid over every field) and commute with base change (`bc_dsum`). I recomputed the table below independently. I also checked `H*_17` and `H*_12` against the closed forms in the papers (Paper VI line 120, Paper IV line 123) for `0 ≤ r ≤ 200`.

| `r` | witness | `(crk, ncrk)` | `H*_17(r)` | `H*_12(r)` | printed value |
|---|---|---|---|---|---|
| 0–5 | `L_r` | `(r, ⌊3r/2⌋)` = (0,0), (1,1), (2,3), (3,4), (4,6), (5,7) | 0, 1, 3, 4, 6, 7 | 0, 1, 3, 4, 6, 7 | 0, 1, 3, 4, 6, 7 |
| 6–10 | `X ⊕ L_{r−6}` | `(6 + k, 10 + ⌊3k/2⌋)`, `k = r − 6`: (6,10), (7,11), (8,13), (9,14), (10,16) | 10, 11, 13, 14, 16 | 10, 11, 13, 14, 16 | 10, 11, 13, 14, 16 |
| 11 | `X ⊕ L_5` | (11, 17) | 17 | — | 17 (Paper VI) |
| 12 | `X ⊕ X` | (12, 20) | 20 | — | 20 (Paper VI) |
| 13 | `(X ⊕ X) ⊕ L_1` | (13, 21) | 21 | — | 21 (Paper VI) |

Every witness value equals the upper bound, so every value is exact.

**Other checks on the four files.**
- No `sorry`, `admit`, `axiom`, `native_decide` or `set_option` appears, not even in comments. The only decision procedure is the one kernel `decide` in item 5.
- There is no `instance`, `attribute`, `notation`, `macro`, `unsafe`, `opaque` or `#eval`.
- None of the nine declaration names of either module is declared anywhere else in its tree, in any namespace.
- In the Paper IV module, `open TensorRanksII PaperVI` causes no ambiguity: the Paper IV tree contains no `PaperVI.EveryField`.

## (c) Byte identity: PASS with nits

- **Paper VI.** The released version-4 tree `lean/` and the Paper VI source tree share 144 files, all byte-identical by SHA-256. These are all 144 Lean modules of the release. They also match the release's `SHA256SUMS`.
  - The source tree adds only the two new modules and the build file `DEPS.txt`.
  - That `DEPS.txt` is the version-4 build list with exactly two lines appended:
    - `PaperVI/EveryField.lean PaperVI/AnyFieldSR.lean PaperVI/Lower.lean PaperVI/H17.lean`;
    - `PaperVICheck/AxEveryField.lean PaperVI/EveryField.lean`.
  - Without these two lines it is byte-identical to the version-4 build list. That list has the same 144 modules as the released build log.
- **Paper IV.** The released version-3 tree `lean/` and the Paper IV source tree share 142 files, all byte-identical and matching the release's `SHA256SUMS`. These are all 142 Lean modules of the release.
  - `DEPS.txt` is the version-3 build list with exactly two lines appended:
    - `PaperIV/EveryField.lean PaperIV/AnyFieldSR.lean PaperIV/H12.lean PaperVI/Lower.lean`;
    - `PaperIVCheck/AxEveryField.lean PaperIV/EveryField.lean`.
- **Imports.** The added lines match the imports of the new files exactly. In each tree, the whole `DEPS.txt` (146 and 144 entries, one per module) matches every module's imports from the record and is in dependency order.
- Neither tree has symbolic links or files with multiple hard links.

**Finding 1 (nit, packaging).**
- *Location:* both source trees compared with the released `lean/` trees, and both release descriptions.
- *Issue:*
  - Each release has four packaging files that the source tree lacks: `lean/BUILD_ORDER.txt`, `lean/LICENSE`, `lean/lakefile.toml` and `lean/lean-toolchain`. They are missing, not changed.
  - Both release descriptions still list the new results as not formalized:
    - Paper VI: "the lower bounds over each finite field are not formalized", and in its list of items not formalized, "the list of Theorem 1.2(1) over each finite field (the Lean states it for `Mmax`)".
    - Paper IV: the `Mmax` item under "Not formalized".
- *Fix:* when the modules are released:
  - Keep the four files.
  - Add the new modules to `lean/BUILD_ORDER.txt`. For Paper VI, `PaperVI/EveryField.lean` can go in wave 63 and `PaperVICheck/AxEveryField.lean` in wave 64. For Paper IV, `PaperIV/EveryField.lean` can go in wave 55, with `PaperIVCheck/AxEveryField.lean` in a new wave 56.
  - Nothing else needs changing in the build setup. The `lakefile.toml` globs (`PaperVI.+`, `PaperVICheck.+`, `PaperIV.+`, `PaperIVCheck.+`) already cover the new modules, and `lean-toolchain` (`v4.35.0`) matches the build.
  - Update both release descriptions to cite `PaperVI.MF_values` and `PaperIV.MF_values`.

## (d) Build: PASS with nits

- **`RESULTS.txt`.** All 146 modules of the Paper VI build and all 144 of the Paper IV build have `rc=0`, one entry each. Each log ends with its completion markers.
  - The module set of each log equals its `DEPS.txt`.
  - Every timing record shows exit status 0 and the correct source file, compiled by Lean `v4.35.0` with `autoImplicit=false` and `relaxedAutoImplicit=false` (as in the released `lakefile.toml`), single-threaded and without asynchronous elaboration.
  - No module started before all its imports had finished (timestamps have one-second resolution). The two `EveryField` modules started after `AnyFieldSR` finished, and each check module started after its `EveryField` finished.
- **Outputs.**
  - Paper VI: every `.out` file is empty except those of the five check modules `AxBorderDelta0` (67 lines), `AxBorderTable` (13), `AxEveryField` (9), `AxNoNamedInput` (36) and `AxPaperVI` (171).
  - Paper IV: every `.out` file is empty except those of the four check modules `AxEveryField` (9), `AxNoNamedInput` (28), `AxPaperIV` (210) and `AxThm13Ext` (33).
  - In particular, both `EveryField` modules compiled with empty output: no warning and no linter message.
  - In each non-empty output, the line count equals the number of `#print axioms` commands in the check module.
  - Every line of every non-empty output is a `#print axioms` result within `[propext, Classical.choice, Quot.sound]`.
  - The outputs of all 144 (Paper VI) and 142 (Paper IV) unchanged modules are byte-identical to those in the released build logs.
- **The new check modules.** Each prints, in declaration order, all nine declarations of its module and nothing else: the eight theorems and the definition `MF`.
  - `bc_span` depends on `[propext, Quot.sound]`.
  - The other eight, including `MF_values`, depend on `[propext, Classical.choice, Quot.sound]`.
- **`SOURCES.sha256`.** It has 147 entries (Paper VI) and 145 (Paper IV). These are exactly the files of each source tree, and all hashes match. Each log's `DEPS.txt` is identical to its tree's.

**Finding 2 (nit, publication).**
- *Location:* both clean-build logs.
- *Issue:* the logs are not yet in publishable form.
  - The first line of each `RESULTS.txt` names the build machine.
  - The 146 and 144 timing files contain absolute paths on the build machine.
  - Each folder also holds an extra hash list of the transferred build tools.
  - The Mathlib revision is not recorded in the logs.
  - By contrast, the released build logs have the machine name redacted and hold only `.out` files, `RESULTS.txt` and `SOURCES.sha256`.
- *Fix:* sanitize the logs the same way before publishing: redact the machine name, and drop the timing files and the extra list. Record the Mathlib revision in the verification record, as the released records do (commit `56a00585…`).

## (e) Docstrings: PASS with nits

- **Scope.** Both modules say "for every field `F : Type`, finite or infinite" and "for index types in `Type`". This matches the statements.
- **Declaration docstrings.** The docstrings of `bc_span`, `bc_dsum`, `crk_bc_spanM`, `wit_dim3`, `crk_bc_Xsp`, `MF_eq` and `MF_ub` match their statements.
- **Witness lists.** The module docstrings list the witnesses as the code builds them: `L_r` for `r ≤ 5`; `X(2, 5) ⊕ L_{r−6}` for `6 ≤ r ≤ 11` (Paper VI) or `6 ≤ r ≤ 10` (Paper IV); and, in Paper VI, `X(2, 5) ⊕ X(2, 5)` and `X(2, 5) ⊕ X(2, 5) ⊕ L₁`.
- **Paper VI per-field reading.** It is stated correctly, with a quotation from the paper.
- **Problems.** Some line citations are wrong, and the per-field reading in Paper IV is not explained.

**Finding 3 (nit, docstring).**
- *Location:* `lean/PaperVI/EveryField.lean`:
  - line 10 (title);
  - lines 12–15 (module docstring);
  - line 151 (`MF`);
  - line 182 (`MF_values`).
- *Issue:*
  - The docstrings cite "lines 75–78" for the definition of `M(r)`, in the module docstring and again in `MF`. In Paper VI `main.tex`, the definition is the display at lines 71–75, with the formula at line 73. Line 75 only closes the display. Line 76 is the paragraph "Classically, …", line 77 is blank, and line 78 begins the paragraph on open problems.
  - The quotation "every value and bound for `M(r)` … holds over every such `F`" is line 69. The docstring gives it no line, and its placement suggests it falls within the cited ranges.
  - The docstrings cite "line 113" for the list, in the module docstring and in `MF_values`. Line 113 is the closing `\]` of the display. The list sentence is at line 110 and the values are at line 112; part (1) spans lines 106–113.
- *Fix:*
  - Cite "line 64" for `crk` and `ncrk`, "line 69" for the quotation, "lines 71–75" for `M(r)` (in both places) and "lines 110–112" for the list (in both places).
  - Title: "lines 64–75, 106–113".

**Finding 4 (nit, docstring).**
- *Location:* `lean/PaperIV/EveryField.lean`, lines 12–15 (module docstring) and lines 151–152 (`MF`).
- *Issue:*
  - `MF` is described as "`M(r)` over a field `F` (Paper III, lines 65, 80; this paper, line 114)". But line 114 of Paper IV defines `M(r)` "over all fields and matrix formats", and line 65 of Paper III also defines it over all fields.
  - The released record already cites the same lines for the all-fields `Mmax`. `lean/PaperIV/Thm13PR.lean` cites "Paper IV line 114; Paper III lines 65, 80" at lines 15–17, and line 114 again at line 38. As written, the same citation now stands for two different objects.
  - The module docstring says "as in the companion papers, `M(r)` over a field `F` is …". It never says that the paper's own definition is over all fields, so the per-field reading is asserted rather than explained. That reading is justified; see (a).
- *Fix:* say, for example:
  - "Paper IV defines `M(r)` at line 114, as Paper III does at line 65, as a maximum over all fields and matrix formats. Theorem 1.2(2) (line 117) states the values over every field `F`. The proof (line 434) gives the lower bounds over every field and passes to `L_{F̄}` for the upper bounds.
  - `MF F r` is the maximum over spaces over the one field `F`: `crk` over `F̄` as at line 74, and `ncrk_F(L) = ncrk(L)` by Paper III Lemma 2.1 (`PaperIII.ncrk_bc_eq`).
  - Values per field give the same values for the maximum over all fields, which is the supremum of the per-field maxima. For `Mmax` these are `Mmax_values_final`."
  - In `MF`, write "the per-field form of `M(r)`" and point to the module docstring.

**Finding 5 (nit, docstring).**
- *Location:* `lean/PaperIV/EveryField.lean`:
  - line 10 (title, "lines 117–125, 434–436");
  - lines 24–26 (module docstring);
  - line 182 (`MF_values`, "lines 117–125").
- *Issue:*
  - The tuple of values is at lines 117–120. Lines 121–125 are the bound `H*_12` and the slice-rank clause, which this module does not state.
  - Line 434 gives the paper's lower bounds with `X(2, 5) ⊕ Alt₃ ⊕ E₁₁` and `X(2, 5) ⊕ Alt₃^{⊕2}`. Line 436 begins the paper's proof of `M(9) ≤ 14`, which the module does not follow: its upper bounds come from `H*_12`.
  - The module uses `X(2, 5) ⊕ L₃` and `X(2, 5) ⊕ L₄` at `r = 9, 10`. The added summands have the same `(crk, ncrk)` as the paper's, namely `(3, 4)` and `(4, 6)`. But the docstring does not say that these spaces differ from those of line 434, which the title cites.
- *Fix:*
  - Cite "lines 117–120" for the values, in the title and in `MF_values`, and "line 434" for the per-field lower bounds.
  - Add: "at `r = 9, 10` the spaces `X(2, 5) ⊕ L₃` and `X(2, 5) ⊕ L₄` replace `X(2, 5) ⊕ Alt₃ ⊕ E₁₁` and `X(2, 5) ⊕ Alt₃^{⊕2}` of line 434, with the same values; the upper bounds are `H*_12`, not the argument of lines 436–466".

**Finding 6 (nit, optional).**
- *Location:* the module docstrings of `lean/PaperVI/EveryField.lean` (line 13) and `lean/PaperIV/EveryField.lean` (line 15).
- *Issue:* both write `ncrk(L) = ncrk_F(L)`.
  - They do not say that the Lean `ncrk L` is the minimal compression size over `F` itself.
  - They do not say where its equality with the papers' `ncrk(L) := ncrk_{F̄}(L_{F̄})` (Paper VI line 64, Paper IV line 74) is formalized, namely `PaperIII.ncrk_bc_eq` (Paper III Lemma 2.1), which is included in both trees.
- *Fix:* add one clause to each: "`ncrk L` is the minimal compression size over `F`, equal to that of `L_{F̄}` by `PaperIII.ncrk_bc_eq`". Finding 4's suggested text already contains this clause for Paper IV.

## Overall verdict: PASS with nits

- **Statements.** `PaperVI.MF_values` states the list of Theorem 1.2(1) of Paper VI exactly, and `PaperIV.MF_values` the tuple of Theorem 1.2(2) of Paper IV.
  - Both hold for every field `F : Type`, finite or infinite, with `M(r)` over `F`: spaces over `F`, `crk` over `F̄` and `ncrk = ncrk_F`.
  - Neither has a named input.
  - The per-field reading of Paper IV's "over every field `F`" is justified, and it implies the all-fields reading.
- **Proofs.** The proofs are complete.
  - The upper bounds are the released every-field bounds `H*_17` and `H*_12`.
  - The lower bounds are spaces defined over `F` itself, and every witness's arithmetic is right.
- **Byte identity.** The Lean files of both released trees are unchanged, and the two `DEPS.txt` lines added to each tree match the imports.
- **Build.** Both clean builds are valid, and every axiom is within `[propext, Classical.choice, Quot.sound]`.

The six findings are packaging, publication or docstring nits. None of them blocks acceptance. Findings 3 and 4 correct citations that a reader would follow, so they should be fixed before release.
