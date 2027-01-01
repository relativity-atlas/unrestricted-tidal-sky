# Note on the comparison tables (version 0.6.2)

## In plain words

The five comparison tables in this folder compare the Lean statements of the 85 theorems of the first five modules of the package with the claims of the Letter or with informal statements written in the tables.
The package ships eleven Lean modules; five of them (`GSWeyl.LT12` to `GSWeyl.LT16`) have a comparison table, `GSWeyl.LT28` has a list of what its statements say (`FAITHFULNESS-LT28.md`, no comparison with a claim of the Letter), the five added in 0.5.1 have neither. The project from which it is built holds further modules; 56 of their statements are placeholders (the challenge half of a pair of a challenge statement and its proved twin), and those modules are not shipped, so no unproved statement (`sorryAx`) occurs in the package: the axiom check of this folder reports 207 theorems, all within the three standard axioms. A separate check of the project shows that every one of the 56 placeholders has a proved twin with an identical elaborated statement; its record is cited below by hash. Three things in this folder need a reader's attention: the 56 placeholders are not a gap of the package, the table of `GSWeyl.LT14` was written by the author of the package without a second reader, and the six modules added in 0.5.1 and 0.6 have no comparison table. `FAITHFULNESS-LT12.md` is the table of version 0.5.1, whose line references were regenerated there.

## What the tables cover

| table | module | theorems | source of the table |
|---|---|---|---|
| `FAITHFULNESS-LT12.md` | `GSWeyl.LT12` | 17 | version 0.4 with the 34 line references regenerated in 0.5.1 |
| `FAITHFULNESS-LT13.md` | `GSWeyl.LT13` and its manifold addendum | 16 + 2 | byte copy of version 0.4 |
| `FAITHFULNESS-LT14.md` | `GSWeyl.LT14` | 14 | new in version 0.5, unchanged |
| `FAITHFULNESS-LT15.md` | `GSWeyl.LT15` | 14 | byte copy of version 0.4 |
| `FAITHFULNESS-LT16.md` | `GSWeyl.LT16` | 22 | byte copy of version 0.4 |
| `FAITHFULNESS-LT28.md` | `GSWeyl.LT28` | 12 | new in version 0.6: a list of what the statements say, from the module's own documentation; no comparison with a claim of the Letter |
| none | `GSWeyl.LT22`, `GSWeyl.LT24`, `GSWeyl.LT25`, `GSWeyl.LT26`, `GSWeyl.LT27` | 3 + 74 + 4 + 24 + 5 | no table in this version |

## The 56 placeholder statements and their twins

- Where they are: in six modules of the project that are not in this package. Per module the record counts 23, 10, 8, 7, 4 and 4 placeholders.
- How version 0.4 and this version exclude them: at the level of modules. No module that holds a placeholder is shipped; the package holds only the modules listed in `README.md`, and `check_axioms.sh` reports no `sorryAx`. For the six modules added in 0.5.1 and 0.6 a scan of this version (every Lean file of the package, comments excluded) finds no `sorry` token and no placeholder declaration, and the axiom check reports no `sorryAx`; the figure 56 is counted in the project record only.
- The twin check: for each of the 56 placeholders a declaration with the identical elaborated statement exists and is proved from the standard axioms only. Result recorded in the file `lt19_twins.json` (sha256 `81cb8f54cd0e476d4593d38bea5d5b0d60bd85775aa4a11aebfb67da3d434886`): 56 paired, 0 without a twin, 0 with a different statement, 0 with a non-standard axiom. The file is a record of the project; it is not part of this package.

## The public build route

The route that a reader without the project's build tree follows (clone, `lake exe cache get`, then one `lake build` per entry point in chunks) was measured on the project as a whole and is recorded in the file `lt18_rec_public_route_total.json` (sha256 `0a08c51f5db8b52fb57f8af4e7e216280426423f908186313bb554953647bf8a`): cache download 135 s, then four chunks of 98 s, 213 s, 216 s and 4 s, 666 s in total on a 28-core machine, for the project of 37 modules. The numbers for this package alone are in `BUILD.md`. The record is a record of the project; it is not part of this package.

## Line references in `FAITHFULNESS-LT12.md`

`FAITHFULNESS-LT12.md` is the table of version 0.4. In version 0.5 its 34 references of the form `Statements.lean:N` and `Proofs.lean:N` (17 theorems, two references each) were stale, because the comment lines of the three `GSWeyl.LT12` files had changed. In version 0.5.1 the 34 references are regenerated against the files of this package: the `Statements.lean` reference is the line of the definition of `X_statement`, the `Proofs.lean` reference is the line of `theorem X`; nothing else in the table changed. The check of the regeneration found each of the 34 new references pointing at its declaration, and each old reference one line before the new one (34 of 34). The references of `FAITHFULNESS-LT13.md` and `FAITHFULNESS-LT15.md` were not changed; in this version only the references of `FAITHFULNESS-LT15.md` that the check recognises (28 of them) were re-checked against the files, and all point at their declarations. The tables still cite sections of the Supplemental Material by the numbers of an earlier draft (for example "Supplemental Material, Sec. 2"); these citations were not checked against draft 0.63 or draft 0.65. Drafts 0.63 and 0.65 have the same section numbering; in both, every section from the second on is one higher than in draft 0.59, because a section "Small identities used in the Letter" was inserted as Sec. 2. The section map of the dictionary generator (`lpp6_dictionary_generator.json`: 3 -> 4, 4 -> 5, 10 -> 11, 11 -> 12) is that shift from draft 0.59 to draft 0.65. This version pins draft 0.65 for `DICTIONARY.md`, whose locators that generator mapped. The columns `Statement / proof` of `DICTIONARY.md` are generated from the files of this package and are correct.

## The table of `GSWeyl.LT14`

`FAITHFULNESS-LT14.md` compares each Lean statement with an informal statement written in the table itself; the Letter states none of the 14 theorems as a numbered statement. The informal statements and the verdicts (9 SAME, 3 LEAN-WEAKER, 2 instances) are the author's and have not been checked by a second reader.
