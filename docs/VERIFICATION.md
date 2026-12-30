# Verification

What was checked, on which files, and what these checks do not show.

## How the statements were made

The 126 definitions and the 155 theorems were written first. AI agents that had not written them compared them with the paper clause by clause. The author then approved the exact text, together with the readings listed under [errata and deviations](ERRATA-AND-DEVIATIONS.md). The main proofs were written afterwards, and the statements were not changed. Each proof was reviewed by an agent that had not written it.

The completed library was verified on December 29 and 30, 2026, before this repository was prepared, with Lean 4.37.0 on Linux:

| Check | Result |
|---|---|
| Build in a fresh clone | all 610 modules, no `sorry` |
| `leanchecker` (replay by Lean's kernel) | 610 modules accepted |
| Comparison with the approved text | the 281 definitions and statements are equal |
| `lake comparator --paranoid` | the 155 theorems accepted: statements, axioms, and the proofs by six kernels (Lean in its default and its paranoid mode, lean4lean, nanoda, con-ron, con-leche) |
| Controls | altered statements and definitions, a `sorry`, a missing theorem and a wrong proof were all rejected |

## What was changed for this repository

The declarations and the proofs have the same code. This was changed:

- **Comments.** References to working files were removed, some descriptions were written out, and wrong line numbers were corrected.
- **Files.** The definitions stand in one file, `Definitions.lean`, instead of one file each. The proofs of three small theorems that occur inside definitions stand there too. Nine theorems on correlations stand in two files.
- **One option.** The library is built with `backward.proofsInPublic`. Without it Lean moves a proof written with `by` inside a definition or a statement into an auxiliary theorem whose private name contains the name of the file. Such a definition or statement in `Challenge.lean` would then differ from the one in the library, although the text is the same. The option is set in `lakefile.toml`, and again in each `Challenge.lean`, because the Palomar registry compiles that file without the settings of the project. It changes only where these proofs are stored. The kernel checks them all the same.
- **Additions.** [`wordAt`](../lean/SpinCorrelations/Lib/Chain/Glue.lean#L22) and [`wordVAt_eq`](../lean/SpinCorrelations/Lib/Chain/Glue.lean#L28) already belonged to the library. They are now also in a Challenge, so that every definition is compared.

Therefore the library was built and checked again as a whole.

## Checks of the files in this repository

The following was checked in a fresh clone, on December 30, 2026, with Lean 4.37.0 on Linux.

| Check | Result |
|---|---|
| Build with `lake` | all 483 modules of this repository; the only `sorry`s are the 168 in the Challenge files |
| Comparison with the library verified before | 2,155 of 2,156 theorems have the same statements, and 381 definitions the same terms, after the automatic helper proofs were inserted. In the remaining theorem, `agreeW_exceeds_stretched`, a proof inside the statement is stored differently; Lean checked that the new theorem proves the old statement. The comparison covered the 155 theorems and the 126 definitions |
| Axioms | the 155 theorems and the two additional compared declarations use only `propext`, `Classical.choice` and `Quot.sound` |
| `lake comparator --paranoid` | all five configurations accepted, in its sandbox: statements, definitions, axioms, and the proofs by the six kernels named above |
| `leanchecker` | 478 modules accepted (all except the Challenge files) |

| Configuration | Theorems of the paper | All compared theorems | Definitions |
|---|---|---|---|
| `MainTheorem` | 47 | 48 | 82 |
| `Correlations` | 22 | 25 | 62 |
| `Diagonalization` | 27 | 30 | 90 |
| `LevelSpacing` | 24 | 27 | 72 |
| `MemoryAndVariants` | 35 | 38 | 82 |

Afterwards this page was completed, and `scripts/check-sources.py` was made stricter; it was run again and passes. The notices that called the licenses proposed were removed from `README.md`, `paper/README.md` and the `formalization.yaml` files. No Lean file, no other script and no build file was changed. The result is the first public version, commit `68add9a`.

The preflight of the Palomar registry rejected that version, because the registry compiles the Challenges without `lakefile.toml`, and so without the option described above. The option was therefore added to the five `Challenge.lean`, and `check-sources.py` now requires it. The workflow `build.yml` now accepts two more kinds of linter messages. No file of the library was changed, and no statement or definition. The five Challenges were then compiled, exported and compared in the way of the registry: statements, definitions and axioms agree in all five, and Lean's default kernel accepts the proofs. The other checks in the table were not repeated for this change.

## The files in `SpinCorrelationsComparator`

Each `Challenge.lean` contains the definitions that its theorems need, word for word as in the library and in the same order, and the statements with `sorry` in place of the proofs. It imports only Mathlib. `Solution.lean` only imports the library. So `lake comparator` compares the statements directly with those of the library, under the same names. Together the five files contain all 155 theorems and all 126 definitions. A few theorems occur in more than one file because statements or definitions refer to them.

`scripts/check-sources.py` does not trust any list. It reads the names of the theorems from the text of the library, and requires that each of them occurs in a Challenge with the same statement. It also compares each definition and statement with a hash in [`scripts/approved.json`](../lean/scripts/approved.json). These hashes were computed from the text that the author approved, not from the files of this repository. The script checks text and does not run Lean. It cannot replace the reading of a change.

## What these checks do not show

- **Fidelity.** No program can check that a Lean statement expresses the claim of the paper. `lake comparator` compares the Challenge with the library; if both were changed in the same way, only the recorded hashes would show it. That the approved text says what the paper says rests on the reviews by AI agents and on the approval by the author. There was no review by independent human experts.
- **Completeness of the steps.** That the assertions inside the printed proofs are all stated in the library is the result of reading. Two AI agents read Sections 2 to 5 independently, and each found gaps that the other had not; all were closed. The author did not approve the lemmas one by one.
- **The dependencies.** The proofs use Mathlib and Tau Ceti. The kernels check every declaration of these libraries that the theorems need. `leanchecker` was run on the modules of this project only, and the compiled files of Mathlib and Tau Ceti were reused. Only 11 modules of Tau Ceti were compiled from source while this repository was prepared, 4 of them in the build listed above.
- **Independence of the kernels.** The six kernels read the same exported file. An error in the export could affect all of them.
- **Theorems of other papers.** See [what is not formalized](ERRATA-AND-DEVIATIONS.md#what-is-not-formalized). The proofs assume none of them.
