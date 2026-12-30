# Limited level attraction and eigenstate correlations in random spin chains

**Matthew Rosenzweig**

This repository contains the paper

> *Limited level attraction and eigenstate correlations in random spin chains*, Hexagon 2612.11597, version 1 ([PDF](paper/pdf/2612.11597v1.pdf), [TeX](paper/tex/Spin_Correlations_20261229_1437_MST.tex))

and a complete formalization of it in Lean 4, with [Mathlib](https://github.com/leanprover-community/mathlib4) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti).

## The result

The paper studies chains of $n$ spins $1/2$ in independent random fields, with weak random interactions on all intervals of the chain:

$$H_n=\sum_x h_x Z_x+\sum_I \gamma^{|I|}\,\xi_I W_I ,\qquad \|W_I\|\le 1,\quad 0\lt\gamma\le 1/8 .$$

The numbers $h_x$ and $\xi_I$ are independent and uniform on $[0,1]$. De Roeck, Hannani and Huveneers proved that for small $\gamma$ the correlations in the eigenstates decay at least like a stretched exponential of the distance. They assume what Imbrie called *limited level attraction*: very small distances between energy levels are improbable. The paper constructs explicit interactions $W(\lambda)$, $0\le\lambda\le 1$, for which this assumption fails, and compares two cases.

- **Theorem 1.1.** The spectrum is almost surely simple for each $\lambda$, but levels closer than $e^{-an}$ occur with probability at least $\exp[-15(1+a+|\log\gamma|)(\log n)^2]$ for $n\ge 129$. At $\lambda=0$ the chain nevertheless has a quasi-local diagonalization, and correlations decay exponentially, also for the maximum over all eigenstates. At fixed $\lambda>0$, however small, the correlations of a fixed two-site observable exceed every stretched exponential bound at large distances, also on average over all eigenstates.
- **Proposition 1.2.** At $\lambda>0$ a quasi-local diagonalization has a price: its constant is exponentially large in the expected number of sites that the exceptional random set leaves uncovered.
- **Lemma 2.1 and Proposition 2.2.** The mechanism is a matrix with two nearly degenerate eigenvalues. The proposition gives the exact power law for the probability that they are close.
- **Section 5.** In both cases a local spin keeps a memory of its initial value for all time, and the magnetization that crosses a cut is bounded. Variants agree up to a given length for all $\lambda$, or decay faster than exponentially.

## The formalization

All results of the paper are stated and proved in Lean. No proof is missing, and the only axioms are the three standard ones of Lean (`propext`, `Classical.choice`, `Quot.sound`).

- **155 theorems with 126 definitions.** They contain the numbered results and the further claims that the paper makes in its text, with the printed constants. Their text was compared with the paper by AI agents that had not written it, and approved by the author before the main proofs were written. The statements have not changed since.
- **The steps of the proofs.** The assertions inside the printed proofs, including the intermediate members of the displayed formulas, are separate lemmas of the library. Two AI agents read Sections 2 to 5 independently for gaps; all that they found were closed.
- **No assumed results.** The conclusions of De Roeck, Hannani and Huveneers are proved for $\lambda=0$, not quoted. The proofs use no result from the literature that is not proved in Mathlib, in Tau Ceti or here.

What each theorem says and where it is: [coverage](docs/COVERAGE.md). Which Lean statements belong to a given passage of the paper: [passages](docs/PASSAGES.md). How the Lean text differs from the printed one, and what is not formalized: [errata and deviations](docs/ERRATA-AND-DEVIATIONS.md). What was checked, how, and what the checks do not show: [verification](docs/VERIFICATION.md).

| Directory | Content |
|---|---|
| [`lean/SpinCorrelationsComparator`](lean/SpinCorrelationsComparator) | The statements in files that need only Mathlib. **Start here** to read what is proved. |
| [`lean/SpinCorrelations`](lean/SpinCorrelations) | The library. [`Definitions.lean`](lean/SpinCorrelations/Definitions.lean) has the 126 definitions, `Frozen` the 155 theorems, `Lib` the proofs, `Provider` the link between a theorem and its proof, `Basis` common imports. |
| [`docs`](docs) | The documents named above. |
| [`paper`](paper) | The published paper, unchanged. |

The statements are in five files, each with the definitions it needs. The table counts each of the 155 theorems once; the files also repeat a few of them where another statement needs them.

| File | Content | Theorems | Definitions |
|---|---|---|---|
| [`MainTheorem`](lean/SpinCorrelationsComparator/MainTheorem/Challenge.lean) | Theorem 1.1; the interactions; simple spectrum and small spacings; the failure of limited level attraction; the diagonalization at $\lambda=0$ | 47 | 82 |
| [`Correlations`](lean/SpinCorrelationsComparator/Correlations/Challenge.lean) | decay at $\lambda=0$, the lower bounds at $\lambda>0$, interleaved supports | 22 | 62 |
| [`Diagonalization`](lean/SpinCorrelationsComparator/Diagonalization/Challenge.lean) | the locality estimates at $\lambda=0$ in detail; Proposition 1.2 and its consequences; Remark 4.1 | 27 | 90 |
| [`LevelSpacing`](lean/SpinCorrelationsComparator/LevelSpacing/Challenge.lean) | Lemma 2.1, Proposition 2.2, and remarks of the introduction | 24 | 72 |
| [`MemoryAndVariants`](lean/SpinCorrelationsComparator/MemoryAndVariants/Challenge.lean) | Section 5: spin memory, magnetization transfer, and variants of the interactions | 35 | 82 |

The proofs in `lean/SpinCorrelations/Lib` are ordered by topic:

| Directory | Topic |
|---|---|
| `Matrix` | the matrix with two nearly degenerate eigenvalues (Section 2.1), eigenvalues and traces |
| `Prob` | the small-spacing exponent (Section 2.5), laws and events, the sizes of the bounds |
| `Chain` | words, bridges and effective fields; small spacings and long-distance correlations (Sections 2.2 to 2.4, 4.1, 4.2); memory and transport (Section 5) |
| `Rot` | the diagonalization at $\lambda=0$ and its locality (Section 3); the obstruction (Section 4.3) |

"Lines" in the comments are lines of the [TeX file](paper/tex/Spin_Correlations_20261229_1437_MST.tex). Numbers of theorems and formulas are those of the published PDF.

## Errata and deviations

See the [full list](docs/ERRATA-AND-DEVIATIONS.md).

- No false statement was found in the paper, and no result had to be changed or weakened.
- Where the text leaves a choice open, the reading is stated and explained. For example, limited level attraction is refuted in the exact form of the paper and in the weakened form (I.42) of Borgnia et al. Nothing is claimed about other weakened forms.
- A few proofs take a slightly different route. The assertions on the printed route are then proved as well.
- Theorems of other papers are not formalized here, and nothing depends on them. The paper of Borgnia et al. has [its own Lean development](https://github.com/sonnerm/imbrie). Its definitions were read to compare the meaning of limited level attraction; no code was taken from it.

The paper on Hexagon says that a Lean formalization is being initiated and that no certification is claimed. That was the state when version 1 appeared. This repository contains the completed formalization of that version.

## Building and checking

With [elan](https://github.com/leanprover/elan) installed:

```bash
cd lean
lake exe cache get
lake build SpinCorrelations
```

This downloads Mathlib in compiled form and compiles the needed part of Tau Ceti and the project. The following checks are also in the workflows of this repository.

```bash
python3 scripts/check-sources.py   # a quick check of the text: no sorry; the Challenges repeat the library and the approved statements word for word
lake build SpinCorrelationsComparator
python3 scripts/check-axioms.py    # the axioms of every theorem
scripts/verify-comparator.sh       # lake comparator with all kernels of the toolchain (Linux, needs bubblewrap)
```

`lake comparator` checks that the library proves the statements in `Challenge.lean`, including all definitions behind them, and has the proofs checked by Lean's kernel and by the independent kernels that come with the toolchain. Whether a statement expresses the claim in the paper is a separate question, which only a reader can decide.

## Use of AI

The title page of the paper says that the author directed the work and that OpenAI's Astra-6.3 wrote the paper. The Lean code and the documentation in this repository were written by AI agents in Claude Code (Claude Opus 5.6), also under the author's direction. The statements and the proofs were reviewed by other instances of the same model, which had not written them. The author approved the statements and the definitions before the main proofs were written. This is not a review by independent human experts. The proofs do not rest on trust in these models, since Lean's kernel checks them.

## License

Copyright 2026 Matthew Rosenzweig. The Lean code, the scripts and the documentation are licensed under the [Apache License 2.0](LICENSE). The TeX file and the PDF in [`paper`](paper) are not covered by it. Their license on Hexagon is [HEX NOAI 1.0](https://hexagonmath.org/licenses/nonexclusive-distrib-no-ai-training/1.0/). This license and an additional permission for the Palomar registry are described in [`paper/README.md`](paper/README.md). Neither permits the training of AI models.

The Lean library contains no code from other projects. Some check scripts and workflows follow those of another repository of the author. The project depends on Tau Ceti and Mathlib and on the packages which they use (Batteries, Aesop, Qq, ProofWidgets, Plausible, ImportGraph, LeanSearchClient), all under the Apache License 2.0, and on lean4-cli (MIT). They are downloaded by the build and not contained in this repository.
