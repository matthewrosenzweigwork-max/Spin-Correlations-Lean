# Errata and deviations

This page lists where the Lean statements and proofs differ from the printed text, and why. An *erratum* is a printed assertion that is false. A *deviation* is a deliberate difference that is not an error of the source: a reading of text that leaves a choice open, or a different argument for the same statement.

The source is M. Rosenzweig, *Limited level attraction and eigenstate correlations in random spin chains*, Hexagon 2612.11597, version 1. Lines (l.) are those of [its TeX file](../paper/tex/Spin_Correlations_20261229_1437_MST.tex), numbers of theorems and formulas those of the published PDF. DHH stands for De Roeck, Hannani and Huveneers, arXiv:2612.37679v1.

| | Number |
|---|---|
| Errata | 0 |
| Results changed or weakened | 0 |
| Readings made explicit in statements | 28 |
| Differences in proofs | 20 |

No false statement was found in the paper. This is the result of the formal proofs and of the readings by AI agents. It is not a review by independent human experts.

## Readings in the statements

### Setting

1. **Sites (l. 131-142).** The sites are numbered from 0, so the site `x ∈ [1,n]` of the paper has the value `x - 1`. In the statements on `J_x` this value is called `y`.
2. **Eigenbases (l. 207-210, 238-250).** The paper speaks of "an" orthonormal eigenbasis. If the spectrum is degenerate, the maximum and the average depend on it. The theorems hold for every choice of an eigenbasis for each realization, and they also assert that the maximum or the average is measurable up to a null set ([`mainW_cov_decay`](../lean/SpinCorrelations/Frozen/B1/MainW_cov_decay.lean#L17), [`mainW_correlation`](../lean/SpinCorrelations/Frozen/C1/Correlations.lean#L26)).
3. **The sector of zero magnetization (l. 219-220, 253-255).** Its eigenvectors are vectors of the full space that vanish off the configurations of magnetization zero. "The same estimates" are (1.4), (1.5) and (1.6), for even `n`.
4. **Order of the signs (l. 480-485).** The sign vectors are ordered lexicographically with `-1` before `+1`. The paper does not say which sign comes first. The choice enters the operator `V`, but no stated result is known to depend on it ([`signSeq`](../lean/SpinCorrelations/Definitions.lean#L319)).

### Theorem 1.1 and limited level attraction

5. **Limited level attraction (l. 144-155).** The definition [`LLA`](../lean/SpinCorrelations/Definitions.lean#L252) has the bound (1.2) for the chain and for its restrictions to subintervals, as in the paper. It is refuted already for the bound on the full chain alone, which is the stronger statement ([`mainW_not_lla_bound`](../lean/SpinCorrelations/Frozen/A2/MainW_not_lla_bound.lean#L16), [`mainW_not_lla`](../lean/SpinCorrelations/Frozen/A2/MainW_not_lla.lean#L16)).
6. **"At every exponential scale" (l. 67-69, 257-262).** For each `a > 0` and all `C₀`, `ν` with `a ν > log C₀`, the bound fails at `ε = e^{-an}` for all large `n`, also in the sector of zero magnetization ([`mainW_lla_fails_at_scale`](../lean/SpinCorrelations/Frozen/A2/MainW_lla_fails_at_scale.lean#L18)).
7. **Order of the constants in (2) (l. 236-238).** "with `c=1/6`, any `α ∈ (0,1)` and a numerical `C`" can mean that the random set and the unitary may depend on `α`. Both versions are proved: [`main_theorem`](../lean/SpinCorrelations/Frozen/J/Main_theorem.lean#L21), where they do not, and [`main_theorem_printed`](../lean/SpinCorrelations/Frozen/J/Main_theorem_printed.lean#L17), where they may. The numerical constant is `2.001` ([`mainW_quasilocal_diagonalization`](../lean/SpinCorrelations/Frozen/B1/MainW_quasilocal_diagonalization.lean#L18)).
8. **The conclusions of DHH (l. 236-238, 1040-1120).** They are written out as definitions ([`DiagonalStructure`](../lean/SpinCorrelations/Definitions.lean#L598), [`ConjugationLocality`](../lean/SpinCorrelations/Definitions.lean#L577), [`ConjugationLocalityMeasurable`](../lean/SpinCorrelations/Definitions.lean#L584)) and proved at `λ = 0`. The locality bound holds off one null set for all observables together, and the local terms can be chosen measurably for each fixed observable. That one choice serves all observables linearly is not stated.
9. **"On opposite sides of an interval" (l. 238-239).** The interval lies in `[1,n]`, either observable may be on the left, and the observables need not preserve the magnetization ([`OppositeSides`](../lean/SpinCorrelations/Definitions.lean#L664)).
10. **Two close levels in one sector (l. 262-264).** This is stated for every `n ≥ 129`, even or odd, with the probability in (1.4) ([`mainW_small_gap_sector`](../lean/SpinCorrelations/Frozen/A2/MainW_small_gap_sector.lean#L16)).
11. **Stretched exponential bounds (l. 270-277).** The average exceeds `C' exp(-c' r^α)` at all sufficiently large distances, and no constants make such a bound true ([`mainW_exceeds_stretched`](../lean/SpinCorrelations/Frozen/C1/Correlations.lean#L108), [`mainW_not_stretched_clustering`](../lean/SpinCorrelations/Frozen/C1/MainW_not_stretched_clustering.lean#L17)). For the interactions with faster decay, the failure for the average in the sector of zero magnetization follows from [`fastW_correlation`](../lean/SpinCorrelations/Frozen/C3/Correlations.lean#L62) but is not a separate statement.
12. **"A fraction of order `r^{-8}`" (l. 285-287).** This is read as a lower bound, `2^{-21} r^{-8}`. No upper bound for the number of such eigenstates is claimed ([`mainW_resonant_fraction`](../lean/SpinCorrelations/Frozen/C1/Correlations.lean#L82)).
13. **The weakened estimate (l. 769-782).** The paper does not print it. The formula used is (I.42) of D. S. Borgnia et al., arXiv:2612.43760v1, uniform in the small parameter, with the natural logarithm. Its negation is proved ([`mainW_not_quasiPolynomial`](../lean/SpinCorrelations/Frozen/A2/MainW_not_quasiPolynomial.lean#L16)). Nothing is claimed for one fixed value of the parameter, where in fact there is no contradiction with (1.4) ([`single_scale_compatible`](../lean/SpinCorrelations/Frozen/A2/Single_scale_compatible.lean#L16)), or for still weaker forms.

### Proposition 1.2

14. **The events (l. 350-357).** `B_I` is measurable with respect to the disorder inside `I` exactly, not only up to null sets ([`CoverCondition`](../lean/SpinCorrelations/Definitions.lean#L558)).
15. **The hypotheses (l. 361-377).** `U* H_n U` needs to be diagonal only almost surely. The constant `C_n` has values in `[0,∞]`, and neither it nor the local terms are assumed to be measurable. For measurable `C_n` the bound is the printed one. If `C_n` is not measurable up to a null set, Mathlib defines its norm as infinite, and the bound says nothing ([`mainW_obstruction`](../lean/SpinCorrelations/Frozen/C1/MainW_obstruction.lean#L21)).
16. **The error term (l. 371-376).** `O((log n)^{2/α})` means `K (log n)^{2/α}` for all `n ≥ 2`, with one `K` that depends only on `c`, `α`, `γ`, `λ` and `p`. For the faster decay (l. 1823-1834) the error is `K exp((5/α)(log log n)²)` for all `n ≥ 2`, and it is proved that this is `o(n)` ([`fastW_obstruction`](../lean/SpinCorrelations/Frozen/C3/FastW_obstruction.lean#L17), [`fastW_obstruction_error`](../lean/SpinCorrelations/Frozen/C3/FastW_obstruction_error.lean#L14)).
17. **"At least exponentially" (l. 389-394).** The moment of order `p` exceeds `e^{κn}` for each `κ < p c ∣log γ∣ (1-ρ)/2` and large `n` ([`mainW_moments_grow`](../lean/SpinCorrelations/Frozen/C1/MainW_moments_grow.lean#L17)).
18. **"Sufficiently small `c`" (l. 396-407).** The condition is exactly the printed `γ^c ≥ 2^{-1/2}`, with `n ≥ 2` ([`sureCover`](../lean/SpinCorrelations/Frozen/C1/SureCover.lean#L16)).
19. **Bounded constants (l. 1638-1649).** The threshold `n₀` may depend on the constant `A` with which `Q_n` is formed (l. 1596). It does not depend on `C` ([`mainW_bounded_constant`](../lean/SpinCorrelations/Frozen/C1/MainW_bounded_constant.lean#L17)).

### Other statements

20. **Constants in Proposition 2.2 (l. 797-807, 922-925).** They depend only on `m` and the two laws. For a word in the chain the result is applied to the distance between the two central levels, because there `t` is not bounded away from zero; the constants then depend only on `m` and `γ` ([`smallSpacing_exponent`](../lean/SpinCorrelations/Frozen/C2/SmallSpacing_exponent.lean#L17), [`centralSpacing_exponent`](../lean/SpinCorrelations/Frozen/C2/CentralSpacing_exponent.lean#L17)).
21. **Interleaved supports (l. 1197-1199).** "One cannot replace the sum in (3.26) by a function of `dist(S_A,S_B)` tending to zero at infinity" means: no `f` with `f(δ) → 0` satisfies `E max ∣Cov∣ ≤ f(dist)` for all `n` and all contractions with disjoint nonempty supports. It is proved for every `λ ∈ [0,1]` ([`mainW_no_distance_bound`](../lean/SpinCorrelations/Frozen/B2/MainW_no_distance_bound.lean#L19)).
22. **Two diagonal observables (l. 1490-1491).** The eigenvalues and the covariance in `Ω` are proved ([`wordZZ_covariance`](../lean/SpinCorrelations/Frozen/C1/WordZZ_covariance.lean#L16)). A bound like (1.6) for these observables is not printed and not stated.
23. **Memory and transport (l. 1680-1730).** The bounds hold for every realization, every real `γ` and every `λ ∈ [0,1]` ([`mainW_memory`](../lean/SpinCorrelations/Frozen/B2/MainW_memory.lean#L17), [`mainW_cut`](../lean/SpinCorrelations/Frozen/B2/MainW_cut.lean#L16)). "Persists for all time" means one positive constant for all `n`, times, sites and realizations ([`mainW_memory_persists`](../lean/SpinCorrelations/Frozen/B2/MainW_memory_persists.lean#L17)). The net charge transfer is formula (3) of J. K. Jiang, F. M. Surace and O. I. Motrunich, arXiv:2604.18710v2: the change of the charge to the right of the cut ([`maxChargeTransfer`](../lean/SpinCorrelations/Definitions.lean#L719)).
24. **Agreement up to a given length (l. 1744-1750).** For this variant only (1.6) is claimed, since the paper says nothing about its small spacings ([`agreeW_place_eq`](../lean/SpinCorrelations/Frozen/C3/AgreeW_place_eq.lean#L16), [`agreeW_correlation`](../lean/SpinCorrelations/Frozen/C3/Correlations.lean#L24)).
25. **Faster decay (l. 1752-1767, 1821).** For every `C > 4` there is a threshold beyond which (5.7) holds. For spacings it does not depend on `λ`; for correlations it does ([`fastW_small_gap`](../lean/SpinCorrelations/Frozen/C3/FastW_small_gap.lean#L17), [`fastW_correlation`](../lean/SpinCorrelations/Frozen/C3/Correlations.lean#L62)).
26. **"All upper bounds in Section 3 persist" (l. 1836-1842).** These are the conclusions of DHH, (1.5) with its version in the sector of zero magnetization, and (3.26), at `λ = 0` with the same constants ([`fastW_quasilocal_diagonalization_cover`](../lean/SpinCorrelations/Frozen/B1/FastW_quasilocal_diagonalization_cover.lean#L16), [`fastW_cov_decay`](../lean/SpinCorrelations/Frozen/B1/FastW_cov_decay.lean#L16), [`fastW_interleaved_upper`](../lean/SpinCorrelations/Frozen/B2/FastW_interleaved_upper.lean#L16)).
27. **Unbounded range (l. 66-67, 198, 455-457, 1839-1840).** There are arbitrarily long intervals whose interaction acts on all of their sites ([`mainW_unbounded_range`](../lean/SpinCorrelations/Frozen/B2/MainW_unbounded_range.lean#L17), [`fastW_unbounded_range`](../lean/SpinCorrelations/Frozen/B2/FastW_unbounded_range.lean#L17)).
28. **The family (l. 223-229, 362, 1683).** Theorem 1.1 is stated as an existence theorem, as printed, in both versions of point 7. The other results are stated for the explicit family [`mainW`](../lean/SpinCorrelations/Definitions.lean#L425), for its variants, or for more general interactions.

The following clauses are not printed: [`neutralWordSpace_decomposition`](../lean/SpinCorrelations/Frozen/A2/NeutralWordSpace_decomposition.lean#L17) adds that the decomposition is not trivial, [`mainW_memory`](../lean/SpinCorrelations/Frozen/B2/MainW_memory.lean#L17) that the trace is real and the series converges, and the theorems of point 2 that the quantities are measurable.

## Differences in proofs

The statements are not affected. "Also proved" names the lemmas that contain the printed assertion where the formal proof does not use it, or uses it in another form.

| # | Lines | Printed | Lean | Also proved |
|---|---|---|---|---|
| 1 | 118-119 | not argued | the levels are sorted; if all gaps were larger, their sum would exceed the length of the interval | |
| 2 | 152-155 | the restriction to a subinterval has the law of a shorter chain | the same, as an inequality for the outer measure, since the statement does not assume self-adjoint interactions | [`map_hamiltonianOn`](../lean/SpinCorrelations/Frozen/A2/Map_hamiltonianOn.lean#L15) |
| 3 | 652-677 | the terms inside `I` restrict to `K(v,t) + c_I`, and the boundary bonds act as fields | one identity for differences of energies, [`clEnergy_sub`](../lean/SpinCorrelations/Lib/Chain/Energy.lean#L90) | the operator identity: [`clOp_mul_inj_glueWord`](../lean/SpinCorrelations/Lib/Chain/OneWord.lean#L113), [`wordAt_mul_inj_glueWord`](../lean/SpinCorrelations/Lib/Chain/OneWord.lean#L104) |
| 4 | 705-717 | for fixed amplitudes, the discriminant does not vanish at `h_x = M 2^x`, `M` large | the discriminant is a polynomial in all of the disorder and does not vanish at `ξ = 0`, `h_x = 2^x` | [`four_mul_le_abs_energy_sub`](../lean/SpinCorrelations/Lib/Prob/FieldEvent.lean#L36), [`ae_fieldLaw_hasSimpleSpectrum`](../lean/SpinCorrelations/Lib/Prob/SimpleSpectrum.lean#L150) |
| 5 | 725-730, 1323-1329 | the operator `H_rest` is described in words | it is obtained from an existence statement, with self-adjointness and conservation of the magnetization: [`oneWord_split`](../lean/SpinCorrelations/Lib/Chain/OneWord.lean#L194), [`twoWord_split`](../lean/SpinCorrelations/Lib/Chain/TwoSplit.lean#L38) | |
| 6 | 838-847 | simple and multiple eigenvalues are treated apart | one formula for the adjugate at every eigenvalue | [`adjugate_sub_eigenvalue`](../lean/SpinCorrelations/Lib/Matrix/Adjugate.lean#L32) |
| 7 | 970-975 | "these choices can be made measurably" | spectral projections as products of `(A - λ_j)/(λ_i - λ_j)`, then the printed orthogonalization and choice of signs | |
| 8 | 1210-1216, 253-255 | measurability of the maximum and the average is not discussed | almost surely the covariances are those of the spectral projections, which are measurable | |
| 9 | 253-255 | the maximum in the sector of zero magnetization is almost surely at most the full one | the bound (1.5) is proved for every family of unit eigenvectors and applied to the sector | |
| 10 | 1197-1201 | the choice of `m` is not named | `m = d + 8` | |
| 11 | 1229-1237 | trace duality | the decomposition `φ = P₀φ + (1-P₀)φ` is inserted: [`norm_expectation_le`](../lean/SpinCorrelations/Lib/Matrix/CentralCov.lean#L49) | [`expectation_traceNorm`](../lean/SpinCorrelations/Lib/Matrix/TraceNorm.lean#L111) |
| 12 | 1250-1252 | the boundary bonds act by scalars | the scalar comes from an existence statement | |
| 13 | 1278-1322 | dimensions of subspaces with and without a word | the subspaces are spanned by configurations, which are counted | [`rank_word_projection`](../lean/SpinCorrelations/Lib/Chain/WordCount.lean#L130) |
| 14 | 1393-1402 | numbers are inserted at once | `2Tq^D ≤ qu` is a named condition, so that the same proof serves small `λ` | [`bridge_bounds`](../lean/SpinCorrelations/Lib/Matrix/TwoWordEigen.lean#L74) |
| 15 | 1409-1414 | read off from the spectrum | the two components are bounded separately | [`spectrum_gStar`](../lean/SpinCorrelations/Lib/Matrix/Comparison.lean#L134) |
| 16 | 1715-1725 | `M_b` is decomposed on each joint eigenspace of the projections `P_I` | one decomposition on the whole space, into a conserved part and one spin | [`hamiltonian_conserves`](../lean/SpinCorrelations/Lib/Chain/Moves.lean#L116), [`cut_blocks`](../lean/SpinCorrelations/Lib/Chain/CutBlocks.lean#L81) |
| 17 | 1748-1750, 1482-1488, 1752-1842 | "the proof applies", "all other uses are monotone" | the argument is proved once for a general family of words | |
| 18 | 1780-1821 | an unspecified constant, "for large `n`" | explicit constants, for example `C = 4` before the limit | [`fast_ratio_form`](../lean/SpinCorrelations/Lib/Prob/PrintedFast.lean#L104) |
| 19 | 1330, 1823-1834 | `q = 2^{-12} γ⁸` | `q = 1/512` | |
| 20 | 1838-1839 | the sum over `m = j²` | the larger sum over all `m ≥ 8` is used; it gives the same bound | [`fast_estimates`](../lean/SpinCorrelations/Lib/Chain/CutBlocks.lean#L138) |

The proof of [`exists_obstruction_data`](../lean/SpinCorrelations/Frozen/C1/Exists_obstruction_data.lean#L17) does not need the assumption there that the spectrum is almost surely simple. The statement keeps it as approved.

## What is not formalized

- **Theorems of other papers.** The theorem of DHH under limited level attraction, the results of Borgnia et al. (they have [a Lean development of their own](https://github.com/sonnerm/imbrie)), Thunder's criterion, and the literature on random matrices and transport. No proof uses them. What the paper takes from them as a definition or a formula is written out (points 8, 13 and 23).
- **Attributions and comparisons.** That the words belong to a family of codes of Bilotta (l. 580-583), the comparison with the chain of Su, Schrieffer and Heeger (l. 514-519), that the volume bound is a case of Thunder's criterion (l. 853-855), the shift by a scalar in an example of Borgnia et al. (l. 320-323), and that `H_n` has the form used by De Roeck, Giacomin, Huveneers and Prośniak (l. 1735-1742). The properties that the proofs need are proved.
- **The sketch of the proof (l. 411-457).** Its assertions are proved where the paper proves them.
- **Remarks on what is not shown.** That (1.6) gives no information on a typical eigenstate (l. 287-289), that an alternating exterior would suffice for a lower bound on the maximum (l. 1277-1284, a route not taken), and whether the remainder in Proposition 1.2 is optimal (l. 1673-1675, left open).
- **Other models.** Imbrie's original model, and chains of fixed finite range, which the paper announces for a companion paper.
