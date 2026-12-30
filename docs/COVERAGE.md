# Coverage

This page lists the 155 theorems and the 126 definitions with their place in the paper and an account of what they say. The [table of passages](PASSAGES.md) goes the other way: from each passage of the paper to the Lean statements.

- **Lines** are those of [the TeX file](../paper/tex/Spin_Correlations_20261229_1437_MST.tex). Numbers of theorems and formulas are those of the published PDF.
- The accounts are the descriptions in the Lean files. The exact statements are in the linked files, and with all definitions in the files `Challenge.lean`.
- Readings of the text and differences in the proofs are listed under [errata and deviations](ERRATA-AND-DEVIATIONS.md).

Notation: `Z_x` is the Pauli matrix at the site `x`; the site `x ∈ [1,n]` has the value `x - 1` in Lean; `g_n` is the minimum spacing; `γ` is the strength of the interaction and `λ` the parameter of the family; `k_m = 4m + 10` is the length of a word, `D = 2^{m-1}`; `𝓡` is the random set; LLA is limited level attraction. DHH is the paper of De Roeck, Hannani and Huveneers (arXiv:2612.37679v1), BFG that of Borgnia et al. (arXiv:2612.43760v1). "Main family" means the interactions `W(λ)` of Theorem 1.1, "fast family" those of Section 5.2 with faster decay. Vertical bars in formulas are written `∣`.

## Theorem 1.1 and the failure of limited level attraction

47 theorems, in [`SpinCorrelationsComparator/MainTheorem`](../lean/SpinCorrelationsComparator/MainTheorem/Challenge.lean).

### Theorem 1.1

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Theorem 1.1 | 222-255 | [`main_theorem`](../lean/SpinCorrelations/Frozen/J/Main_theorem.lean#L21) | Theorem 1.1, all assertions in one statement: one family `W(λ)`, chosen before `n` and `γ`, with the listed properties; (1) almost sure simplicity and (1.4) with `C = 15`; (2) at `λ = 0` the conclusions of DHH Theorem 1 with `c = 1/6` and a numerical `C`, and (1.5) with `C = 1`, `c = 1/6`; (3) (1.6) with `C = 27`; and the bounds on spacings and correlations in the sector of zero magnetization for `n` even. In (2) the random set and the unitary are chosen before `α`, which is stronger than `main_theorem_printed`. In (3), `y = x - 1`. |

### Spin chain, disorder, eigenbases

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 1 | 131-142 | [`hamiltonian_isHermitian`](../lean/SpinCorrelations/Frozen/A1/Hamiltonian_isHermitian.lean#L15) | `H_n` is self-adjoint for every realization of the disorder. |
| Section 1 | 140-141 | [`map_field`](../lean/SpinCorrelations/Frozen/A1/Map_field.lean#L15) | Each `h_x` is uniform on `[0,1]`. |
| Section 1 | 140-141 | [`map_amplitude`](../lean/SpinCorrelations/Frozen/A1/Map_amplitude.lean#L15) | Each `ξ_I` is uniform on `[0,1]`. |
| Section 1 | 140-141 | [`iIndepFun_disorder`](../lean/SpinCorrelations/Frozen/A1/IIndepFun_disorder.lean#L15) | The `h_x` and `ξ_I` are mutually independent. |
| Section 1 | 131-142 | [`measurable_hamiltonian`](../lean/SpinCorrelations/Frozen/A1/Measurable_hamiltonian.lean#L15) | `H_n` depends measurably on the disorder. |
| Section 1 | 139, 225 | [`supportedIn_place`](../lean/SpinCorrelations/Frozen/A1/SupportedIn_place.lean#L15) | A translate is supported where it is placed. |
| Section 1 | 139 | [`placeAt_conjTranspose`](../lean/SpinCorrelations/Frozen/A1/PlaceAt_conjTranspose.lean#L15) | Translation commutes with the adjoint. |
| Section 1 | 133 | [`Interval.card_sites`](../lean/SpinCorrelations/Frozen/A1/Interval_card_sites.lean#L16) | `len` counts the sites. |
| Section 1.1 | 209-210 | [`exists_isEigenbasis`](../lean/SpinCorrelations/Frozen/A1/Exists_isEigenbasis.lean#L15) | An orthonormal eigenbasis exists for every self-adjoint matrix. |

### The sector of zero magnetization

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Theorem 1.1 | 226, 253-255 | [`hamiltonian_preservesMagnetization`](../lean/SpinCorrelations/Frozen/A1/Hamiltonian_preservesMagnetization.lean#L15) | `H_n` preserves the magnetization if the interaction does. |
| Section 1.1 | 219-220 | [`totalZ_mulVec_eq_zero_iff`](../lean/SpinCorrelations/Frozen/A1/TotalZ_mulVec_eq_zero_iff.lean#L15) | The vectors supported on `NeutralConfig n` are exactly the kernel of `∑ₓ Z_x`. |
| Section 1.1 | 219-220, 1456-1463 | [`card_neutralConfig`](../lean/SpinCorrelations/Frozen/A1/Card_neutralConfig.lean#L16) | For `n` even the neutral sector has dimension `n.choose (n/2)`. In particular it is at least two for even `n ≥ 2`, where the neutral gap is not a junk value. |
| Section 1.1 | 219-220 | [`nonempty_neutralConfig`](../lean/SpinCorrelations/Frozen/A1/Nonempty_neutralConfig.lean#L15) | The neutral sector is nontrivial for `n` even. |
| Section 1.1 | 219-220, 253-255 | [`exists_isNeutralEigenbasis`](../lean/SpinCorrelations/Frozen/A1/Exists_isNeutralEigenbasis.lean#L16) | A neutral eigenbasis exists for every self-adjoint operator preserving the magnetization. |

### The interactions `W(λ)`

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 2.2 | 572-578 | [`wordList_pair`](../lean/SpinCorrelations/Frozen/A1/WordList_pair.lean#L16) | In a word, `s_j` and `-s_j` sit at the offsets `5 + 4(j-1)` and `6 + 4(j-1)`; here `j` is `0`-based. |
| Section 2.2 | 617-618 | [`wordLen_inj`](../lean/SpinCorrelations/Frozen/A1/WordLen_inj.lean#L16) | Different `m` have words of different lengths, so rule 1 applies for at most one `m`. |
| Section 2.2 | 617-618 | [`bridgeDist_unique`](../lean/SpinCorrelations/Frozen/A1/BridgeDist_unique.lean#L15) | The sets `k_m + 𝒟_m` are disjoint, so rule 2 applies for at most one `m`. |
| Section 2.2 | 569-570, 613 | [`wordLen_le_two_pow`](../lean/SpinCorrelations/Frozen/A1/WordLen_le_two_pow.lean#L16) | The two ends of a bridge are disjoint in the main family: `k_m ≤ 2^m` for `m ≥ 8`. |
| Theorem 1.1 | 225-226, 617-628 | [`mainW_wellFormed`](../lean/SpinCorrelations/Frozen/A1/MainW_wellFormed.lean#L16) | The matrices `W_ℓ(λ)` are real symmetric contractions preserving the magnetization. |
| Theorem 1.1 | 223-229 | [`mainW_family`](../lean/SpinCorrelations/Frozen/A2/MainW_family.lean#L17) | The defined family has the properties listed in Theorem 1.1: affine in `λ`, independent of `n` and `γ` (by its type), real symmetric magnetization-preserving contractions, `Z` and `Z ⊗ Z` at lengths one and two. |
| Abstract | 66-67, 198 | [`mainW_unbounded_range`](../lean/SpinCorrelations/Frozen/B2/MainW_unbounded_range.lean#L17) | The interactions `W(λ)` have unbounded range, at `λ = 0` and at `λ > 0`. For every `λ ∈ [0,1]` and every `N` there is a length `ℓ > N` such that `W_ℓ(λ)` acts on all of its `ℓ` sites, i.e. is not supported in any smaller set; in particular it is not zero. Same form as `fastW_unbounded_range`. |

### Simple spectrum and small spacings

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 1 | 174-176, 705-717 | [`ae_hasSimpleSpectrum`](../lean/SpinCorrelations/Frozen/A2/Ae_hasSimpleSpectrum.lean#L15) | For every interaction the spectrum of `H_n` is almost surely simple. |
| Theorem 1.1 | 230-233 | [`mainW_ae_simple`](../lean/SpinCorrelations/Frozen/A2/MainW_ae_simple.lean#L16) | Assertion (1), first half: for each fixed `λ ∈ [0,1]` the spectrum is almost surely simple. |
| Section 1 | 144-145 | [`gap_eq_iInf`](../lean/SpinCorrelations/Frozen/A1/Gap_eq_iInf.lean#L16) | For a Hermitian matrix `gap` is the minimum of `∣E_i - E_j∣` over `i ≠ j`, eigenvalues repeated with multiplicity. |
| Section 1 | 144-148 | [`measurable_gap_hamiltonian`](../lean/SpinCorrelations/Frozen/A1/Measurable_gap_hamiltonian.lean#L16) | `g_n = gap(H_n)` is a measurable function of the disorder, so the events `{g_n < ε}` are measurable. |
| Section 1 | 144-148, 253-255 | [`measurable_gap_neutralPart`](../lean/SpinCorrelations/Frozen/A1/Measurable_gap_neutralPart.lean#L15) | The gap in the neutral sector is a measurable function of the disorder. |
| Theorem 1.1 | 230-235, 251 | [`mainW_small_gap`](../lean/SpinCorrelations/Frozen/A2/MainW_small_gap.lean#L17) | Theorem 1.1 (1), (1.4) with `C = 15`, for the defined family: for `0 ≤ λ ≤ 1`, `0 < γ ≤ 1/8`, `a > 0` and `n ≥ 129`, the minimum spacing satisfies `P(g_n < e^{-an}) ≥ exp[-15(1 + a + ∣log γ∣)(log n)²]`. |
| Theorem 1.1 | 253-255 | [`mainW_small_gap_neutral`](../lean/SpinCorrelations/Frozen/A2/MainW_small_gap_neutral.lean#L16) | The bound of `mainW_small_gap`, `P(g_n < e^{-an}) ≥ exp[-15(1 + a + ∣log γ∣)(log n)²]`, with the minimum spacing of the levels in the sector of zero magnetization, `n` even. |
| Section 1 | 144-148, 262-264 | [`measurableSet_hasCloseLevels`](../lean/SpinCorrelations/Frozen/A2/MeasurableSet_hasCloseLevels.lean#L15) | The event of `mainW_small_gap_sector` is measurable. |
| Section 1.1 | 262-264 | [`mainW_small_gap_sector`](../lean/SpinCorrelations/Frozen/A2/MainW_small_gap_sector.lean#L16) | The two close levels can be taken in one magnetization sector, for every `n ≥ 129`, even or odd: with at least the probability in (1.4), two levels of one sector are closer than `e^{-an}`. |
| Section 2.4 | 758-765 | [`mainW_finer_spacing`](../lean/SpinCorrelations/Frozen/A2/MainW_finer_spacing.lean#L16) | (2.24): `P(g_n < e^{-s}) ≥ exp[-15(1 + ∣log γ∣)(log s)²]` for real `s ≥ n ≥ 129` with `4⌈log₂ s⌉ + 10 ≤ n`, in the full spectrum and, for `n` even, in the sector of zero magnetization. |
| Section 2.4 | 766-767 | [`finer_spacing_admissible`](../lean/SpinCorrelations/Frozen/A2/Finer_spacing_admissible.lean#L15) | For every fixed `p ≥ 1` the choice `s = n^p` is admissible in (2.24) once `n` is large enough. |

### Limited level attraction fails

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 1 | 152-155 | [`place_hamiltonianOn`](../lean/SpinCorrelations/Frozen/A1/Place_hamiltonianOn.lean#L16) | The restriction to `J`, put back on the chain, is the sum of the terms of (1.1) inside `J`. |
| Section 1 | 152-155 | [`map_hamiltonianOn`](../lean/SpinCorrelations/Frozen/A2/Map_hamiltonianOn.lean#L15) | The restriction of `H_n` to a subinterval `J` has the law of `H_{∣J∣}`. |
| Section 1 | 153-155 | [`identDistrib_spectrum`](../lean/SpinCorrelations/Frozen/A2/IdentDistrib_spectrum.lean#L16) | The law of the spectrum of the restriction depends only on the length of the subinterval. The spectrum with multiplicities is given by the characteristic polynomial. |
| Section 1 | 152-155 | [`lla_iff`](../lean/SpinCorrelations/Frozen/A1/Lla_iff.lean#L16) | The clause on subintervals in `LLA` is automatic for translation-covariant interactions: full LLA is exactly the displayed bound (1.2). |
| Abstract | 67-69, 257-262 | [`mainW_lla_fails_at_scale`](../lean/SpinCorrelations/Frozen/A2/MainW_lla_fails_at_scale.lean#L18) | Limited level attraction fails at every exponential scale `ε = e^{-an}`, also in the sector of zero magnetization. For given `a > 0`, `C₀` and `ν` with `aν > log C₀` the bound (1.2) at this `ε`, whose right-hand side is then exponentially small, is violated for all large `n`; for `n` even also by the minimum spacing in the neutral sector. (If `aν ≤ log C₀` the bound at this `ε` is at least one, so it holds trivially.) `n₀` does not depend on `λ`. Proved from `mainW_small_gap` and `mainW_small_gap_neutral`. |
| Section 1.1 | 257-262 | [`mainW_not_lla_bound`](../lean/SpinCorrelations/Frozen/A2/MainW_not_lla_bound.lean#L16) | Limited level attraction fails for every `λ ∈ [0,1]` and `0 < γ ≤ 1/8`: there are no `C₀` and `ν > 0` for which the displayed bound (1.2) holds for all `n ≥ 1` and `ε > 0`. |
| Section 1 | 146-155, 257-262 | [`mainW_not_lla`](../lean/SpinCorrelations/Frozen/A2/MainW_not_lla.lean#L16) | Limited level attraction in full, `LLA`, with its clause on subintervals, fails for every `λ ∈ [0,1]` and `0 < γ ≤ 1/8`. |
| Abstract | 67-69, 253-262 | [`mainW_not_lla_bound_neutral`](../lean/SpinCorrelations/Frozen/A2/MainW_not_lla_bound_neutral.lean#L16) | The displayed bound (1.2) also fails for the minimum spacing in the sector of zero magnetization: no `C₀` and `ν > 0` serve all even `n ≥ 2` and all `ε > 0`. The case `n = 0` is excluded because `gap` is there the junk value `0`. Proved from `mainW_lla_fails_at_scale`. |
| Section 2.4 | 773-782 | [`mainW_not_quasiPolynomial`](../lean/SpinCorrelations/Frozen/A2/MainW_not_quasiPolynomial.lean#L16) | The weakened estimate (I.42) of Borgnia et al., `QuasiPolynomialSpacingBound`, which is uniform in the resolution `v`, also fails. Nothing is claimed about a single fixed `v`. |
| Section 2.4 | 784-786 | [`single_scale_compatible`](../lean/SpinCorrelations/Frozen/A2/Single_scale_compatible.lean#L16) | For one prescribed `v ∈ (0,1)` and constants `ν, c₄ > 0` depending on it, the proposed upper bound is not below the lower bound of (1.4) at `a = ∣log v∣`, where `e^{-an} = v^n`. So (1.4) does not contradict such an estimate. This compares two numbers; it does not say that the estimate holds. |

### Quasi-local diagonalization at `λ = 0`

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Theorem 1.1 | 236-238, 927-1120 | [`mainW_quasilocal_diagonalization`](../lean/SpinCorrelations/Frozen/B1/MainW_quasilocal_diagonalization.lean#L18) | Assertion (2) of Theorem 1.1, first half: at `λ = 0` the conclusions of DHH Theorem 1 hold with `c = 1/6`, every `α ∈ (0,1)` and `C = 2.001`, for all `n ≥ 1` and `0 < γ ≤ 1/8`. The random set is that of (3.1), and one `U` serves all `α`. Proved from `mainW_quasilocal_diagonalization_sharp`. |

### Used in the statements

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 1 | 136-137 | [`Interval.first_add_len_le`](../lean/SpinCorrelations/Definitions.lean#L154) | The interval fits in the chain. |
| Section 2.2 | 570-572 | [`wordList_length`](../lean/SpinCorrelations/Definitions.lean#L371) | A word has `k_m` letters. |
| Theorem 1.1 | 243-246 | [`eight_le_log`](../lean/SpinCorrelations/Frozen/A1/Eight_le_log.lean#L15) | For `r ≥ 256` the word index `m = ⌊log₂ r⌋` of assertion (3) is at least `8`, so `k ≥ 42` and `J_{x+r}` fits in the chain. |

## Correlations of eigenstates

22 theorems, in [`SpinCorrelationsComparator/Correlations`](../lean/SpinCorrelationsComparator/Correlations/Challenge.lean).

### The two-site observable `J`

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 1.1 | 213 | [`opJ_plus_minus`](../lean/SpinCorrelations/Frozen/A1/OpJ_plus_minus.lean#L15) | `J∣+,-⟩ = i∣-,+⟩`. |
| Section 1.1 | 213 | [`opJ_minus_plus`](../lean/SpinCorrelations/Frozen/A1/OpJ_minus_plus.lean#L15) | `J∣-,+⟩ = -i∣+,-⟩`. |
| Section 1.1 | 214 | [`opJ_equal`](../lean/SpinCorrelations/Frozen/A1/OpJ_equal.lean#L15) | `J∣+,+⟩ = J∣-,-⟩ = 0`. |
| Section 1.1 | 218-219 | [`opJ_properties`](../lean/SpinCorrelations/Frozen/A2/OpJ_properties.lean#L15) | `J` is self-adjoint, has norm one, and preserves the sum of the two spins. |

### Decay of correlations at `λ = 0`

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Theorem 1.1 | 238-242, 251-252 | [`mainW_cov_decay`](../lean/SpinCorrelations/Frozen/B1/MainW_cov_decay.lean#L17) | Assertion (2), (1.5), with `C = 1` and `c = 1/6`: at `λ = 0`, for contractions `A`, `B` supported on opposite sides of an interval `K` of `d = ∣K∣ ≥ 1` sites, `E max_ψ ∣Cov_ψ(A,B)∣ ≤ γ^{d/6}`, for every choice of eigenbasis; the maximum is a.e. measurable. |
| Theorem 1.1 | 238-242, 251-255 | [`mainW_cov_decay_neutral`](../lean/SpinCorrelations/Frozen/B1/MainW_cov_decay_neutral.lean#L16) | (1.5) in the sector of zero magnetization, `n` even. The observables need not preserve the sector. |

### Lower bound for correlations at `λ > 0`

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Theorem 1.1 | 243-245 | [`exists_correlation_margin`](../lean/SpinCorrelations/Frozen/C1/Exists_correlation_margin.lean#L14) | The condition `[x-9, x+r+k-10] ⊆ [1,n]` of (1.6) can be met for every `r`, with `n` even. |
| Theorem 1.1 | 243-255 | [`mainW_correlation`](../lean/SpinCorrelations/Frozen/C1/Correlations.lean#L26) | Theorem 1.1 (3), (1.6) with `C = 27`, for the defined family, also in the sector of zero magnetization (lines 243-255). Let `0 < γ ≤ 1/8`, `r ≥ 256`, `2^{14-3r} ≤ λ ≤ 1`, `k = 4⌊log₂ r⌋ + 10` and `[x-9, x+r+k-10] ⊆ [1,n]`; here `y = x - 1` is the value of the site `x`. For every choice of eigenbases the average of `∣Cov_ψ(J_x, J_{x+r})∣` over the basis is a.e. measurable, and its expectation is at least `exp[-27(1 + ∣log γ∣)(log r)²]`. |
| Section 1.1 | 270-273 | [`lam_window_iff`](../lean/SpinCorrelations/Frozen/C1/Lam_window_iff.lean#L15) | For fixed `λ > 0` the condition `2^{14-3r} ≤ λ` is `r ≥ (log₂(1/λ) + 14)/3`, so (1.6) holds at all distances `r ≥ max{256, (log₂(1/λ)+14)/3}`. |
| Section 4.2 | 1482-1488 | [`mainW_correlation_small_lam`](../lean/SpinCorrelations/Frozen/C1/Correlations.lean#L48) | For `0 < λ < 2^{14-3r}` the expected average of `∣Cov_ψ(J_x, J_{x+r})∣` is at least `(λ 2^{3r-14})^{2m/(D-1)} exp[-27(1 + ∣log γ∣)(log r)²]`, `m = ⌊log₂ r⌋`, `D = 2^{m-1}`: the bound (1.6) with an additional factor. The same holds in the sector of zero magnetization. |
| Section 1.1 | 285-287 | [`mainW_resonant_fraction`](../lean/SpinCorrelations/Frozen/C1/Correlations.lean#L82) | A remark in the introduction: the contribution exhibited in (1.6) comes from a rare event `E` and, on `E`, from a fraction of order `r^{-8}` of the eigenstates. With `m = ⌊log₂ r⌋` and `w = qT/(4m)` (`fieldWindow`), `2^{-6} w^{2m} ≤ P(E) ≤ 2^{-6} (2w)^{2m}`, and almost surely on `E` at least a fraction `2^{-21} r^{-8}` of any eigenbasis has `∣Cov_ψ(J_x, J_{x+r})∣ ≥ 1/2`. "Of order" is read as this lower bound; no upper bound for the number of such eigenstates is claimed. |
| Section 1.1 | 287-288, 330-333 | [`tendsto_rpow_mul_exp_neg_log_sq`](../lean/SpinCorrelations/Frozen/A2/Tendsto_rpow_mul_exp_neg_log_sq.lean#L15) | The numbers `exp[-K (log s)²]`, the form of the lower bounds in (1.6) with `s = r` and in (1.4) with `s = n`, are eventually below every inverse power of `s`. This compares numbers only and asserts nothing about correlations or spacings. |

### Every stretched exponential bound fails at `λ > 0`

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 1.1 | 270-277 | [`mainW_exceeds_stretched`](../lean/SpinCorrelations/Frozen/C1/Correlations.lean#L108) | For every fixed `λ ∈ (0,1]` the average over the eigenstates exceeds every stretched exponential `C' exp(-c' r^α)`, `α > 0`, at all sufficiently large distances `r`, for all `n`, `x` with `[x-9, x+r+k-10] ⊆ [1,n]`, `k = 4⌊log₂ r⌋ + 10`, and all choices of eigenbases. |
| Abstract | 74-77 | [`mainW_exceeds_stretched_neutral`](../lean/SpinCorrelations/Frozen/C1/Correlations.lean#L130) | Abstract, lines 74-77: for every fixed `λ ∈ (0,1]` every stretched exponential bound fails for translates of `J`, "even upon replacing the maximum by the average over all eigenstates of zero magnetization". For even `n` that average exceeds `C' exp(-c' r^α)` at all sufficiently large distances `r`, for all `n`, `x` with `[x-9, x+r+k-10] ⊆ [1,n]`, `k = 4⌊log₂ r⌋ + 10`, and all choices of neutral eigenbases. The full-space form is `mainW_exceeds_stretched`. |
| Section 1.1 | 273-277 | [`mainW_not_stretched_clustering`](../lean/SpinCorrelations/Frozen/C1/MainW_not_stretched_clustering.lean#L17) | For every fixed `λ ∈ (0,1]` the bound of DHH, Corollary 2, (1.12), `E max_ψ ∣Cov_ψ(A,B)∣ ≤ C ‖A‖ ‖B‖ γ^{c'∣K∣^α}` for all observables supported on opposite sides of an interval `K`, fails for all `C`, `c'`, `α > 0`, even with the maximum replaced by the average. |

### Interleaved supports

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 3.4 | 1164-1177 | [`mainW_interleaved_upper`](../lean/SpinCorrelations/Frozen/B2/MainW_interleaved_upper.lean#L17) | (3.26): at `λ = 0`, for contractions `A`, `B` with disjoint supports `S`, `T` in any position, `E max_ψ ∣Cov_ψ(A,B)∣ ≤ ∑_{(x,y) ∈ 𝒫} γ^{(y-x)/6}`, for every choice of eigenbasis; the maximum is a.e. measurable. |
| Section 3.4 | 1197-1199 | [`mainW_no_distance_bound`](../lean/SpinCorrelations/Frozen/B2/MainW_no_distance_bound.lean#L19) | The sum in (3.26) cannot be replaced by a function of the distance that tends to zero. For fixed `λ ∈ [0,1]` and `γ`, there is no `f`, independent of `n`, of the two supports and of the observables, with `f(δ) → 0` and `E max_ψ ∣Cov_ψ(A,B)∣ ≤ f(dist(S,T))` for all `n ≥ 1`, all disjoint nonempty `S`, `T` and all contractions `A`, `B` supported there. The paper says this at `λ = 0`. |
| Section 3.4 | 1202-1210 | [`example_geometry`](../lean/SpinCorrelations/Frozen/B2/Example_geometry.lean#L16) | `y_i - x_i = 4m - 3`, `x_{i+1} - y_i = d + 13`; the two supports have distance at least `d + 1`; `A_n` and `B_n` are contractions supported there. |
| Section 3.4 | 1201-1216 | [`mainW_example_limit`](../lean/SpinCorrelations/Frozen/B2/MainW_example_limit.lean#L16) | First limit: for every fixed `λ ∈ [0,1]`, `d ≥ 1` and `m ≥ 8` with `4m - 4 ≥ d`, `E max_ψ ∣Cov_ψ(A_n,B_n)∣ → 1` as `n → ∞`, for every choice of eigenbases. |
| Section 3.4 | 1201-1216 | [`mainW_example_limit_neutral`](../lean/SpinCorrelations/Frozen/B2/MainW_example_limit_neutral.lean#L16) | Second limit: `E max_ψ ∣Cov_ψ(A_n,B_n)∣ → 1` also in the sector of zero magnetization, as `n → ∞` through the even integers, for every fixed `λ ∈ [0,1]`, `d ≥ 1` and `m ≥ 8` with `4m - 4 ≥ d`. |

### Two diagonal observables

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 4.2 | 1490-1491 | [`wordZZ_covariance`](../lean/SpinCorrelations/Frozen/C1/WordZZ_covariance.lean#L16) | `Z_{a_1} Z_{a_2}` has the eigenvalues `+1` on `p_1` and `-1` on `q_D`, so in the unit vector `Ω_m` the two observables, one on each word, have mean zero and covariance `+1`. |

### Used in the statements

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 3.4 | 1202-1204 | [`exampleSite_lt`](../lean/SpinCorrelations/Definitions.lean#L689) | A letter of the `i`-th word interval lies in the chain. |

## Quasi-local diagonalization and its obstruction

27 theorems, in [`SpinCorrelationsComparator/Diagonalization`](../lean/SpinCorrelationsComparator/Diagonalization/Challenge.lean).

### Theorem 1.1, with the random set and the unitary depending on `α`

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Theorem 1.1 | 222-255 | [`main_theorem_printed`](../lean/SpinCorrelations/Frozen/J/Main_theorem_printed.lean#L17) | Theorem 1.1, with the first half of (2) read separately for each `α ∈ (0,1)`: the random set and the unitary may depend on `α`. Everything else is as in `main_theorem`, from which it is proved. |

### Quasi-local diagonalization at `λ = 0`

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 3.1 | 1053 | [`summable_mul_rpow_one_sub`](../lean/SpinCorrelations/Frozen/B1/Summable_mul_rpow_one_sub.lean#L16) | The series `∑_{j ≥ 1} j γ^{(1-c)j}` of line 1053 converges for every `c < 1`, so the infinite sums in `mainW_quasilocal_diagonalization_sharp` and `fastW_quasilocal_diagonalization_sharp` are genuine sums; the term `j = 0` is zero. |
| not in the paper |  | [`diagonalStructureOn_singleton`](../lean/SpinCorrelations/Frozen/B1/DiagonalStructureOn_singleton.lean#L15) | For a single exponent and equal constants, `DiagonalStructureOn` is `DiagonalStructure`. |
| not in the paper |  | [`DiagonalStructureOn.diagonalStructure`](../lean/SpinCorrelations/Frozen/B1/DiagonalStructureOn_diagonalStructure.lean#L16) | `DiagonalStructureOn` gives `DiagonalStructure` for each of its exponents, with any constant that is at least as large as both. |
| Section 1.2 | 350-356 | [`CoverCondition.iIndepSet_of_disjoint`](../lean/SpinCorrelations/Frozen/B1/CoverCondition_iIndepSet_of_disjoint.lean#L17) | DHH Theorem 1 (i), last sentence: the events associated with disjoint intervals are independent. Stated as mutual independence of `B_{I_i}` for any family of pairwise disjoint intervals; two intervals are the special case of a two-element index type. A consequence of the cover condition: only its clause that `B_I` is an event of the disorder in `I` is used. |
| Section 3.1 | 1040-1054 | [`mainW_quasilocal_diagonalization_sharp`](../lean/SpinCorrelations/Frozen/B1/MainW_quasilocal_diagonalization_sharp.lean#L20) | Assertion (2) of Theorem 1.1, first half, together with the bounds printed in lines 1040-1054. For one and the same `U` and the `𝓡` of (3.1), at `λ = 0`, `n ≥ 1`, `0 < γ ≤ 1/8`: the conclusions of DHH Theorem 1 hold with `c = 1/6`, every `α ∈ (0,1)` and `C = 2.001`; and there is one decomposition of `U† H_n U` with `‖D_B‖ ≤ ∣B∣/(1-γ)` for the components `B` of `𝓡` and, for every `0 < c < 1`, `sup_x ∑_{I ∋ x, I ⊄ 𝓡} γ^{-c∣I∣} ‖D_I‖ ≤ ∑_{j ≥ 1} j γ^{(1-c)j}`; the series converges by `summable_mul_rpow_one_sub`. |
| Theorem 1.1 | 236-238 | [`mainW_dhhConclusions`](../lean/SpinCorrelations/Frozen/B1/MainW_dhhConclusions.lean#L16) | At `λ = 0` the conclusions of DHH Theorem 1, `DHHConclusions`, hold with `c = 1/6` and a numerical `C`, chosen before `γ`, `α` and `n`. Proved from `mainW_quasilocal_diagonalization`. |
| Section 3.1 | 954-958 | [`prob_mem_coveredSites_badEvent`](../lean/SpinCorrelations/Frozen/B1/Prob_mem_coveredSites_badEvent.lean#L17) | Lines 954-958 ("In fact, summing only over word intervals"): for `0 < γ ≤ 1/8`, every `n` and every site `x`, `P(x ∈ 𝓡) ≤ ∑_{m≥8} k_m γ^{k_m/3} ≤ ∑_{m≥8} (4m+10) 2^{-4m-10} < 1.1·10⁻¹¹`, with the `𝓡` of (3.1) and `k_m = 4m+10`. Both series converge, so the `tsum`s are genuine sums. The supremum over `x` is stated as a bound for every `x`; the middle terms do not depend on `n` or `x`. |

### Proposition 1.2: the obstruction at `λ > 0`

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 1.2 | 353-357, 374 | [`integrable_uncovered`](../lean/SpinCorrelations/Frozen/C1/Integrable_uncovered.lean#L16) | `ℓ_n(S)` is integrable under the cover condition, so its expectation is a genuine one. |
| Proposition 1.2 | 373 | [`ofReal_exp_le_iff_le_log`](../lean/SpinCorrelations/Frozen/C1/OfReal_exp_le_iff_le_log.lean#L14) | The logarithmic form of a lower bound in `[0,∞]`, with `log ∞ = ∞`. |
| Proposition 1.2 | 361-377 | [`mainW_obstruction`](../lean/SpinCorrelations/Frozen/C1/MainW_obstruction.lean#L21) | Proposition 1.2. For fixed `0 < λ ≤ 1`, `0 < γ ≤ 1/8`, `c > 0`, `0 < α < 1` and `0 < p ≤ ∞` there is `K`, depending on nothing else, such that for every `n ≥ 2` and all data satisfying (1.8) and (1.9) `‖C_n‖_{L^p} ≥ exp[(c∣log γ∣/2) E ℓ_n([1,n]) - K (log n)^{2/α}]` in `[0,∞]`. By `ofReal_exp_le_iff_le_log` this is (1.10), `log ‖C_n‖_{L^p} ≥ …`, with `log ∞ = ∞`. Neither `C_n` nor the `A_{x,I}` are assumed measurable; for a `C_n` that is not a.e. measurable Mathlib's norm is `∞`, and the bound is trivial. |
| not in the paper |  | [`exists_obstruction_data`](../lean/SpinCorrelations/Frozen/C1/Exists_obstruction_data.lean#L17) | The hypotheses of Proposition 1.2 can be met for every `n`, `c`, `α`, with a finite `C_n`: no events, a measurable diagonalization, and only the full interval in (1.9). The two assumptions on `W` (self-adjoint matrices, almost surely simple spectrum) hold for `mainW` and `fastW`. |

### Consequences

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 1.2 | 381-386 | [`prob_covered_le`](../lean/SpinCorrelations/Frozen/C1/Prob_covered_le.lean#L15) | (1.11): the series converges and `P(x ∈ 𝓡_n) ≤ ρ` for every site. |
| Section 1.2 | 387-388 | [`tendsto_coverSeries`](../lean/SpinCorrelations/Frozen/C1/Tendsto_coverSeries.lean#L15) | For fixed `c`, `α`, `ρ → 0` as `γ ↓ 0`. |
| Section 1.2 | 388-389 | [`mean_uncovered_ge`](../lean/SpinCorrelations/Frozen/C1/Mean_uncovered_ge.lean#L15) | If `ρ < 1`, `ρ` as in (1.11), then `E ℓ_n([1,n]) ≥ (1-ρ) n`. |
| Section 1.2 | 389-390 | [`mainW_moments_grow`](../lean/SpinCorrelations/Frozen/C1/MainW_moments_grow.lean#L17) | If `ρ < 1`, `ρ` as in (1.11), every fixed positive moment of `C_n` grows at least exponentially: for every rate `κ < p c ∣log γ∣ (1-ρ)/2`, which may be positive, `E C_n^p ≥ e^{κn}` for all large `n`, uniformly in the data. |
| Section 1.2 | 389-394 | [`mainW_no_uniform_locality`](../lean/SpinCorrelations/Frozen/C1/MainW_no_uniform_locality.lean#L16) | What the proof gives at one fixed `γ` with `ρ < 1`, `ρ` as in (1.11): for every constant `C`, (1.8) and conclusion (ii) of DHH Theorem 1 with constant `C` are impossible for all large `n`. |
| Section 1.2 | 390-394 | [`mainW_not_dhh`](../lean/SpinCorrelations/Frozen/C1/MainW_not_dhh.lean#L17) | For fixed `λ ∈ (0,1]` there are no `c > 0`, `α ∈ (0,1)`, `C`, `γ₀ > 0` for which conclusions (i) and (ii) of DHH Theorem 1 hold for all `n ≥ 1` and all `0 < γ < γ₀`. The clause of (ii) on measurable choices is not used, which makes the statement stronger. |
| Section 1.2 | 390-394 | [`mainW_not_dhhConclusions`](../lean/SpinCorrelations/Frozen/C1/MainW_not_dhhConclusions.lean#L17) | For fixed `λ ∈ (0,1]` there are no `c > 0`, `α ∈ (0,1)`, `C`, `γ₀ > 0` for which all conclusions of DHH Theorem 1, `DHHConclusions`, hold for all `0 < γ < γ₀`. This follows from `mainW_not_dhh`, which needs only conclusions (i) and (ii). |

### A random set that is the whole chain

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 1.2 | 396-405 | [`sureCover`](../lean/SpinCorrelations/Frozen/C1/SureCover.lean#L16) | If `n ≥ 2` and `u = γ^c ≥ 2^{-1/2}`, the events `sureCoverEvent u` satisfy (1.8) for every `α ∈ (0,1)`, and the random set is the whole chain, `𝓡_n = [1,n]`, for every realization. |
| Section 1.2 | 404-406 | [`sureCover_locality`](../lean/SpinCorrelations/Frozen/C1/SureCover_locality.lean#L18) | If `n ≥ 2` and `γ^c ≥ 2^{-1/2}`, then with the events `sureCoverEvent` the locality hypothesis (1.9) holds with `C_n = 1`, using only the full interval, for every unitary `U`, in particular for every diagonalization. For both conjugations of arbitrary observables the locality estimate also holds with constant `1`, with measurable terms if `U` is measurable. |
| Section 1.2 | 406-407 | [`norm_conjugated_hamiltonian_le`](../lean/SpinCorrelations/Frozen/C1/Norm_conjugated_hamiltonian_le.lean#L16) | The full diagonal Hamiltonian has norm at most `n/(1-γ)`, for every realization, every `λ ∈ [0,1]` and every unitary `U`. |

### Bounded constants, and Remark 4.1

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 4.3 | 1503-1504 | [`obstructionDist_add_le`](../lean/SpinCorrelations/Frozen/C1/ObstructionDist_add_le.lean#L16) | With `x = 10` the two words fit: `I_L` starts at the first site and `I_R` ends at `r + k ≤ n`. |
| Section 4.3 | 1638-1642, 1510-1512, 1596 | [`mainW_bounded_constant`](../lean/SpinCorrelations/Frozen/C1/MainW_bounded_constant.lean#L17) | If `C_n ≤ C` almost surely, then for `n ≥ n₀`, with `n₀` not depending on `C` or on the data, `P(ℓ_n(Q_n) > 2 log(2C)/(c∣log γ∣)) ≤ e^{-(log n)²}`. Here `A` is any constant with `c∣log γ∣A^α ≥ b + 3`, `b = 27(1+∣log γ∣)`, and `Q_n` is formed with it. |
| Remark 4.1 | 1651-1672 | [`conditioning_remark`](../lean/SpinCorrelations/Frozen/C1/Conditioning_remark.lean#L19) | Remark 4.1. There is `b₀ > 0`, depending on `γ` only, with `P(E_n^-) ≤ (qT/(2m))^m ≤ e^{-b₀(log n)²}` for large `n`. If `0 < c∣log γ∣a^α < b₀` and `L = ⌊a(log n)^{2/α}⌋`, then for large `n`: `k < L < r`, `E_n ⊆ E_n^-`, the single event `B_[1,L] = E_n^-` satisfies (1.8), `E∣𝓡_n∣ = L P(E_n^-)`, `P(E_n) > 0` and `E[∣D_n ∩ 𝓡_n∣ ∣ E_n] = L - k`. Moreover `E∣𝓡_n∣ → 0`, while `L - k` is of order `(log n)^{2/α}`. The optimality question at 1673-1675 is not a claim. |

### The obstruction for the interactions with faster decay

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 5.2 | 1823-1834 | [`fastW_obstruction`](../lean/SpinCorrelations/Frozen/C3/FastW_obstruction.lean#L17) | Proposition 1.2 for the fast family: the hypotheses are those of `mainW_obstruction` with the other Hamiltonian, the leading term is the same, and the error is `O(exp((5/α)(log log n)²))`. |
| Section 5.2 | 1832-1834 | [`fastW_obstruction_error`](../lean/SpinCorrelations/Frozen/C3/FastW_obstruction_error.lean#L14) | The error term is `o(n)`. |

## Level spacings and nearly degenerate pairs

24 theorems, in [`SpinCorrelationsComparator/LevelSpacing`](../lean/SpinCorrelationsComparator/LevelSpacing/Challenge.lean).

### Remarks of the introduction

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 1 | 91-93 | [`free_conserved`](../lean/SpinCorrelations/Frozen/A2/Free_conserved.lean#L15) | Without interactions each `Z_x` is conserved. |
| Section 1 | 93-96 | [`free_eigenvectors`](../lean/SpinCorrelations/Frozen/A2/Free_eigenvectors.lean#L17) | Without interactions, almost surely every normalized eigenvector is a phase times a vector of the spin basis, hence a product state, and `Cov(A,B) = 0` for all observables with disjoint supports. |
| Section 1 | 104-110 | [`superposition_cov`](../lean/SpinCorrelations/Frozen/A2/Superposition_cov.lean#L17) | If `σ`, `τ` differ at `x ≠ y`, then in either superposition `Z_x` and `Z_y` have mean zero, that is, the values `±1` are equally likely, `Z_x Z_y` is constant, and the absolute covariance is one. |
| Section 1 | 110-113 | [`superposition_perturbation`](../lean/SpinCorrelations/Frozen/A2/Superposition_perturbation.lean#L17) | Replacing the eigenvectors `∣σ⟩`, `∣τ⟩` of the free Hamiltonian by their normalized sum and difference, with the same eigenvalues and all other eigenvectors kept, changes the Hamiltonian in norm by at most `∣E_σ - E_τ∣`. |
| Section 1 | 117-120 | [`free_gap_le`](../lean/SpinCorrelations/Frozen/A2/Free_gap_le.lean#L16) | `n` noninteracting spins have `2^n` eigenvalues in `[-n,n]`, so the minimum spacing is at most `2n/(2^n - 1)`. |
| Section 1 | 167-173 | [`diagonal_pair_bound`](../lean/SpinCorrelations/Frozen/A2/Diagonal_pair_bound.lean#L16) | If all `W_I` are diagonal in the spin basis, two given levels are closer than `ε` with probability at most `ε`. |
| Section 1 | 167-174 | [`diagonal_lla`](../lean/SpinCorrelations/Frozen/A2/Diagonal_lla.lean#L16) | If all `W_I` are diagonal in the spin basis, (1.2) holds with `C₀ = 4` and `ν = 1`, also for the restrictions to subintervals. |

### The doublet lemma, Lemma 2.1

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 2.1 | 480-484 | [`signSeq_bijOn`](../lean/SpinCorrelations/Frozen/A1/SignSeq_bijOn.lean#L15) | `s^1, …, s^D` enumerates the sign vectors with first coordinate `+1`, once each. |
| Section 2.1 | 480-483 | [`signSeq_first_last`](../lean/SpinCorrelations/Frozen/A1/SignSeq_first_last.lean#L15) | `s^1 = (1,…,1)` and `s^D = (1,-1,1,…,1)`, (2.1), lines 480-483. |
| Section 2.1 | 512 | [`projP0_isProjection`](../lean/SpinCorrelations/Frozen/A1/ProjP0_isProjection.lean#L15) | `P_0` is an orthogonal projection. |
| Lemma 2.1 | 528 | [`existsUnique_isSpectralProjection`](../lean/SpinCorrelations/Frozen/A2/ExistsUnique_isSpectralProjection.lean#L16) | For Hermitian `A` there is exactly one spectral projection, and it is an orthogonal projection. |
| Lemma 2.1 | 521-529 | [`doublet`](../lean/SpinCorrelations/Frozen/A2/Doublet.lean#L18) | Doublet lemma, Lemma 2.1, lines 521-529. Let `D = 2^{m-1}`, `∣d_j∣ ≤ qt` for `1 ≤ j ≤ D`, `0 < q < 1/4`. Counted with multiplicity, the eigenvalues of `K(v,t)` are `σ`, `-σ` with `σ = s_min(M) ≤ t q^D`, and `2D - 2` others, each within `qt` of `t` or `-t`. The spectral projection `P` of the central pair satisfies `‖P - P_0‖ ≤ 2q`. |

### Proposition 2.2: the exponent of small spacings

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Proposition 2.2 | 802-806 | [`measurable_spacings`](../lean/SpinCorrelations/Frozen/C2/Measurable_spacings.lean#L16) | The two spacings are measurable functions of `(v,t)`, so the events in Proposition 2.2 are events (lines 802-806). |
| not in the paper |  | [`exists_isAdmissibleLaw`](../lean/SpinCorrelations/Frozen/C2/Exists_isAdmissibleLaw.lean#L15) | The hypotheses can be met, with `t` bounded away from zero. |
| Proposition 2.2 | 797-807, 792 | [`smallSpacing_exponent`](../lean/SpinCorrelations/Frozen/C2/SmallSpacing_exponent.lean#L17) | Proposition 2.2, for `m ≥ 3` and `D = 2^{m-1}`. The constants depend only on `m` and the two laws: they are chosen before the probability space and the independent variables `v`, `t` with these laws. The second part assumes in addition that `t` is bounded away from zero. |
| Section 2.1 | 532-533, 803, 922-924 | [`opK_central_levels`](../lean/SpinCorrelations/Frozen/C2/OpK_central_levels.lean#L17) | The two central eigenvalues of `K(v,t)` are `s_min(M)` and `-s_min(M)`: with multiplicity, `D - 1` of the other eigenvalues are at least `s_min(M)` and `D - 1` are at most `-s_min(M)`. So `2 s_min(M)` is the spacing of the two central eigenvalues. |
| Section 2.5 | 922-925 | [`centralSpacing_exponent`](../lean/SpinCorrelations/Frozen/C2/CentralSpacing_exponent.lean#L17) | (2.26) holds for the spacing `2 s_min(M)` of the two central eigenvalues of `K` with the parameters (2.16) of a word interval in the chain. The constants depend only on `m` and `γ`, not on the length `n` of the chain or on the position `a` of the word. |
| Section 2.5 | 919 | [`formProduct_two`](../lean/SpinCorrelations/Frozen/C2/FormProduct_two.lean#L15) | For `m = 2`, `F(v) = ∣v_1² - v_2²∣`. |
| Section 2.5 | 909-912, 918-919 | [`exponentIntegral_two`](../lean/SpinCorrelations/Frozen/C2/ExponentIntegral_two.lean#L15) | For `m = 2` the integral `∫₀¹ r^{i - 1 - m 2^{i-m}} dr` of lines 909-912 at `i = 1` has exponent `-1` and diverges logarithmically. |
| Section 2.5 | 852, 918-919 | [`formProduct_two_sublevel`](../lean/SpinCorrelations/Frozen/C2/FormProduct_two_sublevel.lean#L17) | For `m = 2` the volume estimate of line 852 fails, "as is also seen from `F(v) = ∣v_1² - v_2²∣`": `{F < b}` has infinite area for every `b > 0`, and inside the square `[-1,1]²` its area is not `O(b)` as `b ↓ 0`. |

### The size of the perturbation

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 1.1 | 277-284 | [`deltaPhi_bound`](../lean/SpinCorrelations/Frozen/A2/DeltaPhi_bound.lean#L16) | (1.7): for `0 < b < ∣log γ∣`, `sup_x ∑_{I ∋ x} e^{b∣I∣} ‖ΔΦ_I‖ ≤ λ ∑_{ℓ ≥ 298} ℓ (e^b γ)^ℓ`, and the series converges. |

### Invariant subspaces

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 1.1 | 306-309, 639-649 | [`wordProjAt_commute`](../lean/SpinCorrelations/Frozen/A2/WordProjAt_commute.lean#L15) | The projections `P_I` recording the occurrence of a word on `I` commute with `H_n`, for every `λ`, with the total magnetization, and with each other. |
| not in the paper |  | [`mem_neutralWordSpace`](../lean/SpinCorrelations/Frozen/A2/Mem_neutralWordSpace.lean#L14) | Membership in the joint eigenspace, written out. |
| Section 1.1 | 306-311 | [`neutralWordSpace_decomposition`](../lean/SpinCorrelations/Frozen/A2/NeutralWordSpace_decomposition.lean#L17) | Even within the sector of zero magnetization, the joint eigenspaces of the word projections give a decomposition into invariant subspaces: they are independent, their sum is the whole sector, and `H_n` maps each of them into itself, for every `λ`. The last clause, not printed, says that the decomposition is not trivial: for `n` even each projection takes both eigenvalues in the sector. |

## Spin memory, transport, and other interactions

35 theorems, in [`SpinCorrelationsComparator/MemoryAndVariants`](../lean/SpinCorrelationsComparator/MemoryAndVariants/Challenge.lean).

### Spin memory and transport

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 5.1 | 1684-1691 | [`mainW_memory`](../lean/SpinCorrelations/Frozen/B2/MainW_memory.lean#L17) | (5.1): for every realization of the disorder, every real `t` and every site `x`, `2^{-n} tr(τ_t(Z_x) Z_x) ≥ 1 - 2 ∑_{m ≥ 8} k_m 2^{m - k_m}`. The trace is real and the series converges. No bound on `γ` is needed. |
| Abstract | 81, 196, 314-315 | [`memory_bound_pos`](../lean/SpinCorrelations/Frozen/B2/Memory_bound_pos.lean#L17) | The right-hand side of (5.1) is positive; its value is `1 - 5.7·10⁻⁹` up to rounding. It depends on neither `n`, `t`, `x`, `γ`, `λ` nor the disorder. This is what "persists" needs beyond (5.1). |
| Abstract | 81, 196, 314-315 | [`mainW_memory_persists`](../lean/SpinCorrelations/Frozen/B2/MainW_memory_persists.lean#L17) | In both examples, `λ = 0` and `λ > 0`, local spin memory persists for all time. One constant `c > 0` bounds `2^{-n} tr(τ_t(Z_x) Z_x)` from below for all `λ ∈ [0,1]`, all `n`, every realization, all real `t` and all sites `x`. Proved from `mainW_memory` and `memory_bound_pos`. |
| Section 5.1 | 1684-1691 | [`mainW_cut`](../lean/SpinCorrelations/Frozen/B2/MainW_cut.lean#L16) | (5.2): for every realization, every real `t` and `1 ≤ b < n`, `‖τ_t(M_b) - M_b‖ ≤ 2`. No bound on `γ` is needed. |
| Section 5.1 | 1727-1730 | [`mainW_charge_transfer`](../lean/SpinCorrelations/Frozen/B2/MainW_charge_transfer.lean#L16) | The maximal net charge transfer across any cut is at most one, for every realization; equivalently `‖N_R(t) - N_R(0)‖ ≤ 1` for all `t`. |

### A variant that does not depend on `λ` up to a given length

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 5.2 | 1746-1750 | [`agreeW_wellFormed`](../lean/SpinCorrelations/Frozen/A1/AgreeW_wellFormed.lean#L16) | The matrices `W_ℓ(λ)` of the variant that agrees up to length `R` are real symmetric contractions preserving the magnetization. |
| Theorem 1.1 | 223-228, 1746-1750 | [`agreeW_family`](../lean/SpinCorrelations/Frozen/C3/AgreeW_family.lean#L17) | The variant keeps the properties of the family listed in the theorem: affine in `λ`, real symmetric magnetization-preserving contractions, `Z` and `Z ⊗ Z` at lengths one and two; at `λ = 0` it is `W(0)`. |
| Section 5.2 | 1746-1750 | [`agreeW_eq_of_le`](../lean/SpinCorrelations/Frozen/A1/AgreeW_eq_of_le.lean#L16) | For the variant that agrees up to length `R`, the interaction at lengths at most `R` does not depend on `λ`: it is the interaction at `λ = 0`. |
| Section 5.2 | 1746-1750 | [`agreeW_eq_of_lt`](../lean/SpinCorrelations/Frozen/A1/AgreeW_eq_of_lt.lean#L15) | Beyond length `R`, the variant that agrees up to length `R` is the main family. |
| Section 5.2 | 1746-1750 | [`agreeW_place_eq`](../lean/SpinCorrelations/Frozen/C3/AgreeW_place_eq.lean#L16) | For the variant with parameter `R`, the interactions at any two values of `λ`, in particular at `λ = 0` and at `λ > 0`, coincide on every interval of length at most `R`, in every chain. |
| Section 5.2 | 1748-1750 | [`agreeW_correlation`](../lean/SpinCorrelations/Frozen/C3/Correlations.lean#L24) | (1.6), with the same constant `27`, holds for the variant as soon as `k + r > R`, `k = 4⌊log₂ r⌋ + 10`; also in the neutral sector. Here `y = x - 1` is the value of the site `x`, and `[x-9, x+r+k-10] ⊆ [1,n]`. |
| Section 1.1 | 270-277, 1746-1750 | [`agreeW_exceeds_stretched`](../lean/SpinCorrelations/Frozen/C3/Correlations.lean#L47) | For the variant that agrees up to length `R` and fixed `λ ∈ (0,1]`, the average over the eigenstates exceeds every stretched exponential `C' exp(-c' r^α)`, `α > 0`, at all sufficiently large distances `r`, for all `n`, `x` with `[x-9, x+r+k-10] ⊆ [1,n]`, `k = 4⌊log₂ r⌋ + 10`, and all choices of eigenbases. |

### Interactions with faster decay

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 5.2 | 1771-1773 | [`wordLen_sq_le_two_pow`](../lean/SpinCorrelations/Frozen/A1/WordLen_sq_le_two_pow.lean#L16) | The two ends of a bridge are disjoint in the fast family: `k_{j²} ≤ 2^j` for `j ≥ 12`. |
| Section 5.2 | 1772-1774 | [`fastDist_unique`](../lean/SpinCorrelations/Frozen/A1/FastDist_unique.lean#L15) | In the fast family the sets of bridge lengths are disjoint as `j` varies. |
| Section 5.2 | 1770-1778 | [`fastW_wellFormed`](../lean/SpinCorrelations/Frozen/A1/FastW_wellFormed.lean#L16) | The matrices `W_ℓ(λ)` of the fast family are real symmetric contractions preserving the magnetization (lines 1770-1778). |
| Theorem 1.1 | 223-228, 455-457, 1839-1840 | [`fastW_family`](../lean/SpinCorrelations/Frozen/C3/FastW_family.lean#L16) | The fast family has the properties listed in the theorem, and its range is unbounded: for every `λ ∈ [0,1]` there are nonzero terms at arbitrarily large lengths. |
| Section 5.2 | 1752-1758 | [`fastW_decay`](../lean/SpinCorrelations/Frozen/C3/FastW_decay.lean#L17) | One family, not depending on `p`, with `e^{ℓ^p} sup_{λ ∈ [0,1]} ‖W_ℓ(λ)‖ → 0` as `ℓ → ∞` for every `p > 0`. The norms are bounded, so the supremum is a genuine one. |
| Section 5.2 | 1839-1840 | [`fastW_unbounded_range`](../lean/SpinCorrelations/Frozen/B2/FastW_unbounded_range.lean#L17) | The fast family has unbounded range: for every `λ ∈ [0,1]` and every `N` there is a length `ℓ > N` such that `W_ℓ(λ)` acts on all of its `ℓ` sites, i.e. is not supported in any smaller set; in particular it is not zero. |

### Faster decay: spectrum and correlations

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Theorem 1.1 | 230-232, 705-717, 1759-1764 | [`fastW_ae_simple`](../lean/SpinCorrelations/Frozen/C3/FastW_ae_simple.lean#L16) | For the fast family and each fixed `λ ∈ [0,1]` the spectrum is almost surely simple. |
| Section 5.2 | 1759-1764, 1779-1783, 1812-1821 | [`fastW_small_gap`](../lean/SpinCorrelations/Frozen/C3/FastW_small_gap.lean#L17) | Spacing bound for the fast family: for every `C > 4`, `a > 0` and `γ ≤ 1/8` there is `n₀`, not depending on `λ`, such that for `n ≥ n₀` `P(g_n < e^{-an}) ≥ exp[-exp(C (log log n)²)]`; also in the neutral sector for `n` even. |
| Section 5.2 | 1765-1766 | [`fastW_no_stretched_spacing`](../lean/SpinCorrelations/Frozen/C3/FastW_no_stretched_spacing.lean#L17) | For the fast family no stretched exponential upper bound holds for the probability of a small spacing, for any `λ ∈ [0,1]`; in particular the displayed bound (1.2) fails, and with it full limited level attraction. Nothing is claimed about weaker forms of (1.2). |
| Section 5.2 | 1759-1767, 1785-1821 | [`fastW_correlation`](../lean/SpinCorrelations/Frozen/C3/Correlations.lean#L62) | Correlation bound for the fast family: for every `C > 4`, `λ ∈ (0,1]` and `γ ≤ 1/8` there is `r₀` such that for all `r ≥ r₀`, with `k = 4⌊log₂ r⌋² + 10`, and all `n`, `x` with `[x-9, x+r+k-10] ⊆ [1,n]`, the expected average is at least `exp[-exp(C (log log r)²)]`; also in the neutral sector. `4096 ≤ r₀` only makes the positions well typed. |
| Section 5.2 | 1759-1767 | [`fastW_exceeds_stretched`](../lean/SpinCorrelations/Frozen/C3/Correlations.lean#L85) | For the fast family and fixed `λ ∈ (0,1]`, the average over the eigenstates exceeds every stretched exponential `C' exp(-c' r^α)`, `α > 0`, at all sufficiently large distances `r`, for all `n`, `x` with `[x-9, x+r+k-10] ⊆ [1,n]`, `k = 4⌊log₂ r⌋² + 10`, and all choices of eigenbases. |
| Section 5.2 | 1765-1766 | [`tendsto_exp_loglog_sq_div_rpow`](../lean/SpinCorrelations/Frozen/C3/Tendsto_exp_loglog_sq_div_rpow.lean#L14) | `exp(C (log log s)²) = o(s^α)` for all `C, α > 0`. |

### Faster decay: the upper bounds at `λ = 0`

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 5.2 | 1836-1838, 1120, 1040-1054, 954-958 | [`fastW_quasilocal_diagonalization_sharp`](../lean/SpinCorrelations/Frozen/B1/FastW_quasilocal_diagonalization_sharp.lean#L19) | Lines 1836-1838 ("All upper bounds in Section 3 persist"), for the part of Section 3 up to line 1120: for the fast family at `λ = 0` one random set `𝓡 = coveredSites B` and one `U` satisfy the conclusions of DHH Theorem 1 with the same constants, the bounds of lines 1040-1054 as in `mainW_quasilocal_diagonalization_sharp`, and the first bound of lines 954-958, `P(x ∈ 𝓡) ≤ ∑_{m ≥ 8} k_m γ^{k_m/3}` for every site `x`. The number `1.1·10⁻¹¹` follows in `fastW_quasilocal_diagonalization_cover`. |
| Theorem 1.1 | 236-238, 1836-1838 | [`fastW_quasilocal_diagonalization`](../lean/SpinCorrelations/Frozen/B1/FastW_quasilocal_diagonalization.lean#L16) | The conclusions of DHH Theorem 1 for the fast family at `λ = 0`, with the same constants; one `𝓡` and one `U` serve all `α`. Proved from `fastW_quasilocal_diagonalization_sharp`. |
| Section 3.1 | 954-958 | [`fastW_quasilocal_diagonalization_cover`](../lean/SpinCorrelations/Frozen/B1/FastW_quasilocal_diagonalization_cover.lean#L16) | Lines 954-958 with 1836-1838: for the fast family at `λ = 0` the random set of the diagonalization covers a given site with probability less than `1.1·10⁻¹¹`. Proved from `fastW_quasilocal_diagonalization_sharp` and the numerical part of `prob_mem_coveredSites_badEvent`. |
| Theorem 1.1 | 238-242, 1836-1838 | [`fastW_cov_decay`](../lean/SpinCorrelations/Frozen/B1/FastW_cov_decay.lean#L16) | The bound (1.5) for the fast family at `λ = 0`, with `C = 1` and `c = 1/6`: for contractions `A`, `B` supported on opposite sides of an interval of `d ≥ 1` sites, `E max_ψ ∣Cov_ψ(A,B)∣ ≤ γ^{d/6}`. |
| Theorem 1.1 | 238-242, 251-255, 1836-1838 | [`fastW_cov_decay_neutral`](../lean/SpinCorrelations/Frozen/B1/FastW_cov_decay_neutral.lean#L15) | The bound of `fastW_cov_decay` in the sector of zero magnetization, `n` even. |
| Section 3.4 | 1164-1177, 1836-1838 | [`fastW_interleaved_upper`](../lean/SpinCorrelations/Frozen/B2/FastW_interleaved_upper.lean#L16) | The bound (3.26) for the fast family at `λ = 0`: for contractions `A`, `B` with disjoint supports in any position, `E max_ψ ∣Cov_ψ(A,B)∣ ≤ ∑_{(x,y) ∈ 𝒫} γ^{(y-x)/6}`. |

### Faster decay: memory and transport

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 5.1 | 1684-1691, 1838-1839 | [`fastW_memory`](../lean/SpinCorrelations/Frozen/B2/FastW_memory.lean#L17) | The bound (5.1) for the fast family, with the same right-hand side, `2^{-n} tr(τ_t(Z_x) Z_x) ≥ 1 - 2 ∑_{m ≥ 8} k_m 2^{m - k_m}`; `mainW_memory` states that this series converges. |
| Section 5.2 | 1838-1839 | [`fastW_memory_persists`](../lean/SpinCorrelations/Frozen/B2/FastW_memory_persists.lean#L18) | Local spin memory persists for all time also for the fast family: one constant `c > 0` bounds `2^{-n} tr(τ_t(Z_x) Z_x)` from below for all `λ ∈ [0,1]`, all `n`, every realization, all real `t` and all sites `x` ("The estimates of Section 5.1 apply unchanged"). Proved from `fastW_memory` and `memory_bound_pos`. |
| Section 5.1 | 1684-1691, 1838-1839 | [`fastW_cut`](../lean/SpinCorrelations/Frozen/B2/FastW_cut.lean#L16) | The bound (5.2) for the fast family: `‖τ_t(M_b) - M_b‖ ≤ 2` for every realization and every real `t` (lines 1684-1691, 1838-1839). |
| Section 5.1 | 1727-1730, 1838-1839 | [`fastW_charge_transfer`](../lean/SpinCorrelations/Frozen/B2/FastW_charge_transfer.lean#L16) | For the fast family too, the maximal net charge transfer across any cut is at most one, for every realization (lines 1727-1730, 1838-1839). |

### Used in the statements

| Place | Lines | Theorem | Content |
|---|---|---|---|
| Section 5.2 | 1767, 1771-1773 | [`one_le_log_sq`](../lean/SpinCorrelations/Frozen/C3/One_le_log_sq.lean#L15) | `⌊log₂ r⌋² ≥ 1` in the range where the fast family has bridges; typing helper for `J_{x+r}`. |

## Definitions

The 126 definitions, in the order of [`Definitions.lean`](../lean/SpinCorrelations/Definitions.lean).

| Definition | Lines | Meaning |
|---|---|---|
| [`spin`](../lean/SpinCorrelations/Definitions.lean#L45) | 137, 216-217, 583 | The value `±1` of a spin: `true` is `+`, `false` is `-`. |
| [`Config`](../lean/SpinCorrelations/Definitions.lean#L49) | 135-137 | Spin configurations of a chain of `n` sites: the index set of the spin basis of `(ℂ²)^{⊗ n}`. |
| [`Op`](../lean/SpinCorrelations/Definitions.lean#L53) | 135-139 | Operators on `(ℂ²)^{⊗ n}`, as matrices in the spin basis. `‖·‖` is the operator norm for the Euclidean norm (scope `Matrix.Norms.L2Operator`). |
| [`ket`](../lean/SpinCorrelations/Definitions.lean#L56) | 211-217, 485 | The basis vector `∣σ⟩`. |
| [`braket`](../lean/SpinCorrelations/Definitions.lean#L59) | 207-209 | The inner product `⟨φ, ψ⟩`, conjugate-linear in `φ`. |
| [`ketbra`](../lean/SpinCorrelations/Definitions.lean#L62) | 492-493, 611 | The rank-one operator `∣φ⟩⟨ψ∣`. |
| [`pauliZ`](../lean/SpinCorrelations/Definitions.lean#L65) | 137-138 | `Z_x`, the Pauli matrix `diag(1,-1)` acting on site `x`. |
| [`totalZ`](../lean/SpinCorrelations/Definitions.lean#L68) | 219-220, 226 | The total magnetization `∑ₓ Z_x`. |
| [`leftZ`](../lean/SpinCorrelations/Definitions.lean#L71) | 1686 | `M_b = ∑_{x ≤ b} Z_x`, the first `b` sites. |
| [`PreservesMagnetization`](../lean/SpinCorrelations/Definitions.lean#L74) | 226 | `A` preserves the total magnetization, i.e. commutes with `∑ₓ Z_x`. |
| [`magnetization`](../lean/SpinCorrelations/Definitions.lean#L77) | 219-220 | The eigenvalue of `∑ₓ Z_x` on `∣σ⟩`. |
| [`NeutralConfig`](../lean/SpinCorrelations/Definitions.lean#L81) | 219-220 | Configurations of magnetization zero: a basis of the neutral sector. The type is empty for odd `n`; the paper uses it only for `n` even. |
| [`neutralPart`](../lean/SpinCorrelations/Definitions.lean#L85) | 219-220, 253-255 | The block of `A` on the neutral sector. It is the restriction of `A` to that sector when `A` preserves the magnetization. |
| [`IsRealSymm`](../lean/SpinCorrelations/Definitions.lean#L89) | 225, 492 | A real symmetric matrix, as a complex matrix. |
| [`window`](../lean/SpinCorrelations/Definitions.lean#L92) | 217 | The `ℓ` spins of `σ` at the sites with values `a, …, a + ℓ - 1`. |
| [`placeAt`](../lean/SpinCorrelations/Definitions.lean#L97) | 139, 152-154, 217, 225 | The translate of an operator `A` on `ℓ` sites to the sites with values `a, …, a + ℓ - 1` of a chain of `n` sites: `𝟙 ⊗ A ⊗ 𝟙` with `a` sites to the left. |
| [`onSites`](../lean/SpinCorrelations/Definitions.lean#L102) | 139 | `B ⊗ 𝟙` for an operator `B` on the spins in `S` and the identity on the other spins. |
| [`SupportedIn`](../lean/SpinCorrelations/Definitions.lean#L107) | 139, 239, 370 | `O` is supported in the set of sites `S`: `O = O_S ⊗ 𝟙`. For `S = ∅` these are the scalars. |
| [`Interval`](../lean/SpinCorrelations/Definitions.lean#L112) | 136-137 | Nonempty intervals `{first, …, last}` of the chain, single sites included. |
| [`Interval.equivSubtype`](../lean/SpinCorrelations/Definitions.lean#L130) | 136-137 | Intervals are the ordered pairs of sites; used only to know that they are finitely many. |
| [`Interval.instFintype`](../lean/SpinCorrelations/Definitions.lean#L137) | 136-137 | There are finitely many intervals. |
| [`Interval.sites`](../lean/SpinCorrelations/Definitions.lean#L148) | 136-137 | The set of sites of `I`. |
| [`Interval.len`](../lean/SpinCorrelations/Definitions.lean#L151) | 133 | The number of sites `∣I∣`. |
| [`Interval.ofStartLen`](../lean/SpinCorrelations/Definitions.lean#L161) | 136-137 | The interval with `a` sites to its left and `ℓ ≥ 1` sites, `[a+1, a+ℓ]` in the paper. |
| [`Interval.place`](../lean/SpinCorrelations/Definitions.lean#L167) | 152-154, 225 | The operator `A` on `∣I∣` sites, translated to `I`. |
| [`Interval.shift`](../lean/SpinCorrelations/Definitions.lean#L170) | 152-155 | An interval of the chain `J`, regarded as an interval of `[1,n]`. |
| [`Disorder`](../lean/SpinCorrelations/Definitions.lean#L184) | 140-141 | The disorder on `[1,n]`: one number in `[0,1]` for each site (`h_x`) and one for each nonempty interval (`ξ_I`, single sites included). |
| [`field`](../lean/SpinCorrelations/Definitions.lean#L187) | 131-141 | The field `h_x ∈ [0,1]`. |
| [`amplitude`](../lean/SpinCorrelations/Definitions.lean#L190) | 131-141 | The amplitude `ξ_I ∈ [0,1]`. |
| [`disorderMeasure`](../lean/SpinCorrelations/Definitions.lean#L194) | 140-141 | The law of the disorder: all `h_x` and `ξ_I` independent and uniform on `[0,1]`. |
| [`instIsProbabilityMeasureDisorderDisorderMeasure`](../lean/SpinCorrelations/Definitions.lean#L197) | 140-141 | The law of the disorder is a probability measure. |
| [`disorderSigma`](../lean/SpinCorrelations/Definitions.lean#L203) | 355-356 | The σ-algebra generated by `h_x`, `x ∈ S`, and `ξ_J`, `J ⊆ S`. For an interval `I` use `S = I.sites`. |
| [`coveredSites`](../lean/SpinCorrelations/Definitions.lean#L210) | 352, 941 | The random set `𝓡 = ⋃ {I : B_I occurs}` for a family of events `B_I`. |
| [`uncovered`](../lean/SpinCorrelations/Definitions.lean#L215) | 356-357 | `ℓ_n(S) = ∣S \ 𝓡∣`. |
| [`IsComponent`](../lean/SpinCorrelations/Definitions.lean#L219) | 1040-1043 | `J` is a connected component of the set of sites `R`: a maximal interval contained in `R`. |
| [`restrictDisorder`](../lean/SpinCorrelations/Definitions.lean#L223) | 152-155 | The disorder inside `J`, regarded as disorder of a chain of `∣J∣` sites. |
| [`Interaction`](../lean/SpinCorrelations/Definitions.lean#L229) | 152-154, 225 | A translation-covariant interaction: one matrix `W_ℓ` for each length; `W_I` is the translate of `W_{∣I∣}` to `I`. The value at length `0` is never used. |
| [`hamiltonian`](../lean/SpinCorrelations/Definitions.lean#L232) | 131-142 | The Hamiltonian `H_n = ∑ₓ h_x Z_x + ∑_I γ^{∣I∣} ξ_I W_I`, (1.1), lines 131-142. |
| [`hamiltonianOn`](../lean/SpinCorrelations/Definitions.lean#L238) | 152-155 | The restriction of (1.1) to the subinterval `J`, acting on the spins in `J`: only the terms with `x ∈ J` and `I ⊆ J`. `place_hamiltonianOn` is the check. |
| [`gap`](../lean/SpinCorrelations/Definitions.lean#L247) | 144-145 | `gap A`: the minimum distance between two eigenvalues, counted with multiplicity. `{a, b} ≤ roots` means that `a` and `b` are two members of the multiset of eigenvalues, so `a = b` needs multiplicity at least two. For a matrix of size `0` or `1` the set is empty and `gap` is the junk value `0`. For `H_n` this occurs only for `n = 0`; for its neutral block it occurs for `n = 0` and for every odd `n`, so bounds on the gap of that block assume `n` even. |
| [`LLA`](../lean/SpinCorrelations/Definitions.lean#L252) | 146-155 | Limited level attraction in full, (1.2), lines 146-155: `C₀` and `ν > 0` do not depend on `n`, and the bound holds for `H_n` and for its restriction to any subinterval `J`, with `C₀^{∣J∣}`. |
| [`cov`](../lean/SpinCorrelations/Definitions.lean#L260) | 207-209 | `Cov_ψ(A,B) = ⟨ψ, ABψ⟩ - ⟨ψ, Aψ⟩⟨ψ, Bψ⟩`. |
| [`IsEigenbasis`](../lean/SpinCorrelations/Definitions.lean#L265) | 209-210 | `ψ` is an orthonormal eigenbasis of `A`: as many orthonormal vectors as the dimension, each an eigenvector with a real eigenvalue. |
| [`IsNeutralEigenbasis`](../lean/SpinCorrelations/Definitions.lean#L272) | 219-220, 253-255 | `ψ` is an orthonormal eigenbasis of the restriction of `A` to the neutral sector. The vectors are kept in the full space, so `cov` applies to them. |
| [`maxAbsCov`](../lean/SpinCorrelations/Definitions.lean#L278) | 241 | `max_ψ ∣Cov_ψ(A,B)∣` over a finite nonempty family of vectors. |
| [`avgAbsCov`](../lean/SpinCorrelations/Definitions.lean#L282) | 247-248 | `∣𝓔∣⁻¹ ∑_ψ ∣Cov_ψ(A,B)∣` over a finite nonempty family of vectors. |
| [`opJ`](../lean/SpinCorrelations/Definitions.lean#L287) | 211-215 | `J`, (1.3), lines 211-215: `J∣+,-⟩ = i∣-,+⟩`, `J∣-,+⟩ = -i∣+,-⟩`, zero on `∣+,+⟩`, `∣-,-⟩`. |
| [`opJAt`](../lean/SpinCorrelations/Definitions.lean#L293) | 217-218 | The translate of `J` to the sites with values `x`, `x + 1`; this is `J_{x+1}` of the paper. |
| [`heisenberg`](../lean/SpinCorrelations/Definitions.lean#L296) | 1685-1686 | The Heisenberg evolution `τ_t(O) = e^{itH} O e^{-itH}`. |
| [`SignVec`](../lean/SpinCorrelations/Definitions.lean#L301) | 480-487 | Sign vectors `s ∈ {-1,1}^m`, with `true = 1`, `false = -1`; the coordinate `s_j` of the paper is the entry with value `j - 1`. |
| [`signFirst`](../lean/SpinCorrelations/Definitions.lean#L304) | 483 | `s^1 = (1,1,…,1)`. |
| [`signLast`](../lean/SpinCorrelations/Definitions.lean#L307) | 483 | `s^D = (1,-1,1,…,1)`. |
| [`signRest`](../lean/SpinCorrelations/Definitions.lean#L311) | 480-484 | The sign vectors with first coordinate `+1` other than `s^1`, `s^D`, in increasing lexicographic order for `-1 < 1`, first coordinate most significant. |
| [`signSeq`](../lean/SpinCorrelations/Definitions.lean#L319) | 480-484 | The enumeration `s^1, …, s^D`, `D = 2^{m-1}`, with the `1`-based index `j` of the paper: `s^1` first, `s^D` last, the others in lexicographic order. Values of `j` outside `1..D` are never used. |
| [`pVec`](../lean/SpinCorrelations/Definitions.lean#L323) | 487-490 | `p_j = 2^{-1/2}(∣s^j⟩ + ∣-s^j⟩)`, (2.2), lines 487-490. |
| [`qVec`](../lean/SpinCorrelations/Definitions.lean#L327) | 487-490 | `q_j = 2^{-1/2}(∣s^j⟩ - ∣-s^j⟩)`, (2.2), lines 487-490. |
| [`opV`](../lean/SpinCorrelations/Definitions.lean#L331) | 492-496 | `V = ∑_{j=1}^{D-1} (∣p_{j+1}⟩⟨q_j∣ + ∣q_j⟩⟨p_{j+1}∣)`, (2.3), lines 492-496. |
| [`signDot`](../lean/SpinCorrelations/Definitions.lean#L336) | 498-508 | The linear form `s · v`. |
| [`opK`](../lean/SpinCorrelations/Definitions.lean#L339) | 498-502 | `K(v,t) = diag_s(s·v) + tV`, (2.4), lines 498-502. |
| [`matM`](../lean/SpinCorrelations/Definitions.lean#L344) | 503-511 | `M = diag(d_1,…,d_D) + tS`, `d_j = s^j·v`, `S_{ij} = 1_{i=j+1}`, (2.5), lines 503-511. Rows and columns are `0`-based: entry `(i,j)` here is entry `(i+1,j+1)` there. |
| [`projP0`](../lean/SpinCorrelations/Definitions.lean#L350) | 512 | `P_0`, the orthogonal projection onto the span of `p_1`, `q_D`. |
| [`sMin`](../lean/SpinCorrelations/Definitions.lean#L355) | 521-529 | `s_min(M)`: the least singular value, i.e. the least square root of an eigenvalue of `M* M`. |
| [`wordLen`](../lean/SpinCorrelations/Definitions.lean#L359) | 570-572 | `k_m = 4m + 10`. |
| [`bridgeDist`](../lean/SpinCorrelations/Definitions.lean#L362) | 570-572 | `𝒟_m = {2^m, …, 2^{m+1} - 1}`. |
| [`wordList`](../lean/SpinCorrelations/Definitions.lean#L365) | 572-578 | The letters of `w_m(s) = (+,+,+,+,-) ∏_j (s_j,-s_j,+,-) (+,-,-,-,-)`, (2.11), lines 572-578. |
| [`word`](../lean/SpinCorrelations/Definitions.lean#L375) | 572-583 | The word `w_m(s)` as a configuration of `k_m` spins. |
| [`wordIso`](../lean/SpinCorrelations/Definitions.lean#L379) | 596-600 | The isometry `∣s⟩ ↦ ∣w_m(s)⟩` onto `𝓚_m`, the span of the `∣w_m(s)⟩`. |
| [`wordOp`](../lean/SpinCorrelations/Definitions.lean#L383) | 603-604 | An operator on `𝓚_m`, extended by zero on the orthogonal complement. |
| [`wordProjAt`](../lean/SpinCorrelations/Definitions.lean#L388) | 602-603 | `P_I` for the word interval `I` of length `k_m` with `a` sites to its left: the projection onto `𝓚_m` on `I`, tensored with the identity elsewhere. |
| [`wordVAt`](../lean/SpinCorrelations/Definitions.lean#L393) | 603-604 | `V_I` for the word interval `I` of length `k_m` with `a` sites to its left: the operator `V` of (2.3) on `𝓚_m`, extended by zero, on `I`, tensored with the identity elsewhere. |
| [`omegaVec`](../lean/SpinCorrelations/Definitions.lean#L397) | 610-613 | `Ω_m = (p_1 ⊗ p_1 + q_D ⊗ q_D)/√2` in `𝓚_m ⊗ 𝓚_m`, (2.12), lines 610-613. |
| [`onEnds`](../lean/SpinCorrelations/Definitions.lean#L404) | 610-614 | `B_ends ⊗ 𝟙_middle` on `ℓ` sites, for `B` on two copies of `k` spins: the ends are the first and the last `k` sites. Used only when the ends are disjoint, `2k ≤ ℓ`. |
| [`wordTerm`](../lean/SpinCorrelations/Definitions.lean#L412) | 604-608 | Rule 1 for words `w_m`: `V_F` if `∣F∣ = ℓ` equals `k_m`, else zero. |
| [`bridgeTerm`](../lean/SpinCorrelations/Definitions.lean#L417) | 609-614 | Rule 2 for words `w_m`, without the factor `λ`: `∣Ω_m⟩⟨Ω_m∣_ends ⊗ 𝟙_middle` if `∣F∣ = ℓ` equals `k_m + r` for some `r ∈ 𝒟`, else zero, (2.12), lines 609-614. |
| [`mainW`](../lean/SpinCorrelations/Definitions.lean#L425) | 604-616 | The interaction `W(λ)`: `W_1 = Z`, `W_2 = Z ⊗ Z`, and for `ℓ > 2` the word term plus `λ` times the bridge term. The sum is over `m ≥ 8`; since `k_m > m`, the terms with `m > ℓ` are zero, and at most one `m` contributes to each rule. |
| [`agreeW`](../lean/SpinCorrelations/Definitions.lean#L435) | 1746-1750 | The variant that agrees up to length `R`: the interactions at different `λ` agree on intervals of length at most `R`, because the bridge term is omitted at those lengths. All words and all longer bridges are kept, so the range is still unbounded; this is not a finite-range model. |
| [`fastWeight`](../lean/SpinCorrelations/Definitions.lean#L444) | 1775-1778 | `w_ℓ = exp(-exp((log ℓ)²))`. |
| [`fastW`](../lean/SpinCorrelations/Definitions.lean#L448) | 1770-1778 | The fast family: only words with `m = j²`, `j ≥ 12`, bridge distances `2^j ≤ r < 2^{j+1}`, and both rules multiplied by `w_ℓ` at lengths `ℓ > 2`. |
| [`siteField`](../lean/SpinCorrelations/Definitions.lean#L457) | 662 | `f_x = h_x + γ ξ_{x}` for the site with value `x`. |
| [`bondCoupling`](../lean/SpinCorrelations/Definitions.lean#L461) | 662 | `b_x = γ² ξ_[x,x+1]` for the sites with values `x`, `x + 1`. |
| [`effField`](../lean/SpinCorrelations/Definitions.lean#L466) | 663-677 | `v_j = f_{a_j} - f_{a_j+1} - b_{a_j-1} - b_{a_j+1}`, (2.16), lines 663-677, for the word interval of length `k_m` with `a` sites to its left. With `j` `0`-based, `a_j` has value `a + 5 + 4j`. |
| [`wordAmplitude`](../lean/SpinCorrelations/Definitions.lean#L475) | 674-677, 1779 | The amplitude `ξ_I` of the word interval `I` of length `k_m` with `a` sites to its left. In (2.16) `t = γ^{k_m} ξ_I`; in the fast family there is the further factor `w_{k_m}`. |
| [`freeW`](../lean/SpinCorrelations/Definitions.lean#L479) | 91-96 | No interaction: `H_n = ∑ₓ h_x Z_x`. |
| [`freeEnergy`](../lean/SpinCorrelations/Definitions.lean#L482) | 91-96, 104-120 | The energy `∑ₓ h_x σ_x` of a spin configuration in the fields alone. |
| [`HasSimpleSpectrum`](../lean/SpinCorrelations/Definitions.lean#L487) | 232 | The spectrum of `A` is simple: no eigenvalue is repeated in the multiset of eigenvalues. |
| [`HasCloseLevels`](../lean/SpinCorrelations/Definitions.lean#L492) | 144-145, 262-264 | `A` has two eigenvalues, counted with multiplicity, at distance less than `δ`. For a matrix of size at least two this is `gap A < δ`; for a `1 × 1` matrix it is false. |
| [`sectorPart`](../lean/SpinCorrelations/Definitions.lean#L496) | 262-264 | The block of `A` on the configurations of magnetization `M`. |
| [`superposition`](../lean/SpinCorrelations/Definitions.lean#L501) | 105-107 | The normalized sum (`plus = true`) or difference of two basis vectors. |
| [`IsSpectralProjection`](../lean/SpinCorrelations/Definitions.lean#L506) | 528 | `P` is the spectral projection of `A` for the set `S` of real numbers: it fixes the eigenvectors with eigenvalue in `S` and annihilates the others. For Hermitian `A` this determines `P`. |
| [`deltaPhi`](../lean/SpinCorrelations/Definitions.lean#L511) | 279-280 | `ΔΦ_I = γ^{∣I∣} ξ_I (W_I(λ) - W_I(0))`. |
| [`QuasiPolynomialSpacingBound`](../lean/SpinCorrelations/Definitions.lean#L517) | 769-776 | The weakened estimate discussed at lines 769-776, in the uniform reading: there are `ν, c₄ > 0` and `v₀ ∈ (0,1)` with `P(g_n < v^n) ≤ v^{ν(1 + c₄ (log n)²)}` for all `n ≥ 1` and all `0 < v ≤ v₀`, with the same constants. This is weaker than `LLA` and is not called LLA. |
| [`WordPlace`](../lean/SpinCorrelations/Definitions.lean#L531) | 569-576, 601-603 | The places `(m, a)` for a word in a chain of `n` sites: `m ≥ 8`, and `a` sites to the left of the word interval of length `k_m`. |
| [`neutralWordSpace`](../lean/SpinCorrelations/Definitions.lean#L535) | 306-311 | The joint eigenspace, within the sector of zero magnetization, of all the projections `P_I`, with the eigenvalue `1` where `e` is `true` and `0` where it is `false`. |
| [`IsMeasurableDiagonalization`](../lean/SpinCorrelations/Definitions.lean#L549) | 159, 363-364, 1007-1038 | `U` is a measurable unitary, depending on the disorder, and `U† H_n U` is almost surely diagonal in the spin basis (DHH Theorem 1). |
| [`CoverCondition`](../lean/SpinCorrelations/Definitions.lean#L558) | 350-356 | The cover condition (1.8), lines 350-356, which is conclusion (i) of DHH Theorem 1: each `B_I` is an event of the disorder `h_x`, `x ∈ I`, and `ξ_J`, `J ⊆ I`, and `P(B_I) ≤ γ^{c∣I∣^α}`. The random set is `𝓡 = coveredSites B`, for every realization. |
| [`IsLocalDecomposition`](../lean/SpinCorrelations/Definitions.lean#L565) | 1057-1120 | For one realization: `O₁`, `O₂` decompose `U O U†` and `U† O U` over the intervals `J ⊇ S`, the terms are supported in `J`, and `∑_{J ⊇ S} γ^{-c∣(J \ S) \ 𝓡∣} max(‖O₁_J‖, ‖O₂_J‖) ≤ C‖O‖` (DHH (1.6)-(1.7)). Values at `J` not containing `S` are irrelevant. |
| [`ConjugationLocality`](../lean/SpinCorrelations/Definitions.lean#L577) | 1057-1120 | Conclusion (ii) of DHH Theorem 1, first sentence: almost surely, for every interval `S` and every operator `O` supported in `S`, both decompositions exist, with the same `𝓡` and `U`. One null set serves all `S` and `O`. |
| [`ConjugationLocalityMeasurable`](../lean/SpinCorrelations/Definitions.lean#L584) | 1113 | Conclusion (ii) of DHH Theorem 1, last sentence: for fixed `O` the terms can be chosen measurably in the disorder. |
| [`DiagonalStructure`](../lean/SpinCorrelations/Definitions.lean#L598) | 1040-1054 | Conclusion (iii) of DHH Theorem 1 (DHH (1.8)-(1.9)): almost surely `U† H_n U = ∑_{x ∉ 𝓡} h_x Z_x + ∑_{J component of 𝓡} D_J + ∑_{I ⊄ 𝓡} E_I`, with measurable, diagonal, self-adjoint terms supported in `J` and `I`, `‖D_J‖ ≤ C∣J∣`, and `sup_x ∑_{I ∋ x, I ⊄ 𝓡} γ^{-c∣I∣} ‖E_I‖ ≤ C`. The two families are indexed by all intervals and used only on the random index sets. |
| [`DHHConclusionsFor`](../lean/SpinCorrelations/Definitions.lean#L617) | 236-238, 927-1120 | All conclusions of DHH Theorem 1 for one chain and given `B` and `U`: the diagonalization and (i), (ii), (iii), with the same `𝓡`, `U` and `c` throughout. |
| [`DHHConclusions`](../lean/SpinCorrelations/Definitions.lean#L628) | 236-238 | The conclusions of DHH Theorem 1 at coupling `γ` with constants `α`, `c`, `C`: for every `n ≥ 1` there are a random set `𝓡` and a measurable unitary `U` with (i), (ii), (iii). As in DHH, `𝓡` and `U` may depend on all the parameters. |
| [`DiagonalStructureOn`](../lean/SpinCorrelations/Definitions.lean#L637) | 1040-1054 | Conclusion (iii) of DHH Theorem 1 with the bounds as printed in lines 1040-1054: the decomposition is that of `DiagonalStructure`, but the bound for the components, `‖D_J‖ ≤ C₁∣J∣`, and the bound for the weighted sums have separate constants, and one decomposition `D`, `E` serves every exponent `c ∈ s`, with the bound `C₂ c`. For `s = {c}` and equal constants this is `DiagonalStructure` (`diagonalStructureOn_singleton`). |
| [`badEvent`](../lean/SpinCorrelations/Definitions.lean#L657) | 937-945 | The events (3.1), lines 937-945: if `∣I∣ = k_m` with `m ≥ 8`, then `B_I = {gap(D_I⁰) < γ^{k_m/2}}`, `D_I⁰ = diag_s(s·v)` with the `v` of (2.16); for all other lengths `B_I = ∅`. The random set of Section 3 is `𝓡 = coveredSites (badEvent γ)`. |
| [`OppositeSides`](../lean/SpinCorrelations/Definitions.lean#L664) | 238-239 | `S` and `T` lie on opposite sides of the interval `K`, in either order. |
| [`consecutivePairs`](../lean/SpinCorrelations/Definitions.lean#L676) | 1166-1167 | The set `𝒫` of pairs `x < y` that are consecutive in `S_A ∪ S_B` and belong to different supports. |
| [`siteDist`](../lean/SpinCorrelations/Definitions.lean#L682) | 1197-1199 | The distance `min ∣x - y∣` between two nonempty sets of sites. For an empty set the value is `0`; it is used only for nonempty sets. |
| [`exampleCount`](../lean/SpinCorrelations/Definitions.lean#L686) | 1202-1204 | The number `M = ⌊n/(k+d)⌋` of word intervals, `k = k_m`. |
| [`exampleX`](../lean/SpinCorrelations/Definitions.lean#L698) | 1204-1207 | `x_i = b_i + 5`, `b_i = 1 + (i-1)(k+d)`, with `i` and the sites counted from `0`. |
| [`exampleY`](../lean/SpinCorrelations/Definitions.lean#L702) | 1204-1207 | `y_i = b_i + 4m + 2`, with `i` and the sites counted from `0`. |
| [`exampleA`](../lean/SpinCorrelations/Definitions.lean#L706) | 1204-1208 | `A_n = ∏_i Z_{x_i}`. |
| [`exampleB`](../lean/SpinCorrelations/Definitions.lean#L709) | 1204-1208 | `B_n = ∏_i Z_{y_i}`. |
| [`rightCharge`](../lean/SpinCorrelations/Definitions.lean#L713) | 1727-1730 | The number of up spins to the right of the cut between the `b`-th and the next site, `N_R = ∑_{x > b} (1 + Z_x)/2`. |
| [`maxChargeTransfer`](../lean/SpinCorrelations/Definitions.lean#L719) | 1727-1730 | The maximal net charge transfer across the cut, `sup_{t, ψ₀} ∣⟨ψ₀, (N_R(t) - N_R(0)) ψ₀⟩∣` over real times and unit vectors, as a value in `[0,∞]` (citing (3) of Jiang, Surace and Motrunich). |
| [`wordZZ`](../lean/SpinCorrelations/Definitions.lean#L732) | 1490-1491 | `Z_{a_1} Z_{a_2}` on a word of length `k_m`, `m ≥ 2`: the letters `s_1`, `s_2` have the offsets `5` and `9`. |
| [`TranslateLocality`](../lean/SpinCorrelations/Definitions.lean#L740) | 364-370, 357-359 | The locality hypothesis (1.9), lines 364-370, literally: almost surely, for every `1 ≤ x < n`, `U† J_x U = ∑_{I ⊇ S_x} A_{x,I}` with `A_{x,I}` supported in `I` and `∑_{I ⊇ S_x} γ^{-c ℓ_n(I \ S_x)} ‖A_{x,I}‖ ≤ C_n`. The site `x + 1` of the paper has the value `x`; `C_n` may be random and may take the value `∞`. Only this conjugation and only the translates of `J` occur. |
| [`coverSeries`](../lean/SpinCorrelations/Definitions.lean#L750) | 383-386 | `ρ = ∑_{j ≥ 1} j γ^{c j^α}`, (1.11), lines 383-386; the term `j = 0` is zero. |
| [`sureCoverEvent`](../lean/SpinCorrelations/Definitions.lean#L754) | 397-403 | The events of lines 397-403, with `u = γ^c`: `{h_x < u}` for `{x}`, `{max(h_x, h_{x+1}) ≥ u}` for `[x,x+1]`, and empty events for all longer intervals. |
| [`obstructionDist`](../lean/SpinCorrelations/Definitions.lean#L759) | 1500 | `r = n - 4⌈log₂ n⌉ - 10`, line 1500; used for large `n`, where the difference is a true one. |
| [`obstructionWordLen`](../lean/SpinCorrelations/Definitions.lean#L762) | 1501 | `k = 4⌊log₂ r⌋ + 10` for this `r`, line 1501. |
| [`middleSites`](../lean/SpinCorrelations/Definitions.lean#L767) | 1504-1506, 1578-1580 | The interval `D_n` strictly between `I_L` and `I_R`, with `h` sites deleted at each end: the sites with values `k + h, …, r - h - 1`. For `h = 0` it is `D_n`, for `h = ⌈A (log n)^{2/α}⌉` it is `Q_n`. |
| [`fieldWindow`](../lean/SpinCorrelations/Definitions.lean#L772) | 685-692, 1330 | `qT/(4m)`, `q = 2^{-12}γ⁸`, `T = γ^{k_m}`: the bound imposed on the `∣v_j∣` in (2.17) in Section 4. |
| [`leftWordEvent`](../lean/SpinCorrelations/Definitions.lean#L777) | 1653-1654 | The event `E_n^-`: `ξ_{I_L} ≥ 3/4` and the field restriction on `I_L = [1,k]`. Empty if `I_L` does not fit in the chain. |
| [`resonanceEvent`](../lean/SpinCorrelations/Definitions.lean#L784) | 1332-1336, 1498-1509 | The event `E_n`: `ξ_{I_L} ∈ [3/4,1]`, `ξ_{I_R} ∈ [1/4,3/8]`, `ξ_F ∈ [1/2,1]` for the hull `F = [1,r+k]`, and both field restrictions. In Lean this is an event of the disorder, not to be confused with an eigenbasis. |
| [`singleEvent`](../lean/SpinCorrelations/Definitions.lean#L795) | 1667-1668 | The family with the single event `E` attached to the interval `[1,L]`, all others empty. |
| [`IsAdmissibleLaw`](../lean/SpinCorrelations/Definitions.lean#L808) | 798-800 | The hypotheses of Proposition 2.2 on the laws of `v` and `t`, literally: the law of `v` has bounded support and a bounded density that is bounded from below by a positive constant near the origin; `t` is positive and bounded above (almost surely). `‖v‖` is the maximum norm. |
| [`formProduct`](../lean/SpinCorrelations/Definitions.lean#L817) | 825-829 | `F(v) = ∏_{j=1}^D ∣s^j · v∣`, `D = 2^{m-1}`, (2.29), lines 825-829. |
