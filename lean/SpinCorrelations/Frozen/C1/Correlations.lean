module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.Eight_le_log
public import SpinCorrelations.Provider.C1.MainW_correlation
public import SpinCorrelations.Provider.C1.MainW_correlation_small_lam
public import SpinCorrelations.Provider.C1.MainW_resonant_fraction
public import SpinCorrelations.Provider.C1.MainW_exceeds_stretched
public import SpinCorrelations.Provider.C1.MainW_exceeds_stretched_neutral

/-! Lower bounds for correlations: the main family. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Theorem 1.1 (3), (1.6) with `C = 27`, for the defined family, also in the sector of zero magnetization (lines
243-255). Let `0 < γ ≤ 1/8`, `r ≥ 256`, `2^{14-3r} ≤ λ ≤ 1`, `k = 4⌊log₂ r⌋ + 10` and `[x-9, x+r+k-10] ⊆ [1,n]`;
here `y = x - 1` is the value of the site `x`. For every choice of eigenbases the average of
`|Cov_ψ(J_x, J_{x+r})|` over the basis is a.e. measurable, and its expectation is at least
`exp[-27(1 + |log γ|)(log r)²]`. -/
theorem mainW_correlation {lam γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ} (hr : 256 ≤ r)
    (hlam : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam) (h1 : lam ≤ 1) {n y : ℕ} (hy : 9 ≤ y)
    (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9) :
    (∀ ψ : Disorder n → Config n → Config n → ℂ,
      (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) ∧
    (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
      (∀ ω, IsNeutralEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) :=
  by exact SpinCorrelations.Provider.mainW_correlation hγ hγ8 hr hlam h1 hy hfit

/-- Lines 1482-1488: for `0 < λ < 2^{14-3r}` the expected average of `|Cov_ψ(J_x, J_{x+r})|` is at least
`(λ 2^{3r-14})^{2m/(D-1)} exp[-27(1 + |log γ|)(log r)²]`, `m = ⌊log₂ r⌋`, `D = 2^{m-1}`: the bound (1.6) with an
additional factor. The same holds in the sector of zero magnetization. -/
theorem mainW_correlation_small_lam {lam γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ}
    (hr : 256 ≤ r) (h0 : 0 < lam) (hlam : lam < (2 : ℝ) ^ (14 - 3 * (r : ℤ))) {n y : ℕ} (hy : 9 ≤ y)
    (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9) :
    (∀ ψ : Disorder n → Config n → Config n → ℂ,
      (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal ((lam * (2 : ℝ) ^ (3 * (r : ℤ) - 14)) ^
            (2 * (Nat.log 2 r : ℝ) / (2 ^ (Nat.log 2 r - 1) - 1)) *
              Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) ∧
    (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
      (∀ ω, IsNeutralEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal ((lam * (2 : ℝ) ^ (3 * (r : ℤ) - 14)) ^
            (2 * (Nat.log 2 r : ℝ) / (2 ^ (Nat.log 2 r - 1) - 1)) *
              Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) :=
  by exact SpinCorrelations.Provider.mainW_correlation_small_lam hγ hγ8 hr h0 hlam hy hfit

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory

/-- Lines 285-287, a remark in the introduction: the contribution exhibited in (1.6) comes from a rare event
`E` and, on `E`, from a fraction of order `r^{-8}` of the eigenstates. With `m = ⌊log₂ r⌋` and `w = qT/(4m)`
(`fieldWindow`), `2^{-6} w^{2m} ≤ P(E) ≤ 2^{-6} (2w)^{2m}`, and almost surely on `E` at least a fraction
`2^{-21} r^{-8}` of any eigenbasis has `|Cov_ψ(J_x, J_{x+r})| ≥ 1/2`. "Of order" is read as this lower bound; no
upper bound for the number of such eigenstates is claimed. -/
theorem mainW_resonant_fraction {lam γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ} (hr : 256 ≤ r)
    (hlam : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam) (h1 : lam ≤ 1) {n y : ℕ} (hy : 9 ≤ y)
    (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9) :
    ∃ E : Set (Disorder n), MeasurableSet E ∧
      (2 : ℝ)⁻¹ ^ 6 * fieldWindow γ (Nat.log 2 r) ^ (2 * Nat.log 2 r) ≤ (disorderMeasure n).real E ∧
      (disorderMeasure n).real E ≤
        (2 : ℝ)⁻¹ ^ 6 * (2 * fieldWindow γ (Nat.log 2 r)) ^ (2 * Nat.log 2 r) ∧
      ∀ ψ : Disorder n → Config n → Config n → ℂ,
        (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
          ∀ᵐ ω ∂disorderMeasure n, ω ∈ E →
            ((2 : ℝ) ^ 21 * (r : ℝ) ^ 8)⁻¹ * 2 ^ n ≤
              (Nat.card {i : Config n // 1 / 2 ≤ ‖cov (ψ ω i)
                (opJAt n y (by have := eight_le_log hr; omega))
                (opJAt n (y + r) (by have := eight_le_log hr; omega))‖} : ℝ) :=
  by exact SpinCorrelations.Provider.mainW_resonant_fraction hγ hγ8 hr hlam h1 hy hfit

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- For every fixed `λ ∈ (0,1]` the average over the eigenstates exceeds every stretched exponential
`C' exp(-c' r^α)`, `α > 0`, at all sufficiently large distances `r`, for all `n`, `x` with
`[x-9, x+r+k-10] ⊆ [1,n]`, `k = 4⌊log₂ r⌋ + 10`, and all choices of eigenbases (lines 270-277). -/
theorem mainW_exceeds_stretched {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∀ C' c' α : ℝ, 0 < C' → 0 < c' → 0 < α →
      ∃ (r₀ : ℕ) (hr₀ : 256 ≤ r₀), ∀ (r : ℕ) (hr' : r₀ ≤ r) (n y : ℕ) (hy : 9 ≤ y)
        (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9),
        ∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
        ENNReal.ofReal (C' * Real.exp (-(c' * (r : ℝ) ^ α))) <
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
            (opJAt n y (by have := eight_le_log (hr₀.trans hr'); omega))
            (opJAt n (y + r) (by have := eight_le_log (hr₀.trans hr'); omega))) ∂disorderMeasure n :=
  by exact SpinCorrelations.Provider.mainW_exceeds_stretched h0 h1 hγ hγ8

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory

/-- Abstract, lines 74-77: for every fixed `λ ∈ (0,1]` every stretched exponential bound fails for translates of
`J`, "even upon replacing the maximum by the average over all eigenstates of zero magnetization". For even `n`
that average exceeds `C' exp(-c' r^α)` at all sufficiently large distances `r`, for all `n`, `x` with
`[x-9, x+r+k-10] ⊆ [1,n]`, `k = 4⌊log₂ r⌋ + 10`, and all choices of neutral eigenbases. The full-space form is
`mainW_exceeds_stretched`. -/
theorem mainW_exceeds_stretched_neutral {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) :
    ∀ C' c' α : ℝ, 0 < C' → 0 < c' → 0 < α →
      ∃ (r₀ : ℕ) (hr₀ : 256 ≤ r₀), ∀ (r : ℕ) (hr' : r₀ ≤ r) (n y : ℕ) (hy : 9 ≤ y)
        (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9), Even n →
        ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
          (∀ ω, IsNeutralEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
          ENNReal.ofReal (C' * Real.exp (-(c' * (r : ℝ) ^ α))) <
            ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
              (opJAt n y (by have := eight_le_log (hr₀.trans hr'); omega))
              (opJAt n (y + r) (by have := eight_le_log (hr₀.trans hr'); omega))) ∂disorderMeasure n :=
  by exact SpinCorrelations.Provider.mainW_exceeds_stretched_neutral h0 h1 hγ hγ8

end SpinCorrelations

end
