module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.Eight_le_log
public import SpinCorrelations.Provider.C3.AgreeW_correlation
public import SpinCorrelations.Provider.C3.AgreeW_exceeds_stretched
public import SpinCorrelations.Frozen.C3.One_le_log_sq
public import SpinCorrelations.Provider.C3.FastW_correlation
public import SpinCorrelations.Provider.C3.FastW_exceeds_stretched

/-! Lower bounds for correlations: the variant that agrees up to a given length, and the fast family. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Lines 1748-1750: (1.6), with the same constant `27`, holds for the variant as soon as `k + r > R`,
`k = 4⌊log₂ r⌋ + 10`; also in the neutral sector. Here `y = x - 1` is the value of the site `x`, and
`[x-9, x+r+k-10] ⊆ [1,n]`. -/
theorem agreeW_correlation (R : ℕ) {lam γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ} (hr : 256 ≤ r)
    (hlam : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam) (h1 : lam ≤ 1)
    (hR : R < 4 * Nat.log 2 r + 10 + r) {n y : ℕ} (hy : 9 ≤ y)
    (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9) :
    (∀ ψ : Disorder n → Config n → Config n → ℂ,
      (∀ ω, IsEigenbasis (hamiltonian (agreeW R lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) ∧
    (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
      (∀ ω, IsNeutralEigenbasis (hamiltonian (agreeW R lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) :=
  by exact SpinCorrelations.Provider.agreeW_correlation R hγ hγ8 hr hlam h1 hR hy hfit

/-- For the variant that agrees up to length `R` and fixed `λ ∈ (0,1]`, the average over the eigenstates exceeds every
stretched exponential `C' exp(-c' r^α)`, `α > 0`, at all sufficiently large distances `r`, for all `n`, `x` with
`[x-9, x+r+k-10] ⊆ [1,n]`, `k = 4⌊log₂ r⌋ + 10`, and all choices of eigenbases (lines 270-277, 1746-1750). -/
theorem agreeW_exceeds_stretched (R : ℕ) {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∀ C' c' α : ℝ, 0 < C' → 0 < c' → 0 < α →
      ∃ (r₀ : ℕ) (hr₀ : 256 ≤ r₀), ∀ (r : ℕ) (hr' : r₀ ≤ r) (n y : ℕ) (hy : 9 ≤ y)
        (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9),
        ∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian (agreeW R lam) γ ω) (ψ ω)) →
        ENNReal.ofReal (C' * Real.exp (-(c' * (r : ℝ) ^ α))) <
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
            (opJAt n y (by have := eight_le_log (hr₀.trans hr'); omega))
            (opJAt n (y + r) (by have := eight_le_log (hr₀.trans hr'); omega))) ∂disorderMeasure n :=
  by exact SpinCorrelations.Provider.agreeW_exceeds_stretched R h0 h1 hγ hγ8

/-- Correlation bound for the fast family (lines 1759-1767, 1785-1821): for every `C > 4`, `λ ∈ (0,1]` and
`γ ≤ 1/8` there is `r₀` such that for all `r ≥ r₀`, with `k = 4⌊log₂ r⌋² + 10`, and all `n`, `x` with
`[x-9, x+r+k-10] ⊆ [1,n]`, the expected average is at least `exp[-exp(C (log log r)²)]`; also in the neutral
sector. `4096 ≤ r₀` only makes the positions well typed. -/
theorem fastW_correlation {C lam γ : ℝ} (hC : 4 < C) (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) :
    ∃ (r₀ : ℕ) (hr₀ : 4096 ≤ r₀), ∀ (r : ℕ) (hr' : r₀ ≤ r) (n y : ℕ) (hy : 9 ≤ y)
      (hfit : y + r + (4 * Nat.log 2 r ^ 2 + 10) ≤ n + 9),
      (∀ ψ : Disorder n → Config n → Config n → ℂ,
        (∀ ω, IsEigenbasis (hamiltonian (fastW lam) γ ω) (ψ ω)) →
          AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
            (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) (disorderMeasure n) ∧
          ENNReal.ofReal (Real.exp (-Real.exp (C * Real.log (Real.log r) ^ 2))) ≤
            ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
              (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) ∂disorderMeasure n) ∧
      (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
        (∀ ω, IsNeutralEigenbasis (hamiltonian (fastW lam) γ ω) (ψ ω)) →
          AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
            (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) (disorderMeasure n) ∧
          ENNReal.ofReal (Real.exp (-Real.exp (C * Real.log (Real.log r) ^ 2))) ≤
            ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
              (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) ∂disorderMeasure n) :=
  by exact SpinCorrelations.Provider.fastW_correlation hC h0 h1 hγ hγ8

/-- For the fast family and fixed `λ ∈ (0,1]`, the average over the eigenstates exceeds every stretched exponential
`C' exp(-c' r^α)`, `α > 0`, at all sufficiently large distances `r`, for all `n`, `x` with
`[x-9, x+r+k-10] ⊆ [1,n]`, `k = 4⌊log₂ r⌋² + 10`, and all choices of eigenbases (lines 1759-1767). -/
theorem fastW_exceeds_stretched {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∀ C' c' α : ℝ, 0 < C' → 0 < c' → 0 < α →
      ∃ (r₀ : ℕ) (hr₀ : 4096 ≤ r₀), ∀ (r : ℕ) (hr' : r₀ ≤ r) (n y : ℕ) (hy : 9 ≤ y)
        (hfit : y + r + (4 * Nat.log 2 r ^ 2 + 10) ≤ n + 9),
        ∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian (fastW lam) γ ω) (ψ ω)) →
        ENNReal.ofReal (C' * Real.exp (-(c' * (r : ℝ) ^ α))) <
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
            (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
            (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) ∂disorderMeasure n :=
  by exact SpinCorrelations.Provider.fastW_exceeds_stretched h0 h1 hγ hγ8

end SpinCorrelations

end
