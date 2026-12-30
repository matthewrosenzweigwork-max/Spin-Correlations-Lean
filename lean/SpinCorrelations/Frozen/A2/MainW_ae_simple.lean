module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.MainW_ae_simple

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Assertion (1), first half: for each fixed `λ ∈ [0,1]` the spectrum is almost surely simple
(lines 230-233). -/
theorem mainW_ae_simple {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (n : ℕ) : ∀ᵐ ω ∂disorderMeasure n, HasSimpleSpectrum (hamiltonian (mainW lam) γ ω) :=
  by exact SpinCorrelations.Provider.mainW_ae_simple h0 h1 hγ hγ8 n

end SpinCorrelations

end
