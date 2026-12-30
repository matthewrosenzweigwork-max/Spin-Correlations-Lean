module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.SimpleSpectrum

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.mainW_ae_simple`. -/
theorem Provider.mainW_ae_simple {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (n : ℕ) : ∀ᵐ ω ∂disorderMeasure n, HasSimpleSpectrum (hamiltonian (mainW lam) γ ω) := by
  exact ae_hasSimpleSpectrum_aux (mainW lam) γ n

end SpinCorrelations

end

