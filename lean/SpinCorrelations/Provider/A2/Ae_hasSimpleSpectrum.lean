module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.SimpleSpectrum

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.ae_hasSimpleSpectrum`. -/
theorem Provider.ae_hasSimpleSpectrum {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂disorderMeasure n, HasSimpleSpectrum (hamiltonian W γ ω) := by
  exact ae_hasSimpleSpectrum_aux W γ n

end SpinCorrelations

end

