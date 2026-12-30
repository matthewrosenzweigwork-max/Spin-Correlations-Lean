module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.Ae_hasSimpleSpectrum

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- For every interaction the spectrum of `H_n` is almost surely simple (lines 174-176, 705-717). -/
theorem ae_hasSimpleSpectrum {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂disorderMeasure n, HasSimpleSpectrum (hamiltonian W γ ω) :=
  by exact SpinCorrelations.Provider.ae_hasSimpleSpectrum hW γ n

end SpinCorrelations

end
