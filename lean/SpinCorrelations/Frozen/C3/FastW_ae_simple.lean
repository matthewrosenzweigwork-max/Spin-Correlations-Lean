module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C3.FastW_ae_simple

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- For the fast family and each fixed `λ ∈ [0,1]` the spectrum is almost surely simple (lines 230-232, 705-717,
1759-1764). -/
theorem fastW_ae_simple {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (n : ℕ) :
    ∀ᵐ ω ∂disorderMeasure n, (hamiltonian (fastW lam) γ ω).charpoly.roots.Nodup :=
  by exact SpinCorrelations.Provider.fastW_ae_simple h0 h1 hγ hγ8 n

end SpinCorrelations

end
