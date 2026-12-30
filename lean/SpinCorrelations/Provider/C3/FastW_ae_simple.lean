module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.FastSpacing

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.fastW_ae_simple`. -/
theorem Provider.fastW_ae_simple {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (n : ℕ) :
    ∀ᵐ ω ∂disorderMeasure n, (hamiltonian (fastW lam) γ ω).charpoly.roots.Nodup := by
  exact fast_ae_simple lam γ n

end SpinCorrelations

end

