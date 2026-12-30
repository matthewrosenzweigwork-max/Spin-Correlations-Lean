module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.MainW_not_stretched_clustering

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- For every fixed `λ ∈ (0,1]` the bound of DHH, Corollary 2, (1.12), `E max_ψ |Cov_ψ(A,B)| ≤ C ‖A‖ ‖B‖
γ^{c'|K|^α}` for all observables supported on opposite sides of an interval `K`, fails for all `C`, `c'`,
`α > 0`, even with the maximum replaced by the average (lines 273-277). -/
theorem mainW_not_stretched_clustering {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (ψ : ∀ n : ℕ, Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ n ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ n ω))
    {C c' α : ℝ} (hc : 0 < c') (hα : 0 < α) :
    (¬ ∀ (n : ℕ) (K : Interval n) (S T : Finset (Fin n)) (A B : Op n), OppositeSides K S T →
      SupportedIn S A → SupportedIn T B →
        ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ n ω) A B) ∂disorderMeasure n ≤
          ENNReal.ofReal (C * ‖A‖ * ‖B‖ * γ ^ (c' * (K.len : ℝ) ^ α))) ∧
    ¬ ∀ (n : ℕ) (K : Interval n) (S T : Finset (Fin n)) (A B : Op n), OppositeSides K S T →
      SupportedIn S A → SupportedIn T B →
        ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ n ω) A B) ∂disorderMeasure n ≤
          ENNReal.ofReal (C * ‖A‖ * ‖B‖ * γ ^ (c' * (K.len : ℝ) ^ α)) :=
  by exact SpinCorrelations.Provider.mainW_not_stretched_clustering h0 h1 hγ hγ8 ψ hψ hc hα

end SpinCorrelations

end
