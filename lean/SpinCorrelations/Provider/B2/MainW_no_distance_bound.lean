module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Rot.ExampleDistance

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.mainW_no_distance_bound`. -/
theorem Provider.mainW_no_distance_bound {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) :
    ¬ ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ S T : Finset (Fin n), S.Nonempty → T.Nonempty → Disjoint S T →
        ∀ A B : Op n, SupportedIn S A → SupportedIn T B → ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
          ∀ ψ : Disorder n → Config n → Config n → ℂ,
            (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
              ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
                ENNReal.ofReal (f (siteDist S T)) := by
  rw [mainW_eq]
  exact not_exists_distance_bound (fun _ => lam) hγ hγ8

end SpinCorrelations

end
