module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Rot.ExampleLimit
public import SpinCorrelations.Lib.Matrix.CovHamiltonian
public import SpinCorrelations.Lib.Chain.WellFormed

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.mainW_example_limit`. -/
theorem Provider.mainW_example_limit {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) {m d : ℕ} (hd : 1 ≤ d) (hm : 8 ≤ m) (hmd : d ≤ 4 * m - 4)
    (ψ : ∀ n : ℕ, Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ n ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ n ω)) :
    (∀ n, AEMeasurable (fun ω => maxAbsCov (ψ n ω) (exampleA n m d) (exampleB n m d))
      (disorderMeasure n)) ∧
      Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal
          (maxAbsCov (ψ n ω) (exampleA n m d) (exampleB n m d)) ∂disorderMeasure n)
        atTop (𝓝 1) := by
  exact ⟨fun n => ((aemeasurable_cov_hamiltonian (fun ℓ => by rw [mainW_eq]; exact ((mainFamily lam).toW_symmetry ℓ).1.isHermitian) γ (exampleA n m d) (exampleB n m d)).1 (ψ n) (hψ n)).1,
    (tendsto_example (fun _ => lam) hγ hγ8 hd hm hmd).1 ψ fun n ω => by have h := hψ n ω; rw [mainW_eq] at h; exact h⟩

end SpinCorrelations

end
