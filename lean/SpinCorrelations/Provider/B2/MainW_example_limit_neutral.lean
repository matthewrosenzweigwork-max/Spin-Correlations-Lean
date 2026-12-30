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

/-- Proof of `SpinCorrelations.mainW_example_limit_neutral`. -/
theorem Provider.mainW_example_limit_neutral {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) {m d : ℕ} (hd : 1 ≤ d) (hm : 8 ≤ m) (hmd : d ≤ 4 * m - 4)
    (ψ : ∀ n : ℕ, Disorder n → NeutralConfig n → Config n → ℂ)
    (hψ : ∀ n, Even n → ∀ ω, IsNeutralEigenbasis (hamiltonian (mainW lam) γ ω) (ψ n ω)) :
    (∀ n, Even n → AEMeasurable (fun ω => maxAbsCov (ψ n ω) (exampleA n m d) (exampleB n m d))
      (disorderMeasure n)) ∧
      Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal
          (maxAbsCov (ψ n ω) (exampleA n m d) (exampleB n m d)) ∂disorderMeasure n)
        (atTop ⊓ 𝓟 {n | Even n}) (𝓝 1) := by
  exact ⟨fun n hn => ((aemeasurable_cov_hamiltonian (fun ℓ => by rw [mainW_eq]; exact ((mainFamily lam).toW_symmetry ℓ).1.isHermitian) γ (exampleA n m d) (exampleB n m d)).2 (ψ n) (hψ n hn)).1,
    (tendsto_example (fun _ => lam) hγ hγ8 hd hm hmd).2 ψ fun n hn ω => by have h := hψ n hn ω; rw [mainW_eq] at h; exact h⟩

end SpinCorrelations

end
