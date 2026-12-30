module

public import SpinCorrelations.Basis.J
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.Eight_le_log
public import SpinCorrelations.Frozen.J.Main_theorem

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.main_theorem_printed`. -/
theorem Provider.main_theorem_printed :
    ∃ W : ℝ → Interaction,
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ, 1 ≤ ℓ →
        W lam ℓ = ((1 - lam : ℝ) : ℂ) • W 0 ℓ + (lam : ℂ) • W 1 ℓ) ∧
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ, 1 ≤ ℓ →
        IsRealSymm (W lam ℓ) ∧ ‖W lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (W lam ℓ)) ∧
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → W lam 1 = pauliZ 0 ∧ W lam 2 = pauliZ 0 * pauliZ 1) ∧
      ∃ C : ℝ,
        ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 →
          (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
            (∀ n : ℕ, ∀ᵐ ω ∂disorderMeasure n, HasSimpleSpectrum (hamiltonian (W lam) γ ω)) ∧
            ∀ (a : ℝ) (n : ℕ), 0 < a → 129 ≤ n →
              Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
                (disorderMeasure n).real {ω | gap (hamiltonian (W lam) γ ω) < Real.exp (-(a * n))} ∧
              (Even n →
                Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
                  (disorderMeasure n).real
                    {ω | gap (neutralPart (hamiltonian (W lam) γ ω)) < Real.exp (-(a * n))})) ∧
          (∀ α : ℝ, 0 < α → α < 1 → DHHConclusions (W 0) γ α (1 / 6) C) ∧
          (∀ (n : ℕ) (I : Interval n) (S T : Finset (Fin n)) (A B : Op n),
            OppositeSides I S T →
            SupportedIn S A → SupportedIn T B → ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
            (∀ ψ : Disorder n → Config n → Config n → ℂ,
              (∀ ω, IsEigenbasis (hamiltonian (W 0) γ ω) (ψ ω)) →
              AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
              ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
                ENNReal.ofReal (γ ^ ((I.len : ℝ) / 6))) ∧
            (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
              (∀ ω, IsNeutralEigenbasis (hamiltonian (W 0) γ ω) (ψ ω)) →
              AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
              ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
                ENNReal.ofReal (γ ^ ((I.len : ℝ) / 6)))) ∧
          ∀ (r : ℕ) (hr : 256 ≤ r) (lam : ℝ), (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam → lam ≤ 1 →
            ∀ (n y : ℕ) (hy : 9 ≤ y) (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9),
              (∀ ψ : Disorder n → Config n → Config n → ℂ,
                (∀ ω, IsEigenbasis (hamiltonian (W lam) γ ω) (ψ ω)) →
                AEMeasurable (fun ω => avgAbsCov (ψ ω)
                  (opJAt n y (by have := eight_le_log hr; omega))
                  (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
                ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
                  ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
                    (opJAt n y (by have := eight_le_log hr; omega))
                    (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) ∧
              (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
                (∀ ω, IsNeutralEigenbasis (hamiltonian (W lam) γ ω) (ψ ω)) →
                AEMeasurable (fun ω => avgAbsCov (ψ ω)
                  (opJAt n y (by have := eight_le_log hr; omega))
                  (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
                ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
                  ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
                    (opJAt n y (by have := eight_le_log hr; omega))
                    (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) := by
  obtain ⟨W, h1, h2, h3, C, h⟩ := main_theorem
  refine ⟨W, h1, h2, h3, C, fun γ hγ hγ8 => ?_⟩
  obtain ⟨hexp, hdhh, hrest⟩ := h γ hγ hγ8
  refine ⟨hexp, fun α h0 h1 n hn => ?_, hrest⟩
  obtain ⟨B, U, hBU⟩ := hdhh n hn
  exact ⟨B, U, hBU α h0 h1⟩

end SpinCorrelations

end
