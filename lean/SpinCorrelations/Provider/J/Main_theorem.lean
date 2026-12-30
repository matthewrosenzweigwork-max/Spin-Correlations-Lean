module

public import SpinCorrelations.Frozen.A2.MainW_family
public import SpinCorrelations.Frozen.A2.MainW_ae_simple
public import SpinCorrelations.Frozen.A2.MainW_small_gap
public import SpinCorrelations.Frozen.A2.MainW_small_gap_neutral
public import SpinCorrelations.Frozen.B1.MainW_quasilocal_diagonalization
public import SpinCorrelations.Frozen.B1.MainW_cov_decay
public import SpinCorrelations.Frozen.B1.MainW_cov_decay_neutral
public import SpinCorrelations.Frozen.C1.Correlations
public import SpinCorrelations.Basis.J
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.Eight_le_log

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.main_theorem`. -/
theorem Provider.main_theorem :
    ∃ W : ℝ → Interaction,
      -- affine in λ ∈ [0,1]; independence of n and γ is the order of the quantifiers
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ, 1 ≤ ℓ →
        W lam ℓ = ((1 - lam : ℝ) : ℂ) • W 0 ℓ + (lam : ℂ) • W 1 ℓ) ∧
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ, 1 ≤ ℓ →
        IsRealSymm (W lam ℓ) ∧ ‖W lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (W lam ℓ)) ∧
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → W lam 1 = pauliZ 0 ∧ W lam 2 = pauliZ 0 * pauliZ 1) ∧
      ∃ C : ℝ,  -- the numerical constant of the DHH conclusions only
        ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 →
          -- (1)
          (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
            (∀ n : ℕ, ∀ᵐ ω ∂disorderMeasure n, HasSimpleSpectrum (hamiltonian (W lam) γ ω)) ∧
            ∀ (a : ℝ) (n : ℕ), 0 < a → 129 ≤ n →
              Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
                (disorderMeasure n).real {ω | gap (hamiltonian (W lam) γ ω) < Real.exp (-(a * n))} ∧
              (Even n →
                Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
                  (disorderMeasure n).real
                    {ω | gap (neutralPart (hamiltonian (W lam) γ ω)) < Real.exp (-(a * n))})) ∧
          -- (2)
          (∀ n : ℕ, 1 ≤ n → ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
            ∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (W 0) γ α (1 / 6) C B U) ∧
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
          -- (3), with y = x - 1 and k = 4⌊log₂ r⌋ + 10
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
  exact ⟨mainW, fun lam _ _ ℓ _ => mainW_family.1 lam ℓ, fun lam h0 h1 ℓ _ => mainW_family.2.1 lam h0 h1 ℓ,
    fun lam _ _ => mainW_family.2.2 lam, 2.001, fun γ hγ hγ8 =>
    ⟨fun lam h0 h1 => ⟨fun n => mainW_ae_simple h0 h1 hγ hγ8 n, fun _ _ ha hn =>
        ⟨mainW_small_gap h0 h1 hγ hγ8 ha hn, fun he => mainW_small_gap_neutral h0 h1 hγ hγ8 ha hn he⟩⟩,
      fun _ hn => ⟨badEvent γ, mainW_quasilocal_diagonalization hγ hγ8 hn⟩,
      fun _ I _ _ _ _ hST hA hB hA1 hB1 =>
        ⟨fun ψ hψ => mainW_cov_decay hγ hγ8 I hST hA hB hA1 hB1 ψ hψ,
          fun he ψ hψ => mainW_cov_decay_neutral hγ hγ8 he I hST hA hB hA1 hB1 ψ hψ⟩,
      fun _ hr _ hlam h1 _ _ hy hfit => mainW_correlation hγ hγ8 hr hlam h1 hy hfit⟩⟩

end SpinCorrelations

end
