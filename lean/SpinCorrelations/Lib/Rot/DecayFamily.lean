module

public import SpinCorrelations.Lib.Rot.ChainForm
public import SpinCorrelations.Lib.Rot.Interleaved
public import SpinCorrelations.Lib.Matrix.CovMeasurable
public import SpinCorrelations.Definitions

/-! Decay of the covariances for a word family without bridges, from a given `FibreRotation`, in both sectors. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} (F : WordFamily) (Φ : FibreRotation) {γ : ℝ} {S T : Finset (Fin n)} {A B : Op n}

include Φ in
/-- (1.5) for a family without bridges and any family of unit eigenvectors, so for the full and for the neutral basis. -/
theorem WordFamily.lintegral_maxAbsCov_le (hb : ∀ ℓ, F.bridgeWt ℓ = 0) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    {K : Interval n} (hK : OppositeSides K S T) (hA : SupportedIn S A) (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1)
    (hB1 : ‖B‖ ≤ 1) {κ : Type*} (ψ : Disorder n → κ → Config n → ℂ)
    (hψ : ∀ ω i, braket (ψ ω i) (ψ ω i) = 1 ∧ ∃ E : ℝ, hamiltonian F.toW γ ω *ᵥ ψ ω i = (E : ℂ) • ψ ω i) :
    ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤ ENNReal.ofReal (γ ^ ((K.len : ℝ) / 6)) :=
  SpinCorrelations.lintegral_maxAbsCov_le hγ hγ8
    (fun I => disorderSigma_le _ _ (measurableSet_badEvent γ I)) (fun I _ => prob_badEvent_le_third hγ hγ8 I)
    (F.rotation_near Φ hγ hγ8) (F.ae_eigenvectorsRotated Φ hb hγ.le) hK hA hB hA1 hB1 ψ hψ

include Φ in
/-- (3.26) for a family without bridges and any family of unit eigenvectors. -/
theorem WordFamily.lintegral_maxAbsCov_le_pairs (hb : ∀ ℓ, F.bridgeWt ℓ = 0) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hST : Disjoint S T) (hA : SupportedIn S A) (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1)
    (hB1 : ‖B‖ ≤ 1) {κ : Type*} (ψ : Disorder n → κ → Config n → ℂ)
    (hψ : ∀ ω i, braket (ψ ω i) (ψ ω i) = 1 ∧ ∃ E : ℝ, hamiltonian F.toW γ ω *ᵥ ψ ω i = (E : ℂ) • ψ ω i) :
    ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
      ENNReal.ofReal (∑ p ∈ consecutivePairs S T, γ ^ ((((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) / 6)) :=
  SpinCorrelations.lintegral_maxAbsCov_le_pairs hγ hγ8
    (fun I => disorderSigma_le _ _ (measurableSet_badEvent γ I)) (fun I _ => prob_badEvent_le_third hγ hγ8 I)
    (F.rotation_near Φ hγ hγ8) (F.ae_eigenvectorsRotated Φ hb hγ.le) hST hA hB hA1 hB1 ψ hψ

theorem IsEigenbasis.unit {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {ψ : ι → ι → ℂ}
    (h : IsEigenbasis H ψ) (i : ι) : braket (ψ i) (ψ i) = 1 ∧ ∃ E : ℝ, H *ᵥ ψ i = (E : ℂ) • ψ i :=
  ⟨by simpa using h.orthonormal i i, h.eigenvector i⟩

theorem IsNeutralEigenbasis.unit {H : Op n} {ψ : NeutralConfig n → Config n → ℂ}
    (h : IsNeutralEigenbasis H ψ) (i : NeutralConfig n) : braket (ψ i) (ψ i) = 1 ∧ ∃ E : ℝ, H *ᵥ ψ i = (E : ℂ) • ψ i :=
  ⟨by simpa using h.orthonormal i i, h.eigenvector i⟩

theorem measurable_hamiltonian_matrix (W : Interaction) (γ : ℝ) :
    Measurable fun ω : Disorder n => hamiltonian W γ ω :=
  measurable_pi_iff.2 fun σ => measurable_pi_iff.2 fun τ => measurable_hamiltonian_apply W γ σ τ

/-- Lines 1125-1126, 1144-1146, for every interaction whose Hamiltonian is Hermitian: `max_ψ |Cov_ψ(A,B)|` is a.e.
measurable for every choice of eigenbasis, measurable or not. -/
theorem aemeasurable_maxAbsCov {W : Interaction} (hH : ∀ ω : Disorder n, (hamiltonian W γ ω).IsHermitian)
    {ψ : Disorder n → Config n → Config n → ℂ} (hψ : ∀ ω, IsEigenbasis (hamiltonian W γ ω) (ψ ω)) (A B : Op n) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) :=
  (aemeasurable_cov_eigenbasis (measurable_hamiltonian_matrix W γ) hH (ae_hasSimpleSpectrum_aux W γ n) hψ A B).1

/-- The same in the neutral sector. -/
theorem aemeasurable_maxAbsCov_neutral {W : Interaction} (hH : ∀ ω : Disorder n, (hamiltonian W γ ω).IsHermitian)
    {ψ : Disorder n → NeutralConfig n → Config n → ℂ} (hψ : ∀ ω, IsNeutralEigenbasis (hamiltonian W γ ω) (ψ ω))
    (A B : Op n) : AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) :=
  (aemeasurable_cov_neutralEigenbasis (measurable_hamiltonian_matrix W γ) hH (ae_hasSimpleSpectrum_aux W γ n) hψ A B).1

end SpinCorrelations
