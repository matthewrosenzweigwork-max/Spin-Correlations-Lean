module

public import SpinCorrelations.Lib.Rot.CovRot
public import SpinCorrelations.Lib.Rot.Phase
public import SpinCorrelations.Definitions

/-! The covariance in `U|σ⟩` against the locality hypothesis (1.9): a covariance of modulus at least `1/2` forces
`1/2 ≤ 2 C_n² γ^{c ℓ_n(D)}` (lines 1520-1562). -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {n : ℕ} {γ c : ℝ}

section Expansion

variable {ι κ : Type*} [Fintype ι]

theorem cov_sum_left (ψ : ι → ℂ) (s : Finset κ) (A : κ → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) :
    cov ψ (∑ i ∈ s, A i) B = ∑ i ∈ s, cov ψ (A i) B := by
  simp only [cov, braket, Finset.sum_mul, sum_mulVec, dotProduct_sum, Finset.sum_sub_distrib]

theorem cov_sum_right (ψ : ι → ℂ) (s : Finset κ) (A : Matrix ι ι ℂ) (B : κ → Matrix ι ι ℂ) :
    cov ψ A (∑ i ∈ s, B i) = ∑ i ∈ s, cov ψ A (B i) := by
  simp only [cov, braket, Finset.mul_sum, sum_mulVec, dotProduct_sum, Finset.sum_sub_distrib]

end Expansion

/-- Lines 1536-1537: in a spin basis vector, operators with disjoint supports have covariance `0`. -/
theorem cov_ket_disjoint {S T : Finset (Fin n)} {A B : Op n} (h : Disjoint S T) (hA : SupportedIn S A)
    (hB : SupportedIn T B) (σ : Config n) : cov (ket σ) A B = 0 :=
  cov_ket_eq_zero_of_disjoint h hA hB σ

open Classical in
/-- Lines 1524-1537: the covariance in `U|σ⟩` is that of the conjugated observables in `|σ⟩`; expanding both
conjugated observables, only the pairs of intersecting intervals contribute. -/
theorem cov_mulVec_ket_expand {U J J' : Op n} (hU : U ∈ unitaryGroup (Config n) ℂ) {s s' : Finset (Interval n)}
    {A A' : Interval n → Op n} (hA : ∀ I ∈ s, SupportedIn I.sites (A I)) (hA' : ∀ I ∈ s', SupportedIn I.sites (A' I))
    (hJ : Uᴴ * J * U = ∑ I ∈ s, A I) (hJ' : Uᴴ * J' * U = ∑ I ∈ s', A' I) (σ : Config n) :
    cov (U *ᵥ ket σ) J J' = cov (ket σ) (Uᴴ * J * U) (Uᴴ * J' * U) ∧
      cov (U *ᵥ ket σ) J J' =
        ∑ p ∈ (s ×ˢ s').filter fun p => ¬Disjoint p.1.sites p.2.sites, cov (ket σ) (A p.1) (A' p.2) := by
  have h1 := cov_mulVec (mem_unitaryGroup_iff.1 hU) (ket σ) J J'
  refine ⟨h1, ?_⟩
  rw [h1, hJ, hJ', cov_sum_left, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [cov_sum_right]
  refine Finset.sum_congr rfl fun I' hI' => ?_
  split_ifs with h
  · exact cov_ket_disjoint h (hA I hI) (hA' I' hI') σ
  · rfl

/-- Lines 1539-1544: if `I ⊇ S` and `I' ⊇ S'` intersect and `D` lies strictly between `S` and `S'`, then
`D ⊆ (I \ S) ∪ (I' \ S')`, so `ℓ_n(D) ≤ ℓ_n(I \ S) + ℓ_n(I' \ S')`. -/
theorem uncovered_between_le {S S' I I' : Interval n} {D : Finset (Fin n)} (hD : ∀ y ∈ D, S.last < y ∧ y < S'.first)
    (hI : S.sites ⊆ I.sites) (hI' : S'.sites ⊆ I'.sites) (h : ¬Disjoint I.sites I'.sites) (𝓡 : Finset (Fin n)) :
    D ⊆ (I.sites \ S.sites) ∪ (I'.sites \ S'.sites) ∧
      uncovered 𝓡 D ≤ uncovered 𝓡 (I.sites \ S.sites) + uncovered 𝓡 (I'.sites \ S'.sites) := by
  have h1 : D ⊆ (I.sites \ S.sites) ∪ (I'.sites \ S'.sites) := by
    intro y hy
    have h2 := hD y hy
    rw [Interval.sites_subset] at hI hI'
    rw [Interval.not_disjoint_iff] at h
    simp only [Finset.mem_union, Finset.mem_sdiff, Interval.mem_sites]
    simp only [Fin.lt_def] at h2
    have := S.le
    have := S'.le
    simp only [Fin.le_def] at *
    omega
  refine ⟨h1, ?_⟩
  rw [uncovered, uncovered, uncovered]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  rw [← Finset.union_sdiff_distrib]
  exact Finset.sdiff_subset_sdiff h1 le_rfl

/-- The weighted sum in (1.9). -/
noncomputable def localWeight (γ c : ℝ) (𝓡 : Finset (Fin n)) (S : Interval n) (A : Interval n → Op n) : ℝ :=
  ∑ I : Interval n with S.sites ⊆ I.sites, γ ^ (-(c * (uncovered 𝓡 (I.sites \ S.sites) : ℝ))) * ‖A I‖

theorem localWeight_nonneg (hγ : 0 < γ) (𝓡 : Finset (Fin n)) (S : Interval n) (A : Interval n → Op n) :
    0 ≤ localWeight γ c 𝓡 S A := Finset.sum_nonneg fun _ _ => by positivity

/-- Lines 1545-1557: `|Cov_σ(A,B)| ≤ 2 ‖A‖ ‖B‖`, and the two weighted sums bound the covariance:
`γ^{-c ℓ_n(D)} |Cov_{U|σ⟩}(J, J')| ≤ 2 (∑ γ^{-c ℓ_n(I \ S)} ‖A_I‖) (∑ γ^{-c ℓ_n(I' \ S')} ‖A'_{I'}‖)`. -/
theorem weight_mul_norm_cov_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 ≤ c) {U J J' : Op n}
    (hU : U ∈ unitaryGroup (Config n) ℂ) {S S' : Interval n} {D : Finset (Fin n)}
    (hD : ∀ y ∈ D, S.last < y ∧ y < S'.first) (𝓡 : Finset (Fin n)) {A A' : Interval n → Op n}
    (hA : ∀ I : Interval n, S.sites ⊆ I.sites → SupportedIn I.sites (A I))
    (hA' : ∀ I : Interval n, S'.sites ⊆ I.sites → SupportedIn I.sites (A' I))
    (hJ : Uᴴ * J * U = ∑ I : Interval n with S.sites ⊆ I.sites, A I)
    (hJ' : Uᴴ * J' * U = ∑ I : Interval n with S'.sites ⊆ I.sites, A' I) (σ : Config n) :
    γ ^ (-(c * (uncovered 𝓡 D : ℝ))) * ‖cov (U *ᵥ ket σ) J J'‖ ≤
      2 * localWeight γ c 𝓡 S A * localWeight γ c 𝓡 S' A' := by
  classical
  rw [(cov_mulVec_ket_expand hU (fun I hI => hA I (Finset.mem_filter.1 hI).2)
    (fun I hI => hA' I (Finset.mem_filter.1 hI).2) hJ hJ' σ).2]
  have hk : braket (ket σ) (ket σ) = 1 := by rw [braket_ket]; simp
  calc _ ≤ γ ^ (-(c * (uncovered 𝓡 D : ℝ))) * ∑ p ∈ ((Finset.univ.filter fun I : Interval n => S.sites ⊆ I.sites) ×ˢ
          Finset.univ.filter fun I : Interval n => S'.sites ⊆ I.sites).filter
            fun p => ¬Disjoint p.1.sites p.2.sites, 2 * (‖A p.1‖ * ‖A' p.2‖) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_cov_le hk _ _))
          (by positivity)
    _ ≤ ∑ p ∈ ((Finset.univ.filter fun I : Interval n => S.sites ⊆ I.sites) ×ˢ
          Finset.univ.filter fun I : Interval n => S'.sites ⊆ I.sites).filter
            fun p => ¬Disjoint p.1.sites p.2.sites,
          2 * (γ ^ (-(c * (uncovered 𝓡 (p.1.sites \ S.sites) : ℝ))) * ‖A p.1‖) *
            (γ ^ (-(c * (uncovered 𝓡 (p.2.sites \ S'.sites) : ℝ))) * ‖A' p.2‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        have h1 := (uncovered_between_le hD hp.1.1 hp.1.2 hp.2 𝓡).2
        have h2 : γ ^ (-(c * (uncovered 𝓡 D : ℝ))) ≤ γ ^ (-(c * (uncovered 𝓡 (p.1.sites \ S.sites) : ℝ))) *
            γ ^ (-(c * (uncovered 𝓡 (p.2.sites \ S'.sites) : ℝ))) := by
          rw [← Real.rpow_add hγ]
          refine Real.rpow_le_rpow_of_exponent_ge hγ hγ1 ?_
          have h3 : (uncovered 𝓡 D : ℝ) ≤ uncovered 𝓡 (p.1.sites \ S.sites) + uncovered 𝓡 (p.2.sites \ S'.sites) := by
            exact_mod_cast h1
          nlinarith [mul_le_mul_of_nonneg_left h3 hc]
        calc _ ≤ (γ ^ (-(c * (uncovered 𝓡 (p.1.sites \ S.sites) : ℝ))) *
              γ ^ (-(c * (uncovered 𝓡 (p.2.sites \ S'.sites) : ℝ)))) * (2 * (‖A p.1‖ * ‖A' p.2‖)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by ring
    _ ≤ ∑ p ∈ (Finset.univ.filter fun I : Interval n => S.sites ⊆ I.sites) ×ˢ
          Finset.univ.filter fun I : Interval n => S'.sites ⊆ I.sites,
          2 * (γ ^ (-(c * (uncovered 𝓡 (p.1.sites \ S.sites) : ℝ))) * ‖A p.1‖) *
            (γ ^ (-(c * (uncovered 𝓡 (p.2.sites \ S'.sites) : ℝ))) * ‖A' p.2‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = _ := by
        rw [Finset.sum_product, localWeight, localWeight, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun I' _ => by ring

/-- Lines 1522-1523: almost surely the unit eigenvectors are the vectors `U|σ⟩` up to phases. The simplicity of the
spectrum is a premise here; `ae_hasSimpleSpectrum_aux` supplies it for every interaction. -/
theorem IsMeasurableDiagonalization.ae_eigenvector {W : Interaction} {U : Disorder n → Op n}
    (hU : IsMeasurableDiagonalization W γ U)
    (hs : ∀ᵐ ω ∂disorderMeasure n, HasSimpleSpectrum (hamiltonian W γ ω)) :
    ∀ᵐ ω ∂disorderMeasure n, ∀ v : Config n → ℂ, braket v v = 1 → (∃ E : ℝ, hamiltonian W γ ω *ᵥ v = (E : ℂ) • v) →
      ∃ (σ : Config n) (z : ℂ), star z * z = 1 ∧ v = z • (U ω *ᵥ ket σ) := by
  filter_upwards [hs, hU.isDiag] with ω h1 h2 v hv hE
  exact exists_eq_smul_mulVec_ket h1 (hU.unitary ω) h2 hv hE

end SpinCorrelations
