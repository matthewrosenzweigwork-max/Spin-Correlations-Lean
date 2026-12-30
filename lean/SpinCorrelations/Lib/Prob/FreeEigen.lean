module

public import SpinCorrelations.Lib.Prob.DiagonalChain
public import SpinCorrelations.Definitions

/-! # Without interactions the eigenvectors are almost surely the vectors of the spin basis -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix

/-- Almost surely all diagonal entries of `H_n` are different, for every interaction. -/
theorem ae_injective_energies (W : Interaction) (γ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂disorderMeasure n, Function.Injective fun σ : Config n => hamiltonian W γ ω σ σ := by
  have h : ∀ p : {p : Config n × Config n // p.1 ≠ p.2}, ∀ᵐ ω ∂disorderMeasure n,
      hamiltonian W γ ω p.1.1 p.1.1 ≠ hamiltonian W γ ω p.1.2 p.1.2 := by
    intro p
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    refine (measure_mono fun ω hω => ?_).trans (prob_close_energies_le W γ p.2 ε.2)
    have : hamiltonian W γ ω p.1.1 p.1.1 = hamiltonian W γ ω p.1.2 p.1.2 := not_not.1 hω
    rw [Set.mem_ofPred_eq, this, sub_self, norm_zero]
    exact_mod_cast hε
  filter_upwards [ae_all_iff.2 h] with ω hω σ τ hst
  by_contra hne
  exact hω ⟨(σ, τ), hne⟩ hst

/-- A normalized eigenvector of a diagonal matrix with different entries is a phase times a basis vector. -/
theorem eigenvector_diagonal_eq_ket {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℂ}
    (hd : Function.Injective d) {ψ : ι → ℂ} (h1 : braket ψ ψ = 1) {E : ℂ}
    (hE : diagonal d *ᵥ ψ = E • ψ) : ∃ (i : ι) (c : ℂ), ‖c‖ = 1 ∧ ψ = c • ket i := by
  have hk : ∀ i, ψ i ≠ 0 → d i = E := fun i hi => by
    have := congrFun hE i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hi this
  obtain ⟨i, hi⟩ : ∃ i, ψ i ≠ 0 := by
    by_contra h
    push Not at h
    simp [braket, dotProduct, h] at h1
  have hψ : ψ = ψ i • ket i := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [ket]
    · have : ψ j = 0 := by
        by_contra h0
        exact hj (hd ((hk j h0).trans (hk i hi).symm))
      simp [ket, hj, this]
  refine ⟨i, ψ i, ?_, hψ⟩
  rw [hψ] at h1
  simp only [braket, ket, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h1
  have h2 : ((‖ψ i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have h3 : ‖ψ i‖ ^ 2 = 1 := by exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3

/-- Lines 94-95. Without interactions, almost surely the levels are simple and every normalized
eigenvector is a phase times a vector of the spin basis. -/
theorem ae_free_eigenvector (γ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂disorderMeasure n, ∀ ψ : Config n → ℂ, braket ψ ψ = 1 →
      (∃ E : ℝ, hamiltonian freeW γ ω *ᵥ ψ = (E : ℂ) • ψ) →
        ∃ (σ : Config n) (c : ℂ), ‖c‖ = 1 ∧ ψ = c • ket σ := by
  filter_upwards [ae_injective_energies freeW γ n] with ω hω ψ h1 ⟨E, hE⟩
  rw [hamiltonian_eq_diagonal (W := freeW) (fun ℓ => isDiag_zero) γ ω] at hE
  exact eigenvector_diagonal_eq_ket hω h1 hE

/-- Lines 95-96. In a phase times a basis vector `⟨AB⟩ = ⟨A⟩⟨B⟩` for observables with disjoint
supports. -/
theorem cov_ket_eq_zero {n : ℕ} (σ : Config n) {c : ℂ} (hc : ‖c‖ = 1) {S T : Finset (Fin n)} {A B : Op n}
    (hST : Disjoint S T) (hA : SupportedIn S A) (hB : SupportedIn T B) : cov (c • ket σ) A B = 0 := by
  have hcc : star c * c = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]; simp
  have key : ∀ M : Op n, braket (c • ket σ) (M *ᵥ (c • ket σ)) = M σ σ := by
    intro M
    rw [mulVec_smul, braket, ket, mulVec_single_one, star_smul, smul_dotProduct, dotProduct_smul,
      ← Pi.single_star, star_one, single_one_dotProduct, smul_smul, hcc, one_smul]
    rfl
  rw [cov, key, key, key, Matrix.mul_apply, Finset.sum_eq_single σ, sub_self]
  · intro τ _ hτ
    obtain ⟨A', rfl⟩ := hA
    obtain ⟨B', rfl⟩ := hB
    by_cases h1 : ∀ x, x ∉ S → σ x = τ x
    · by_cases h2 : ∀ x, x ∉ T → τ x = σ x
      · refine absurd (funext fun x => ?_) hτ
        by_cases hx : x ∈ S
        · exact h2 x (Finset.disjoint_left.1 hST hx)
        · exact (h1 x hx).symm
      · simp [onSites, h2]
    · simp [onSites, h1]
  · simp

end SpinCorrelations

end
