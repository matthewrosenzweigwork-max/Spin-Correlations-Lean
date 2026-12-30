module

public import SpinCorrelations.Lib.Chain.WordObs
public import SpinCorrelations.Definitions

/-! # `Z_{a_1} Z_{a_2}` in the vector `Ω_m` (lines 1490-1491) -/

@[expose] public section

namespace SpinCorrelations

open Matrix Kronecker

/-- The product vector `φ ⊗ ψ`. -/
def prodVec {ι κ : Type*} (φ : ι → ℂ) (ψ : κ → ℂ) : ι × κ → ℂ := fun x => φ x.1 * ψ x.2

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem kronecker_mulVec_prodVec (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (φ : ι → ℂ) (ψ : κ → ℂ) :
    (A ⊗ₖ B) *ᵥ prodVec φ ψ = prodVec (A *ᵥ φ) (B *ᵥ ψ) := by
  funext x
  simp only [mulVec, dotProduct, prodVec, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem braket_prodVec (φ φ' : ι → ℂ) (ψ ψ' : κ → ℂ) :
    braket (prodVec φ ψ) (prodVec φ' ψ') = braket φ φ' * braket ψ ψ' := by
  simp only [braket, dotProduct, prodVec, Pi.star_apply, star_mul', Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

end

variable {m : ℕ}

theorem braket_wordIso (φ ψ : SignVec m → ℂ) : braket (wordIso m *ᵥ φ) (wordIso m *ᵥ ψ) = braket φ ψ := by
  unfold braket
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, wordIso_isometry, one_mulVec]

theorem omegaVec_eq (m : ℕ) : omegaVec m = ((√2 : ℝ) : ℂ)⁻¹ •
    (prodVec (wordIso m *ᵥ pVec m 1) (wordIso m *ᵥ pVec m 1) +
      prodVec (wordIso m *ᵥ qVec m (2 ^ (m - 1))) (wordIso m *ᵥ qVec m (2 ^ (m - 1)))) := rfl

/-- Lines 1490-1491, on the words. -/
theorem wordZZ_mulVec (hm : 2 ≤ m) : wordZZ m hm *ᵥ (wordIso m *ᵥ pVec m 1) = wordIso m *ᵥ pVec m 1 ∧
    wordZZ m hm *ᵥ (wordIso m *ᵥ qVec m (2 ^ (m - 1))) = -(wordIso m *ᵥ qVec m (2 ^ (m - 1))) := by
  obtain ⟨h1, h2⟩ := signZZ_mulVec hm
  rw [mulVec_mulVec, mulVec_mulVec, wordZZ_mul_wordIso, ← mulVec_mulVec, ← mulVec_mulVec, h1, h2, mulVec_neg]
  exact ⟨rfl, rfl⟩

/-- Line 1491: `(z ⊗ 1)Ω = (1 ⊗ z)Ω = (p_1 ⊗ p_1 - q_D ⊗ q_D)/√2` is orthogonal to `Ω`, and `(z ⊗ z)Ω = Ω`; so the covariance is
one. -/
theorem wordZZ_cov (hm : 2 ≤ m) :
    braket (omegaVec m) (omegaVec m) = 1 ∧
      braket (omegaVec m) ((wordZZ m hm ⊗ₖ (1 : Op (wordLen m))) *ᵥ omegaVec m) = 0 ∧
      braket (omegaVec m) (((1 : Op (wordLen m)) ⊗ₖ wordZZ m hm) *ᵥ omegaVec m) = 0 ∧
      cov (omegaVec m) (wordZZ m hm ⊗ₖ (1 : Op (wordLen m))) ((1 : Op (wordLen m)) ⊗ₖ wordZZ m hm) = 1 := by
  have hD : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have hm1 : 1 ≤ m := by omega
  obtain ⟨h1, h2⟩ := wordZZ_mulVec hm
  set P := wordIso m *ᵥ pVec m 1 with hP
  set Q := wordIso m *ᵥ qVec m (2 ^ (m - 1)) with hQ
  have hPP : braket P P = 1 := by rw [hP, braket_wordIso, braket_pVec_pVec hm1 ⟨le_rfl, hD⟩ ⟨le_rfl, hD⟩, ite_eq_left rfl]
  have hQQ : braket Q Q = 1 := by rw [hQ, braket_wordIso, braket_qVec_qVec hm1 ⟨hD, le_rfl⟩ ⟨hD, le_rfl⟩, ite_eq_left rfl]
  have hPQ : braket P Q = 0 := by rw [hP, hQ, braket_wordIso, braket_pVec_qVec hm1 ⟨le_rfl, hD⟩ ⟨hD, le_rfl⟩]
  have hQP : braket Q P = 0 := by rw [hP, hQ, braket_wordIso, braket_qVec_pVec hm1 ⟨hD, le_rfl⟩ ⟨le_rfl, hD⟩]
  have hneg : ∀ φ ψ : Config (wordLen m) → ℂ, prodVec (-φ) ψ = -prodVec φ ψ ∧ prodVec φ (-ψ) = -prodVec φ ψ :=
    fun φ ψ => ⟨funext fun x => neg_mul _ _, funext fun x => mul_neg _ _⟩
  set Ω' : Config (wordLen m) × Config (wordLen m) → ℂ := ((√2 : ℝ) : ℂ)⁻¹ • (prodVec P P - prodVec Q Q) with hΩ'
  have hA : (wordZZ m hm ⊗ₖ (1 : Op (wordLen m))) *ᵥ omegaVec m = Ω' := by
    rw [omegaVec_eq, mulVec_smul, mulVec_add, kronecker_mulVec_prodVec, kronecker_mulVec_prodVec, one_mulVec, one_mulVec,
      h1, h2, (hneg _ _).1, ← sub_eq_add_neg]
  have hB : ((1 : Op (wordLen m)) ⊗ₖ wordZZ m hm) *ᵥ omegaVec m = Ω' := by
    rw [omegaVec_eq, mulVec_smul, mulVec_add, kronecker_mulVec_prodVec, kronecker_mulVec_prodVec, one_mulVec, one_mulVec,
      h1, h2, (hneg _ _).2, ← sub_eq_add_neg]
  have hA' : (wordZZ m hm ⊗ₖ (1 : Op (wordLen m))) *ᵥ Ω' = omegaVec m := by
    rw [omegaVec_eq, hΩ', mulVec_smul, mulVec_sub, kronecker_mulVec_prodVec, kronecker_mulVec_prodVec, one_mulVec, one_mulVec,
      h1, h2, (hneg _ _).1, sub_neg_eq_add]
  have hn : braket (omegaVec m) (omegaVec m) = 1 := by
    rw [omegaVec_eq, braket_smul_left, braket_smul_right, star_sqrt_two_inv, ← mul_assoc, sqrt_two_inv_mul]
    simp only [braket_add_left, braket_add_right, braket_prodVec, ← hP, ← hQ, hPP, hQQ, hPQ, hQP]
    norm_num
  have h0 : braket (omegaVec m) Ω' = 0 := by
    rw [omegaVec_eq, hΩ', braket_smul_left, braket_smul_right]
    simp only [braket_add_left, braket_sub_right, braket_prodVec, ← hP, ← hQ, hPP, hQQ, hPQ, hQP]
    norm_num
  refine ⟨hn, by rw [hA, h0], by rw [hB, h0], ?_⟩
  unfold cov
  rw [← mulVec_mulVec, hB, hA, h0, hA', hn]
  norm_num

end SpinCorrelations

end
