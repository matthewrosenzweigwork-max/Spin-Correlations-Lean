module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

/-! Elementary bounds for covariances in a unit vector. -/

@[expose] public section

namespace SpinCorrelations

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem braket_eq_inner (φ ψ : ι → ℂ) :
    braket φ ψ = inner ℂ (toLp 2 φ : EuclideanSpace ℂ ι) (toLp 2 ψ) := by
  rw [EuclideanSpace.inner_toLp_toLp, braket, dotProduct_comm]

omit [DecidableEq ι] in
theorem norm_toLp_of_unit {ψ : ι → ℂ} (h : braket ψ ψ = 1) :
    ‖(toLp 2 ψ : EuclideanSpace ℂ ι)‖ = 1 := by
  rw [braket_eq_inner, inner_self_eq_norm_sq_to_K] at h
  have : ‖(toLp 2 ψ : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa using h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

theorem norm_braket_mulVec_le (φ ψ : ι → ℂ) (A : Matrix ι ι ℂ) :
    ‖braket φ (A *ᵥ ψ)‖ ≤ ‖A‖ * ‖(toLp 2 φ : EuclideanSpace ℂ ι)‖ *
      ‖(toLp 2 ψ : EuclideanSpace ℂ ι)‖ := by
  rw [braket_eq_inner]
  refine (norm_inner_le_norm _ _).trans ?_
  have := Matrix.l2_opNorm_mulVec A (toLp 2 ψ : EuclideanSpace ℂ ι)
  calc _ ≤ ‖(toLp 2 φ : EuclideanSpace ℂ ι)‖ * (‖A‖ * ‖(toLp 2 ψ : EuclideanSpace ℂ ι)‖) :=
        mul_le_mul_of_nonneg_left (by simpa using this) (norm_nonneg _)
    _ = _ := by ring

theorem norm_braket_le_of_unit {ψ : ι → ℂ} (h : braket ψ ψ = 1) (A : Matrix ι ι ℂ) :
    ‖braket ψ (A *ᵥ ψ)‖ ≤ ‖A‖ := by
  simpa [norm_toLp_of_unit h] using norm_braket_mulVec_le ψ ψ A

/-- `|Cov_ψ(A,B)| ≤ 2 ‖A‖ ‖B‖` in a unit vector. -/
theorem norm_cov_le {ψ : ι → ℂ} (h : braket ψ ψ = 1) (A B : Matrix ι ι ℂ) :
    ‖cov ψ A B‖ ≤ 2 * (‖A‖ * ‖B‖) := by
  have h1 := (norm_braket_le_of_unit h (A * B)).trans (norm_mul_le A B)
  have h2 : ‖braket ψ (A *ᵥ ψ) * braket ψ (B *ᵥ ψ)‖ ≤ ‖A‖ * ‖B‖ := by
    rw [norm_mul]
    exact mul_le_mul (norm_braket_le_of_unit h A) (norm_braket_le_of_unit h B) (norm_nonneg _)
      (norm_nonneg _)
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- Lines 1141-1142: `|Cov_ψ(A,B)| ≤ 2` for contractions `A`, `B` and a unit vector. -/
theorem norm_cov_le_two {ψ : ι → ℂ} (h : braket ψ ψ = 1) {A B : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) : ‖cov ψ A B‖ ≤ 2 := by
  have := norm_cov_le h A B
  have := mul_le_mul hA hB (norm_nonneg B) zero_le_one
  linarith

/-- `Cov_ψ(A,B)` is the inner product of the centred vectors. -/
theorem cov_eq_centred {ψ : ι → ℂ} (h : braket ψ ψ = 1) (A B : Matrix ι ι ℂ) :
    cov ψ A B = braket ((Aᴴ - (star (braket ψ (A *ᵥ ψ))) • 1) *ᵥ ψ)
      ((B - (braket ψ (B *ᵥ ψ)) • 1) *ᵥ ψ) := by
  have e (C : Matrix ι ι ℂ) (v : ι → ℂ) : braket (C *ᵥ ψ) v = braket ψ (Cᴴ *ᵥ v) := by
    simp [braket, star_mulVec, dotProduct_mulVec]
  rw [e]
  simp only [cov, ← mulVec_mulVec, conjTranspose_sub, conjTranspose_conjTranspose,
    conjTranspose_smul, conjTranspose_one, star_star, sub_mulVec, smul_mulVec, one_mulVec,
    mulVec_sub, mulVec_smul]
  simp only [braket, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h ⊢
  rw [h]
  ring

omit [DecidableEq ι] in
/-- A phase does not change a covariance. -/
theorem cov_smul {c : ℂ} (hc : star c * c = 1) (ψ : ι → ℂ) (A B : Matrix ι ι ℂ) :
    cov (c • ψ) A B = cov ψ A B := by
  have e (C : Matrix ι ι ℂ) : braket (c • ψ) (C *ᵥ (c • ψ)) = braket ψ (C *ᵥ ψ) := by
    simp only [braket, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul,
      mul_comm c, hc, one_smul]
  simp only [cov, e]

/-- Covariances in `U φ` are covariances in `φ` of the conjugated observables. -/
theorem cov_mulVec {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (φ : ι → ℂ) (A B : Matrix ι ι ℂ) :
    cov (U *ᵥ φ) A B = cov φ (Uᴴ * A * U) (Uᴴ * B * U) := by
  have e (C : Matrix ι ι ℂ) : braket (U *ᵥ φ) (C *ᵥ (U *ᵥ φ)) = braket φ ((Uᴴ * C * U) *ᵥ φ) := by
    simp [braket, star_mulVec, dotProduct_mulVec, vecMul_vecMul, mulVec_mulVec, Matrix.mul_assoc]
  have e2 : Uᴴ * A * U * (Uᴴ * B * U) = Uᴴ * (A * B) * U := by
    calc _ = Uᴴ * A * (U * Uᴴ) * B * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp only [Matrix.mul_assoc, Matrix.mul_one]
  simp only [cov, e, e2]

end SpinCorrelations
