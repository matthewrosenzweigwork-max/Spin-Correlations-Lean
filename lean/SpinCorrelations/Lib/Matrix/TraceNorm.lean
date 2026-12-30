module

public import SpinCorrelations.Lib.Matrix.CentralCov

/-! The trace norm in lines 1229-1237: duality with contractions, and its value for a difference of two rank-one projections. -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace norm `‖A‖₁`: the sum of the singular values, `∑ √(eigenvalues of A†A)`. -/
noncomputable def traceNorm (A : Matrix ι ι ℂ) : ℝ := ∑ i, √((isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- The trace in an orthonormal eigenbasis of a Hermitian matrix. -/
theorem trace_eq_sum_braket {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (X : Matrix ι ι ℂ) :
    X.trace = ∑ i, braket ⇑(hB.eigenvectorBasis i) (X *ᵥ ⇑(hB.eigenvectorBasis i)) := by
  set U := (hB.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have h1 : U * star U = 1 := mem_unitaryGroup_iff.1 hB.eigenvectorUnitary.2
  have h2 : X.trace = (star U * (X * U)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [h2]
  rfl

/-- `‖A e_i‖² = y_i` for the eigenvectors `e_i` of `A†A`. -/
theorem vnorm_sq_mulVec_eigenvector (A : Matrix ι ι ℂ) (i : ι) :
    vnorm (A *ᵥ ⇑((isHermitian_conjTranspose_mul_self A).eigenvectorBasis i)) ^ 2 = (isHermitian_conjTranspose_mul_self A).eigenvalues i := by
  have hB := isHermitian_conjTranspose_mul_self A
  have h1 : braket (A *ᵥ ⇑(hB.eigenvectorBasis i)) (A *ᵥ ⇑(hB.eigenvectorBasis i)) = (hB.eigenvalues i : ℂ) := by
    have h2 : braket (A *ᵥ ⇑(hB.eigenvectorBasis i)) (A *ᵥ ⇑(hB.eigenvectorBasis i)) =
        braket ⇑(hB.eigenvectorBasis i) ((Aᴴ * A) *ᵥ ⇑(hB.eigenvectorBasis i)) := by
      rw [← mulVec_mulVec]; unfold braket; rw [star_mulVec]; exact (dotProduct_mulVec _ _ _).symm
    rw [h2, mulVec_eigenvectorBasis_ofReal hB i, braket_smul_right, braket_eigenvectorBasis, ite_eq_left rfl, mul_one]
  rw [braket_self_vnorm] at h1
  exact_mod_cast h1

/-- Trace duality, line 1234: `|tr(ZA)| ≤ ‖A‖₁` for `‖Z‖ ≤ 1`. -/
theorem norm_trace_mul_le {Z : Matrix ι ι ℂ} (hZ : ‖Z‖ ≤ 1) (A : Matrix ι ι ℂ) : ‖(Z * A).trace‖ ≤ traceNorm A := by
  have hB := isHermitian_conjTranspose_mul_self A
  rw [trace_eq_sum_braket hB]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 : vnorm ⇑(hB.eigenvectorBasis i) = 1 := vnorm_of_unit ((braket_eigenvectorBasis hB i i).trans (ite_eq_left rfl))
  rw [← vnorm_sq_mulVec_eigenvector A i, Real.sqrt_sq (vnorm_nonneg _), ← mulVec_mulVec]
  refine (norm_braket_le _ _).trans ?_
  rw [h1, one_mul]
  exact (vnorm_mulVec_le Z _).trans (mul_le_of_le_one_left (vnorm_nonneg _) hZ)

/-- If `B = A†A` satisfies `B² = s²B`, `s ≥ 0`, and `tr B = 2s²`, then `‖A‖₁ = 2s`: the singular values are `0` or `s`. -/
theorem traceNorm_eq_two_mul {A : Matrix ι ι ℂ} {s : ℝ} (hs : 0 ≤ s) (h1 : Aᴴ * A * (Aᴴ * A) = ((s ^ 2 : ℝ) : ℂ) • (Aᴴ * A))
    (h2 : (Aᴴ * A).trace = ((2 * s ^ 2 : ℝ) : ℂ)) : traceNorm A = 2 * s := by
  have hB := isHermitian_conjTranspose_mul_self A
  have hy : ∀ i, hB.eigenvalues i = 0 ∨ hB.eigenvalues i = s ^ 2 := fun i => by
    have h3 := congrArg (fun X => braket ⇑(hB.eigenvectorBasis i) (X *ᵥ ⇑(hB.eigenvectorBasis i))) h1
    simp only [← mulVec_mulVec _ (Aᴴ * A) (Aᴴ * A), smul_mulVec, mulVec_eigenvectorBasis_ofReal hB i, mulVec_smul, braket_smul_right,
      braket_eigenvectorBasis, ite_true, mul_one] at h3
    have h4 : hB.eigenvalues i * hB.eigenvalues i = s ^ 2 * hB.eigenvalues i := by exact_mod_cast h3
    rcases eq_or_ne (hB.eigenvalues i) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (mul_right_cancel₀ h h4)
  have h5 : ∑ i, hB.eigenvalues i = 2 * s ^ 2 := by
    have h6 := trace_eq_sum_braket hB (Aᴴ * A)
    simp only [mulVec_eigenvectorBasis_ofReal hB, braket_smul_right, braket_eigenvectorBasis, ite_true, mul_one] at h6
    rw [h2, ← Complex.ofReal_sum] at h6
    exact (Complex.ofReal_injective h6).symm
  have h7 : s * traceNorm A = 2 * s ^ 2 := by
    rw [← h5, traceNorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hy i with h | h
    · rw [h, Real.sqrt_zero, mul_zero]
    · rw [h, Real.sqrt_sq hs, sq]
  rcases hs.eq_or_lt with h | h
  · subst h
    unfold traceNorm
    rw [mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hy i with h | h
    · rw [h, Real.sqrt_zero]
    · rw [h]; simp
  · exact mul_left_cancel₀ h.ne' (by rw [h7]; ring)

/-- `‖ |a⟩⟨a| - |b⟩⟨b| ‖₁ = 2√(1-|⟨a,b⟩|²)` for unit vectors, in the form `s² = 1 - |⟨a,b⟩|²`, `s ≥ 0`. -/
theorem traceNorm_ketbra_sub_ketbra {a b : ι → ℂ} (ha : braket a a = 1) (hb : braket b b = 1) {s : ℝ} (hs : 0 ≤ s)
    (h : s ^ 2 = 1 - ‖braket a b‖ ^ 2) : traceNorm (ketbra a a - ketbra b b) = 2 * s := by
  have hc : braket a b * braket b a = ((1 - s ^ 2 : ℝ) : ℂ) := by
    rw [← star_braket a b, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; congr 1; linarith
  have hc' : braket b a * braket a b = ((1 - s ^ 2 : ℝ) : ℂ) := by rw [mul_comm]; exact hc
  have hA : (ketbra a a - ketbra b b)ᴴ = ketbra a a - ketbra b b := by rw [conjTranspose_sub, ketbra_conjTranspose, ketbra_conjTranspose]
  have e2 : (ketbra a a - ketbra b b) * (ketbra a a - ketbra b b) =
      ketbra a a + ketbra b b - braket a b • ketbra a b - braket b a • ketbra b a := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, ketbra_mul_ketbra, ha, hb, one_smul]
    abel
  have e3 : (ketbra a a - ketbra b b) * (ketbra a a - ketbra b b) * (ketbra a a - ketbra b b) =
      ((s ^ 2 : ℝ) : ℂ) • (ketbra a a - ketbra b b) := by
    rw [e2]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, ketbra_mul_ketbra, ha, hb, one_smul, smul_smul, hc, hc']
    push_cast
    module
  refine traceNorm_eq_two_mul hs ?_ ?_
  · rw [hA, ← Matrix.mul_assoc, e3, Matrix.smul_mul]
  · rw [hA, e2]
    have ht : ∀ x y : ι → ℂ, (ketbra x y).trace = braket y x := fun x y => by
      unfold ketbra braket; rw [trace_vecMulVec, dotProduct_comm]
    rw [trace_sub, trace_sub, trace_add, trace_smul, trace_smul, ht, ht, ht, ht, ha, hb, smul_eq_mul, smul_eq_mul, hc, hc']
    push_cast; ring

/-- Lines 1229-1237 as printed, the counterpart of `norm_expectation_le`: for a unit vector `φ` with `P₀φ ≠ 0`, `φ₀ = P₀φ/‖P₀φ‖`, and a contraction `Z` with
`P₀ZP₀ = 0`: `⟨φ,Zφ⟩ = tr(Z(|φ⟩⟨φ| - |φ₀⟩⟨φ₀|))`, `|⟨φ,Zφ⟩| ≤ ‖ |φ⟩⟨φ| - |φ₀⟩⟨φ₀| ‖₁ = 2‖(1-P₀)φ‖`. -/
theorem expectation_traceNorm {P : Matrix ι ι ℂ} (hP : IsStarProjection P) {φ : ι → ℂ} (hφ : braket φ φ = 1) (h0 : P *ᵥ φ ≠ 0) {Z : Matrix ι ι ℂ}
    (hZ : ‖Z‖ ≤ 1) (hPZ : P * Z * P = 0) :
    let φ₀ := ((vnorm (P *ᵥ φ))⁻¹ : ℂ) • (P *ᵥ φ)
    braket φ₀ φ₀ = 1 ∧ braket φ (Z *ᵥ φ) = (Z * (ketbra φ φ - ketbra φ₀ φ₀)).trace ∧
      ‖braket φ (Z *ᵥ φ)‖ ≤ traceNorm (ketbra φ φ - ketbra φ₀ φ₀) ∧
      traceNorm (ketbra φ φ - ketbra φ₀ φ₀) = 2 * vnorm ((1 - P) *ᵥ φ) := by
  intro φ₀
  obtain ⟨-, -, h3⟩ := unit_split hP hφ
  have hN : vnorm (P *ᵥ φ) ≠ 0 := fun h => h0 (vnorm_eq_zero h)
  have hN' : ((vnorm (P *ᵥ φ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN
  have hst : star ((vnorm (P *ᵥ φ) : ℂ)⁻¹) = (vnorm (P *ᵥ φ) : ℂ)⁻¹ := by rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have h1 : braket φ₀ φ₀ = 1 := by
    simp only [φ₀]
    rw [braket_smul_left, braket_smul_right, hst, braket_self_vnorm]
    push_cast; field_simp
  have h2 : braket φ φ₀ = (vnorm (P *ᵥ φ) : ℂ) := by
    have h4 : braket φ (P *ᵥ φ) = braket (P *ᵥ φ) (P *ᵥ φ) := by
      rw [braket_mulVec_of_isHermitian hP.isSelfAdjoint, mulVec_mulVec, hP.isIdempotentElem.eq]
    simp only [φ₀]
    rw [braket_smul_right, h4, braket_self_vnorm]
    push_cast; field_simp
  have h4 : braket φ₀ (Z *ᵥ φ₀) = 0 := by
    have h5 : braket (P *ᵥ φ) (Z *ᵥ (P *ᵥ φ)) = 0 := by
      rw [braket_mulVec_of_isHermitian hP.isSelfAdjoint, mulVec_mulVec, mulVec_mulVec, hPZ, zero_mulVec]; simp [braket]
    simp only [φ₀]
    rw [mulVec_smul, braket_smul_left, braket_smul_right, h5, mul_zero, mul_zero]
  have ht : ∀ x : ι → ℂ, (Z * ketbra x x).trace = braket x (Z *ᵥ x) := fun x => by
    unfold ketbra braket; rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have h5 : braket φ (Z *ᵥ φ) = (Z * (ketbra φ φ - ketbra φ₀ φ₀)).trace := by rw [Matrix.mul_sub, trace_sub, ht, ht, h4, sub_zero]
  refine ⟨h1, h5, by rw [h5]; exact norm_trace_mul_le hZ _, traceNorm_ketbra_sub_ketbra hφ h1 (vnorm_nonneg _) ?_⟩
  rw [h2, Complex.norm_real, Real.norm_of_nonneg (vnorm_nonneg _)]; linarith

end SpinCorrelations

end
