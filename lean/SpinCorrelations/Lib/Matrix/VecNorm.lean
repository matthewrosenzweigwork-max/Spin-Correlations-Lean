module

public import SpinCorrelations.Lib.Matrix.Doublet
public import SpinCorrelations.Lib.Matrix.GramSchmidt
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! The Euclidean norm on `ι → ℂ`, rank-one projections, and lower bounds from the spectrum. -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι]

theorem le_of_sq_le_sq_real {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

/-- The Euclidean norm of a coordinate vector. -/
noncomputable def vnorm (u : ι → ℂ) : ℝ := ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖

theorem vnorm_nonneg (u : ι → ℂ) : 0 ≤ vnorm u := norm_nonneg _

theorem vnorm_sq (u : ι → ℂ) : vnorm u ^ 2 = normSqVec u := EuclideanSpace.norm_sq_eq _

theorem braket_self_vnorm (u : ι → ℂ) : braket u u = ((vnorm u ^ 2 : ℝ) : ℂ) := by rw [vnorm_sq, braket_self]

theorem vnorm_eq_zero {u : ι → ℂ} (h : vnorm u = 0) : u = 0 := by
  rw [← normSqVec_eq_zero, ← vnorm_sq, h]; norm_num

theorem vnorm_of_unit {u : ι → ℂ} (h : braket u u = 1) : vnorm u = 1 := by
  rw [braket_self_vnorm] at h
  exact (pow_eq_one_iff_of_nonneg (vnorm_nonneg u) two_ne_zero).1 (by exact_mod_cast h)

theorem braket_of_vnorm {u : ι → ℂ} (h : vnorm u = 1) : braket u u = 1 := by rw [braket_self_vnorm, h]; norm_num

theorem vnorm_add_le (u w : ι → ℂ) : vnorm (u + w) ≤ vnorm u + vnorm w := norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 w)

theorem vnorm_sub_le (u w : ι → ℂ) : vnorm (u - w) ≤ vnorm u + vnorm w := norm_sub_le (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 w)

theorem vnorm_smul (c : ℂ) (u : ι → ℂ) : vnorm (c • u) = ‖c‖ * vnorm u := norm_smul c (WithLp.toLp 2 u : EuclideanSpace ℂ ι)

theorem vnorm_neg (u : ι → ℂ) : vnorm (-u) = vnorm u := norm_neg (WithLp.toLp 2 u : EuclideanSpace ℂ ι)

theorem norm_braket_le (u w : ι → ℂ) : ‖braket u w‖ ≤ vnorm u * vnorm w := by
  have h : braket u w = inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 w) := by
    rw [EuclideanSpace.inner_toLp_toLp, braket, dotProduct_comm]
  rw [h]; exact norm_inner_le_norm _ _

/-- Pythagoras. -/
theorem vnorm_add_sq {u w : ι → ℂ} (h : braket u w = 0) : vnorm (u + w) ^ 2 = vnorm u ^ 2 + vnorm w ^ 2 := by
  have h' : braket w u = 0 := by rw [← star_braket, h, star_zero]
  have h1 := braket_self_vnorm (u + w)
  rw [braket_add_left, braket_add_right, braket_add_right, h, h', add_zero, zero_add, braket_self_vnorm, braket_self_vnorm] at h1
  exact_mod_cast h1.symm

theorem braket_mulVec_of_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (u w : ι → ℂ) : braket (A *ᵥ u) w = braket u (A *ᵥ w) := by
  unfold braket
  rw [star_mulVec, hA.eq, dotProduct_mulVec]

variable [DecidableEq ι]

theorem vnorm_mulVec_le (A : Matrix ι ι ℂ) (u : ι → ℂ) : vnorm (A *ᵥ u) ≤ ‖A‖ * vnorm u := l2_opNorm_mulVec A (WithLp.toLp 2 u)

theorem vnorm_mulVec_unitary {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) (u : ι → ℂ) : vnorm (W *ᵥ u) = vnorm u := by
  have h1 : braket (W *ᵥ u) (W *ᵥ u) = braket u u := by
    unfold braket
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hW, one_mulVec]
  rw [braket_self_vnorm, braket_self_vnorm] at h1
  exact (sq_eq_sq₀ (vnorm_nonneg _) (vnorm_nonneg _)).1 (by exact_mod_cast h1)

/-- If `G` and the projection `P` are diagonal in the same orthonormal basis and the eigenvalues of `G` off `ran P` have modulus at least `g`, then
`‖G w‖ ≥ g ‖w‖` for `P w = 0`. -/
theorem le_vnorm_mulVec_of_diagonal {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) {e χ : ι → ℂ} {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ x, χ x = 0 → g ≤ ‖e x‖) {w : ι → ℂ} (hw : (W * diagonal χ * star W) *ᵥ w = 0) :
    g * vnorm w ≤ vnorm ((W * diagonal e * star W) *ᵥ w) := by
  have hW' : star W ∈ unitaryGroup ι ℂ := Unitary.star_mem hW
  set c := star W *ᵥ w with hc
  have h1 : diagonal χ *ᵥ c = 0 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hw
    exact vnorm_eq_zero (by rw [← vnorm_mulVec_unitary hW, hw]; simp [vnorm])
  have h2 : vnorm ((W * diagonal e * star W) *ᵥ w) = vnorm (diagonal e *ᵥ c) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, vnorm_mulVec_unitary hW]
  rw [h2, ← vnorm_mulVec_unitary hW' w, ← hc]
  refine le_of_sq_le_sq_real ?_ (vnorm_nonneg _)
  rw [mul_pow, vnorm_sq, vnorm_sq, normSqVec, normSqVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  have h3 := congrFun h1 x
  rw [mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at h3
  rcases h3 with h3 | h3
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg (h x h3) 2) (sq_nonneg _)
  · rw [h3]; simp

/-! ### Rank-one projections -/

omit [DecidableEq ι] in
/-- The component of `b` orthogonal to the unit vector `a`. -/
theorem vnorm_sub_braket_smul {a b : ι → ℂ} (ha : braket a a = 1) : vnorm (b - braket a b • a) ^ 2 = vnorm b ^ 2 - ‖braket a b‖ ^ 2 := by
  have h1 : braket (b - braket a b • a) (braket a b • a) = 0 := by
    rw [braket_smul_right, braket_sub_left, braket_smul_left, ha, mul_one, star_braket, sub_self, mul_zero]
  have h2 := vnorm_add_sq h1
  rw [sub_add_cancel, vnorm_smul, vnorm_of_unit ha, mul_one] at h2
  linarith

theorem one_sub_ketbra_mulVec (a b : ι → ℂ) : (1 - ketbra a a) *ᵥ b = b - braket a b • a := by rw [sub_mulVec, one_mulVec, ketbra_mulVec]

/-- `‖|a⟩⟨a| - |b⟩⟨b|‖ = (1 - |⟨a,b⟩|²)^{1/2}` for unit vectors. -/
theorem norm_ketbra_sub_ketbra {a b : ι → ℂ} (ha : braket a a = 1) (hb : braket b b = 1) :
    ‖ketbra a a - ketbra b b‖ = √(1 - ‖braket a b‖ ^ 2) := by
  set M := ketbra a a - ketbra b b with hM
  set c := braket a b with hc
  have hc' : braket b a = star c := (star_braket a b).symm
  have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
  have hH : star M = M := by rw [hM, star_eq_conjTranspose, conjTranspose_sub, ketbra_conjTranspose, ketbra_conjTranspose]
  have hle : ‖c‖ ≤ 1 := by simpa [vnorm_of_unit ha, vnorm_of_unit hb] using norm_braket_le a b
  have hle2 : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have h2 : M * M = ketbra a a + ketbra b b - c • ketbra a b - star c • ketbra b a := by
    rw [hM, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ketbra_mul_ketbra, ketbra_mul_ketbra, ketbra_mul_ketbra, ketbra_mul_ketbra, ha, hb, hc',
      ← hc, one_smul, one_smul]
    abel
  have h3 : M * M * M = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) • M := by
    rw [h2, hM]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, ketbra_mul_ketbra, ha, hb, hc', ← hc, one_smul, smul_smul, hcc,
      mul_comm (star c) c]
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
    abel
  have h4 : ‖M‖ * ‖M‖ = ‖M * M‖ := by
    have := CStarRing.norm_star_mul_self (x := M)
    rw [hH] at this; exact this.symm
  have h5 : ‖M * M‖ * ‖M * M‖ = (1 - ‖c‖ ^ 2) * ‖M * M‖ := by
    have h6 : star (M * M) = M * M := by rw [star_mul, hH]
    have h7 := CStarRing.norm_star_mul_self (x := M * M)
    rw [h6, ← Matrix.mul_assoc, h3, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hle2] at h7
    exact h7.symm
  rcases eq_or_ne ‖M‖ 0 with h0 | h0
  · have hM0 : M = 0 := norm_eq_zero.1 h0
    have h8 := congrArg (fun B : Matrix ι ι ℂ => braket a (B *ᵥ a)) hM0
    simp only [hM, sub_mulVec, ketbra_mulVec, ha, hc', braket_sub_right, braket_smul_right, one_mul, zero_mulVec, ← hc] at h8
    have h9 : braket a (0 : ι → ℂ) = 0 := by simp [braket]
    rw [h9, mul_comm, hcc, sub_eq_zero] at h8
    have h10 : 1 = ‖c‖ ^ 2 := by exact_mod_cast h8
    rw [h0, ← h10, sub_self, Real.sqrt_zero]
  · have h8 : ‖M * M‖ ≠ 0 := by rw [← h4]; exact mul_ne_zero h0 h0
    have h9 := mul_right_cancel₀ h8 h5
    rw [← h9, ← h4, Real.sqrt_mul_self (norm_nonneg _)]

omit [DecidableEq ι] in
/-- For unit vectors with `⟨a,b⟩ ≥ 0`: `‖b - a‖ ≤ √2 ‖(1 - |a⟩⟨a|) b‖`. -/
theorem vnorm_sub_le_sqrt_two {a b : ι → ℂ} (ha : braket a a = 1) (hb : braket b b = 1) {x : ℝ} (hx : 0 ≤ x) (h : braket a b = x) :
    vnorm (b - a) ≤ √2 * vnorm (b - braket a b • a) := by
  have h' : braket b a = x := by rw [← star_braket, h, Complex.star_def, Complex.conj_ofReal]
  have h1 := vnorm_sub_braket_smul (b := b) ha
  rw [vnorm_of_unit hb, h, Complex.norm_real, Real.norm_of_nonneg hx] at h1
  have h2 := braket_self_vnorm (b - a)
  rw [braket_sub_left, braket_sub_right, braket_sub_right, ha, hb, h, h'] at h2
  have h3 : vnorm (b - a) ^ 2 = 2 * (1 - x) := by
    have : ((vnorm (b - a) ^ 2 : ℝ) : ℂ) = ((2 * (1 - x) : ℝ) : ℂ) := by rw [← h2]; push_cast; ring
    exact_mod_cast this
  have h4 : x ≤ 1 := by nlinarith [sq_nonneg (vnorm (b - a))]
  refine le_of_sq_le_sq_real ?_ (mul_nonneg (Real.sqrt_nonneg _) (vnorm_nonneg _))
  rw [mul_pow, Real.sq_sqrt zero_le_two, h, h1, h3]
  nlinarith

end SpinCorrelations

end
