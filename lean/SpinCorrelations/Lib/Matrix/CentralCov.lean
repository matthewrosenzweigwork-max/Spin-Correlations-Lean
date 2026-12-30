module

public import SpinCorrelations.Lib.Matrix.VecNorm
public import SpinCorrelations.Definitions

/-! A central eigenvector of `K(v,t)` is close to `ran P₀`, and the correlation of two observables that are `±1` there (lines 1226-1246). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Lines 1226-1229: a unit eigenvector `φ` of `K(v,t)` for a central level `± s_min(M)` satisfies `‖(1-P₀)φ‖ ≤ 2q`, and `P₀φ ≠ 0`, also if the two
central levels coincide. The premise `|s^j·v| ≤ q t` is lines 695-701. -/
theorem central_eigenvector_close {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ} {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (hq8 : q < 1 / 8)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t) {φ : SignVec m → ℂ} (hφ : braket φ φ = 1) {E : ℝ}
    (hE : E = sMin (matM v t) ∨ E = -sMin (matM v t)) (h : opK v t *ᵥ φ = (E : ℂ) • φ) :
    vnorm ((1 - projP0 m) *ᵥ φ) ≤ 2 * q ∧ projP0 m *ᵥ φ ≠ 0 := by
  obtain ⟨P, hP⟩ : ∃ P, IsSpectralProjection (opK v t) {sMin (matM v t), -sMin (matM v t)} P :=
    ⟨_, isSpectralProjection_eigDiag (opK_isHermitian v t) {sMin (matM v t), -sMin (matM v t)}⟩
  obtain ⟨a, b, c, d, e⟩ := norm_sub_projP0_le (v := v) hm ht hq (by linarith) hd hP
  have h1 : ‖P - projP0 m‖ ≤ 2 * q := a.le.trans (b.le.trans (c.trans (d.trans e)))
  have h2 : P *ᵥ φ = φ := (hP E φ h).1 hE
  have h3 : (1 - projP0 m) *ᵥ φ = (P - projP0 m) *ᵥ φ := by rw [sub_mulVec, sub_mulVec, one_mulVec, h2]
  have h4 : vnorm ((1 - projP0 m) *ᵥ φ) ≤ 2 * q := by
    rw [h3]
    refine (vnorm_mulVec_le _ _).trans ?_
    rw [vnorm_of_unit hφ, mul_one]; exact h1
  refine ⟨h4, fun h0 => ?_⟩
  rw [sub_mulVec, one_mulVec, h0, sub_zero, vnorm_of_unit hφ] at h4
  linarith

section general
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} {φ : ι → ℂ}

theorem unit_split (hP : IsStarProjection P) (hφ : braket φ φ = 1) : φ = P *ᵥ φ + (1 - P) *ᵥ φ ∧
    braket (P *ᵥ φ) ((1 - P) *ᵥ φ) = 0 ∧ vnorm (P *ᵥ φ) ^ 2 + vnorm ((1 - P) *ᵥ φ) ^ 2 = 1 := by
  have h1 : φ = P *ᵥ φ + (1 - P) *ᵥ φ := by rw [← add_mulVec, add_sub_cancel, one_mulVec]
  have h2 : braket (P *ᵥ φ) ((1 - P) *ᵥ φ) = 0 := by
    rw [braket_mulVec_of_isHermitian hP.isSelfAdjoint, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hP.isIdempotentElem.eq, sub_self, zero_mulVec]
    simp [braket]
  refine ⟨h1, h2, ?_⟩
  rw [← vnorm_add_sq h2, ← h1, vnorm_of_unit hφ]; norm_num

/-- Lines 1229-1237, for a contraction `Z` with `P₀ Z P₀ = 0`: `|⟨φ,Zφ⟩| ≤ 2‖(1-P₀)φ‖`. The text passes through the trace norm of
`|φ⟩⟨φ| - |φ₀⟩⟨φ₀|`; here `φ = P₀φ + (1-P₀)φ` is inserted directly. -/
theorem norm_expectation_le (hP : IsStarProjection P) (hφ : braket φ φ = 1) {Z : Matrix ι ι ℂ} (hZ : ‖Z‖ ≤ 1) (h0 : P * Z * P = 0) :
    ‖braket φ (Z *ᵥ φ)‖ ≤ 2 * vnorm ((1 - P) *ᵥ φ) := by
  obtain ⟨h1, -, h3⟩ := unit_split hP hφ
  set a := P *ᵥ φ with ha
  set b := (1 - P) *ᵥ φ with hb
  have h4 : braket a (Z *ᵥ a) = 0 := by
    rw [ha, braket_mulVec_of_isHermitian hP.isSelfAdjoint, mulVec_mulVec, mulVec_mulVec, h0, zero_mulVec]; simp [braket]
  have h5 : braket φ (Z *ᵥ φ) = braket a (Z *ᵥ b) + braket b (Z *ᵥ φ) := by
    have h6 : braket φ (Z *ᵥ φ) = braket a (Z *ᵥ φ) + braket b (Z *ᵥ φ) := by rw [← braket_add_left, ← h1]
    have h7 : braket a (Z *ᵥ φ) = braket a (Z *ᵥ a) + braket a (Z *ᵥ b) := by rw [← braket_add_right, ← mulVec_add, ← h1]
    rw [h6, h7, h4, zero_add]
  have h6 : ∀ x y : ι → ℂ, ‖braket x (Z *ᵥ y)‖ ≤ vnorm x * vnorm y := fun x y =>
    (norm_braket_le x _).trans (mul_le_mul_of_nonneg_left ((vnorm_mulVec_le Z y).trans (mul_le_of_le_one_left (vnorm_nonneg y) hZ)) (vnorm_nonneg x))
  have h7 : vnorm a ≤ 1 := le_of_sq_le_sq_real (by rw [one_pow]; linarith [sq_nonneg (vnorm b)]) zero_le_one
  have h8 := h6 a b
  have h9 := h6 b φ
  rw [vnorm_of_unit hφ, mul_one] at h9
  have h10 := mul_le_of_le_one_left (vnorm_nonneg b) h7
  rw [h5]
  exact (norm_add_le _ _).trans (by linarith)

/-- Lines 1237-1246, for Hermitian contractions `X`, `Y` whose product is Hermitian and is `-1` on `ran P₀`, with `P₀XP₀ = P₀YP₀ = 0` (lines 1218-1225),
and a unit vector `φ` with `‖(1-P₀)φ‖ ≤ 2q`: `Cov_φ(X,Y)` is real and at most `-1 + 2‖(1-P₀)φ‖² + (4q)² ≤ -1 + 24q²`. -/
theorem cov_le_of_close (hP : IsStarProjection P) (hφ : braket φ φ = 1) {X Y : Matrix ι ι ℂ} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (hXh : X.IsHermitian) (hYh : Y.IsHermitian) (hXY : (X * Y).IsHermitian) (hX0 : P * X * P = 0) (hY0 : P * Y * P = 0) (h1 : X * Y * P = -P) {q : ℝ}
    (hq : vnorm ((1 - P) *ᵥ φ) ≤ 2 * q) :
    (‖braket φ (X *ᵥ φ)‖ ≤ 4 * q ∧ ‖braket φ (Y *ᵥ φ)‖ ≤ 4 * q) ∧ cov φ X Y = ((cov φ X Y).re : ℂ) ∧
      (cov φ X Y).re ≤ -1 + 2 * vnorm ((1 - P) *ᵥ φ) ^ 2 + (4 * q) ^ 2 ∧ (cov φ X Y).re ≤ -1 + 24 * q ^ 2 ∧ 1 - 24 * q ^ 2 ≤ ‖cov φ X Y‖ := by
  have real : ∀ {C : Matrix ι ι ℂ}, C.IsHermitian → braket φ (C *ᵥ φ) = ((braket φ (C *ᵥ φ)).re : ℂ) := fun {C} hC => by
    have h : star (braket φ (C *ᵥ φ)) = braket φ (C *ᵥ φ) := by rw [star_braket, braket_mulVec_of_isHermitian hC]
    exact (Complex.conj_eq_iff_re.1 h).symm
  have hx := (norm_expectation_le hP hφ hX hX0).trans (show 2 * vnorm ((1 - P) *ᵥ φ) ≤ 4 * q by linarith)
  have hy := (norm_expectation_le hP hφ hY hY0).trans (show 2 * vnorm ((1 - P) *ᵥ φ) ≤ 4 * q by linarith)
  obtain ⟨s1, s2, s3⟩ := unit_split hP hφ
  set a := P *ᵥ φ with ha
  set b := (1 - P) *ᵥ φ with hb
  have s2' : braket b a = 0 := by rw [← star_braket, s2, star_zero]
  have hWa : (X * Y) *ᵥ a = -a := by rw [ha, mulVec_mulVec, h1, neg_mulVec]
  -- `XY` preserves `ran P₀` and its complement
  have hW : braket φ ((X * Y) *ᵥ φ) = ((-vnorm a ^ 2 : ℝ) : ℂ) + braket b ((X * Y) *ᵥ b) := by
    have e1 : braket φ ((X * Y) *ᵥ φ) = braket (a + b) ((X * Y) *ᵥ (a + b)) := by rw [← s1]
    have e2 : braket a ((X * Y) *ᵥ b) = 0 := by
      rw [← braket_mulVec_of_isHermitian hXY, hWa, ← neg_one_smul ℂ a, braket_smul_left, s2, mul_zero]
    have e3 : braket b ((X * Y) *ᵥ a) = 0 := by rw [hWa, ← neg_one_smul ℂ a, braket_smul_right, s2', mul_zero]
    have e4 : braket a ((X * Y) *ᵥ a) = ((-vnorm a ^ 2 : ℝ) : ℂ) := by
      rw [hWa, ← neg_one_smul ℂ a, braket_smul_right, braket_self_vnorm]; push_cast; ring
    rw [e1, mulVec_add, braket_add_left, braket_add_right, braket_add_right, e2, e3, e4]; ring
  have hWb : (braket b ((X * Y) *ᵥ b)).re ≤ vnorm b ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_braket_le _ _).trans ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left ((vnorm_mulVec_le _ _).trans (mul_le_of_le_one_left (vnorm_nonneg b)
      ((norm_mul_le X Y).trans (mul_le_one₀ hX (norm_nonneg Y) hY)))) (vnorm_nonneg b)
  have hc : cov φ X Y = (((braket φ ((X * Y) *ᵥ φ)).re - (braket φ (X *ᵥ φ)).re * (braket φ (Y *ᵥ φ)).re : ℝ) : ℂ) := by
    unfold cov
    rw [Complex.ofReal_sub, Complex.ofReal_mul, ← real hXY, ← real hXh, ← real hYh]
  have hre : (cov φ X Y).re = (braket φ ((X * Y) *ᵥ φ)).re - (braket φ (X *ᵥ φ)).re * (braket φ (Y *ᵥ φ)).re := by rw [hc, Complex.ofReal_re]
  have h2 : (braket φ ((X * Y) *ᵥ φ)).re ≤ -1 + 2 * vnorm b ^ 2 := by
    rw [hW, Complex.add_re, Complex.ofReal_re]; linarith
  have h3 : -((braket φ (X *ᵥ φ)).re * (braket φ (Y *ᵥ φ)).re) ≤ (4 * q) ^ 2 := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, sq]
    exact mul_le_mul ((Complex.abs_re_le_norm _).trans hx) ((Complex.abs_re_le_norm _).trans hy) (abs_nonneg _) ((norm_nonneg _).trans hx)
  have h4 : (cov φ X Y).re ≤ -1 + 2 * vnorm b ^ 2 + (4 * q) ^ 2 := by rw [hre]; linarith
  have h5 : vnorm b ^ 2 ≤ (2 * q) ^ 2 := pow_le_pow_left₀ (vnorm_nonneg b) hq 2
  have h6 : (cov φ X Y).re ≤ -1 + 24 * q ^ 2 := h4.trans (by nlinarith)
  refine ⟨⟨hx, hy⟩, by rw [hc, Complex.ofReal_re], h4, h6, ?_⟩
  have h7 := (neg_le_abs _).trans (Complex.abs_re_le_norm (cov φ X Y))
  linarith

end general

end SpinCorrelations

end
