module

public import SpinCorrelations.Lib.Matrix.Adjugate
public import SpinCorrelations.Lib.Matrix.TwoWordEigen
public import SpinCorrelations.Definitions

/-! Two printed clauses stated on their own: the triangular minor of `z - K` (lines 833-834) and the members of (4.14) (lines 1393-1402). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

variable {m : ℕ}

/-- The matrix of `X` in the basis `p_1, q_1, …, p_D, q_D`, in this order, numbered from `0`; it is square of size `2D = N + 1`. -/
noncomputable def pqMatrix (m N : ℕ) (X : Matrix (SignVec m) (SignVec m) ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun a b => braket (pqSeq m a) (X *ᵥ pqSeq m b)

/-- Lines 833-834: "Deleting the last row and the first column of `z - K` gives a triangular matrix." The minor of the matrix of `z - K(v,t)` in the
basis `p_1, q_1, …, p_D, q_D` is lower triangular, with diagonal `-d_1, -t, -d_2, …, -t, -d_D`, for every complex `z`; its determinant is the product of
these entries. The value of the entry of the adjugate is `norm_adjugate_opK`. -/
theorem minor_opK_triangular (hm : 1 ≤ m) (v : Fin m → ℝ) (t : ℝ) (z : ℂ) {N : ℕ} (hN : 2 * 2 ^ (m - 1) = N + 1) :
    let M := (pqMatrix m N (z • 1 - opK v t)).submatrix Fin.castSucc Fin.succ
    (∀ a b : Fin N, a < b → M a b = 0) ∧
      (∀ a : Fin N, M a a = if (a : ℕ) % 2 = 0 then -(signDot (signSeq m (a / 2 + 1)) v : ℂ) else -(t : ℂ)) ∧ M.det = ∏ a, M a a := by
  intro M
  have hM : ∀ a b : Fin N, M a b = z * (if (a : ℕ) = b + 1 then 1 else 0) -
      if (a : ℕ) = b + 1 + 1 then pqOff v t (b + 1) else if (b : ℕ) + 1 = a + 1 then pqOff v t a else 0 := fun a b => by
    have ha : (a : ℕ) < 2 * 2 ^ (m - 1) := by omega
    have hb : (b : ℕ) + 1 < 2 * 2 ^ (m - 1) := by omega
    rw [← braket_pqSeq hm ha hb, ← opK_tridiagonal hm v t ha hb, ← braket_smul_right, ← braket_sub_right]
    change braket (pqSeq m a) ((z • 1 - opK v t) *ᵥ pqSeq m (b + 1)) = _
    rw [sub_mulVec, smul_mulVec, one_mulVec]
  have h1 : ∀ a b : Fin N, a < b → M a b = 0 := fun a b hab => by
    have hab' : (a : ℕ) < b := hab
    rw [hM, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, sub_zero]
  refine ⟨h1, fun a => ?_, det_of_isLowerTriangular M fun a b hab => h1 a b (OrderDual.toDual_lt_toDual.1 hab)⟩
  rw [hM, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, mul_zero, zero_sub]
  unfold pqOff
  split_ifs <;> rfl

/-- Lines 1393-1402, (4.14) with all printed members, for `r ∈ 𝒟_m`, `2^{14-3r} ≤ λ ≤ 1`, `D = 2^{m-1}`, `T = γ^k`, `q = 2^{-12}γ^8`,
`u = λγ^{k+r}ξ_F`, `ξ_F ∈ [1/2,1]`: first `r < 4D`, `8D - r ≥ 8` and `2^{14-12D} ≤ 2^{14-3r} ≤ λ`; then
`(4/λ) 2^{-12D} γ^{8D-r} ≤ 2^{-12}γ^8 = q`; then `‖G - G_*‖/u ≤ 2Tq^D/u + 4q ≤ (4/λ) 2^{-12D} γ^{8D-r} + 4q ≤ 5q`. -/
theorem TwoWordData.pert_members {γ lam ξ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ} (hm : 8 ≤ m) (hr : r ∈ bridgeDist m)
    (hlam : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam) (h1 : lam ≤ 1) (hξ : 1 / 2 ≤ ξ) (hξ1 : ξ ≤ 1) {vL vR : Fin m → ℝ} {tL tR : ℝ}
    {PL PR : Matrix (SignVec m) (SignVec m) ℂ} (h : TwoWordData m vL tL vR tR (γ ^ wordLen m) ((2 : ℝ)⁻¹ ^ 12 * γ ^ 8) PL PR) :
    let D := 2 ^ (m - 1)
    let T := γ ^ wordLen m
    let q := (2 : ℝ)⁻¹ ^ 12 * γ ^ 8
    let u := lam * γ ^ (wordLen m + r) * ξ
    let G := opG vL tL vR tR u
    let Gs := gStar (opG₀ vL tL vR tR) (PL ⊗ₖ PR) u (omegaP (PL ⊗ₖ PR) (omegaSign m))
    (r < 4 * D ∧ 8 ≤ 8 * (D : ℤ) - r ∧ (2 : ℝ) ^ (14 - 12 * (D : ℤ)) ≤ 2 ^ (14 - 3 * (r : ℤ))) ∧
      4 / lam * 2 ^ (-(12 * (D : ℤ))) * γ ^ (8 * (D : ℤ) - r) ≤ q ∧
      ‖G - Gs‖ / u ≤ 2 * T * q ^ D / u + 4 * q ∧
      2 * T * q ^ D / u + 4 * q ≤ 4 / lam * 2 ^ (-(12 * (D : ℤ))) * γ ^ (8 * (D : ℤ) - r) + 4 * q ∧
      4 / lam * 2 ^ (-(12 * (D : ℤ))) * γ ^ (8 * (D : ℤ) - r) + 4 * q ≤ 5 * q := by
  intro D T q u G Gs
  obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.1 hr
  have hγ1 : γ ≤ 1 := by linarith
  have hD4 : 2 ^ (m + 1) = 4 * D := by
    change _ = 4 * 2 ^ (m - 1)
    rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
  have hD2 : 2 ≤ D := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hr4 : r < 4 * D := hD4 ▸ hr2
  have h28 : 2 ≤ r := le_trans (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hm : 2 ^ 8 ≤ 2 ^ m)) hr1
  have h0 : 0 < lam := (zpow_pos two_pos _).trans_le hlam
  have hq : 0 < q := h.hq
  have hT : 0 < T := h.hT
  have hrp : 0 < γ ^ r := pow_pos hγ r
  have hp : 4 * q ^ D ≤ lam * γ ^ r * q := four_mul_pow_le hγ hγ1 hD2 hr4 hlam
  obtain ⟨b1, -, -, hu, b5⟩ := bridge_bounds hγ hγ8 h0 h1 hξ hξ1 (k := wordLen m) h28 hq hp
  -- the third member is `4 q^D / (λγ^r)`
  have e1 : 4 / lam * 2 ^ (-(12 * (D : ℤ))) * γ ^ (8 * (D : ℤ) - r) = 4 * q ^ D / (lam * γ ^ r) := by
    have e2 : (2 : ℝ) ^ (-(12 * (D : ℤ))) = (2 : ℝ)⁻¹ ^ (12 * D) := by
      rw [_root_.zpow_neg, inv_pow, ← zpow_natCast]; push_cast; rfl
    have e3 : γ ^ (8 * (D : ℤ) - r) = γ ^ (8 * D) / γ ^ r := by
      rw [zpow_sub₀ hγ.ne', zpow_natCast, ← zpow_natCast γ (8 * D)]; push_cast; rfl
    rw [e2, e3, mul_pow, ← pow_mul, ← pow_mul]
    field_simp
  have h3 : 4 * q ^ D / (lam * γ ^ r) ≤ q := (div_le_iff₀ (mul_pos h0 hrp)).2 (by linarith)
  refine ⟨⟨hr4, by omega, zpow_le_zpow_right₀ one_le_two (by omega)⟩, e1 ▸ h3, (h.norm_sub_gStar_le hu b5).1, ?_, by rw [e1]; linarith⟩
  rw [e1]
  refine add_le_add ?_ le_rfl
  rw [div_le_div_iff₀ hu (mul_pos h0 hrp)]
  have hqD : 0 < q ^ D := pow_pos hq D
  calc 2 * T * q ^ D * (lam * γ ^ r) = 4 * q ^ D * (lam * γ ^ r * γ ^ wordLen m / 2) := by simp only [T]; ring
    _ ≤ 4 * q ^ D * u := mul_le_mul_of_nonneg_left b1 (by positivity)

end SpinCorrelations

end
