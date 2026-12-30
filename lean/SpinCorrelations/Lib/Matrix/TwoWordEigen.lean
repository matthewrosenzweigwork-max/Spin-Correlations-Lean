module

public import SpinCorrelations.Lib.Matrix.TwoWords
public import SpinCorrelations.Lib.Matrix.Comparison
public import SpinCorrelations.Lib.Chain.WellFormed
public import SpinCorrelations.Definitions
public import Mathlib.Analysis.Real.Sqrt

/-! The eigenvector of `G` close to `Ω_m` and its covariance (lines 1393-1443), for free `m`, `v`, `t`, `T`, `q`, `u`; the comparison (4.14) enters
as the premise `2 T q^D ≤ q u`. -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

/-! ### The numbers in (4.14) -/

/-- The inequality behind (4.14), lines 1393-1402: with `q = 2^{-12}γ^8`, `D ≥ 2`, `r < 4D` and `2^{14-3r} ≤ λ`,
`(4/λ) 2^{-12D} γ^{8D-r} ≤ 2^{-12}γ^8 = q`, in the form `4 q^D ≤ λ γ^r q`. -/
theorem four_mul_pow_le {γ lam : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {D r : ℕ} (hD : 2 ≤ D) (hr : r < 4 * D)
    (hlam : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam) : 4 * ((2 : ℝ)⁻¹ ^ 12 * γ ^ 8) ^ D ≤ lam * γ ^ r * ((2 : ℝ)⁻¹ ^ 12 * γ ^ 8) := by
  have h1 : γ ^ (8 * D) ≤ γ ^ (r + 8) := pow_le_pow_of_le_one hγ.le hγ1 (by omega)
  have h2 : 4 * (2 : ℝ)⁻¹ ^ (12 * D) ≤ (2 : ℝ)⁻¹ ^ 12 * (2 : ℝ) ^ (14 - 3 * (r : ℤ)) := by
    have e1 : 4 * (2 : ℝ)⁻¹ ^ (12 * D) = 2 ^ (2 - 12 * (D : ℤ)) := by
      rw [zpow_sub₀ two_ne_zero, inv_pow, ← zpow_natCast]; push_cast; norm_num [div_eq_mul_inv]
    have e2 : (2 : ℝ)⁻¹ ^ 12 * (2 : ℝ) ^ (14 - 3 * (r : ℤ)) = 2 ^ (2 - 3 * (r : ℤ)) := by
      rw [show (2 : ℝ)⁻¹ ^ 12 = 2 ^ (-12 : ℤ) by norm_num [_root_.zpow_neg], ← zpow_add₀ two_ne_zero]; congr 1; ring
    rw [e1, e2]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  calc 4 * ((2 : ℝ)⁻¹ ^ 12 * γ ^ 8) ^ D = 4 * (2 : ℝ)⁻¹ ^ (12 * D) * γ ^ (8 * D) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc]
    _ ≤ (2 : ℝ)⁻¹ ^ 12 * lam * γ ^ (r + 8) := by
        refine mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left hlam (by positivity))) h1 (by positivity) ?_
        exact mul_nonneg (by positivity) ((zpow_pos two_pos _).le.trans hlam)
    _ = _ := by rw [pow_add]; ring

/-- `q' = q θ^{1/(D-1)}` with `θ = λ 2^{3r-14}`, lines 1482-1488: `4 q'^{D-1} ≤ λγ^r` for `0 < λ < 2^{14-3r}`, in the form `4 q'^D ≤ λ γ^r q'`; `q' ≤ q`. -/
theorem four_mul_pow_le_small {γ lam : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {D r : ℕ} (hD : 2 ≤ D) (hr : r < 4 * D) (h0 : 0 < lam)
    (hlam : lam < (2 : ℝ) ^ (14 - 3 * (r : ℤ))) :
    let θ := lam * (2 : ℝ) ^ (3 * (r : ℤ) - 14)
    let q := (2 : ℝ)⁻¹ ^ 12 * γ ^ 8
    let q' := q * θ ^ (1 / ((D : ℝ) - 1))
    0 < θ ∧ θ < 1 ∧ 0 < q' ∧ q' ≤ q ∧ 4 * q' ^ (D - 1) ≤ lam * γ ^ r ∧ 4 * q' ^ D ≤ lam * γ ^ r * q' := by
  intro θ q q'
  have h2 : (0 : ℝ) < 2 ^ (3 * (r : ℤ) - 14) := zpow_pos two_pos _
  have h3 : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) * 2 ^ (3 * (r : ℤ) - 14) = 1 := by rw [← zpow_add₀ two_ne_zero]; simp
  have hθ : 0 < θ := mul_pos h0 h2
  have hθ1 : θ < 1 := by rw [← h3]; exact mul_lt_mul_of_pos_right hlam h2
  have hq : 0 < q := by positivity
  have hD1 : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hp : 0 < θ ^ (1 / ((D : ℝ) - 1)) := Real.rpow_pos_of_pos hθ _
  have hq' : 0 < q' := mul_pos hq hp
  have h4 : (θ ^ (1 / ((D : ℝ) - 1))) ^ (D - 1) = θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ.le, Nat.cast_sub (by omega), Nat.cast_one, one_div_mul_cancel hD1.ne', Real.rpow_one]
  have h5 := four_mul_pow_le hγ hγ1 hD hr (le_refl ((2 : ℝ) ^ (14 - 3 * (r : ℤ))))
  have h6 : 4 * q ^ (D - 1) ≤ (2 : ℝ) ^ (14 - 3 * (r : ℤ)) * γ ^ r := by
    refine le_of_mul_le_mul_right ?_ hq
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
    exact h5
  have h7 : 4 * q' ^ (D - 1) ≤ lam * γ ^ r := by
    calc 4 * q' ^ (D - 1) = 4 * q ^ (D - 1) * θ := by rw [mul_pow, h4, mul_assoc]
      _ ≤ (2 : ℝ) ^ (14 - 3 * (r : ℤ)) * γ ^ r * θ := mul_le_mul_of_nonneg_right h6 hθ.le
      _ = lam * γ ^ r * ((2 : ℝ) ^ (14 - 3 * (r : ℤ)) * 2 ^ (3 * (r : ℤ) - 14)) := by ring
      _ = _ := by rw [h3, mul_one]
  refine ⟨hθ, hθ1, hq', mul_le_of_le_one_right hq.le (Real.rpow_le_one hθ.le hθ1.le (by positivity)), h7, ?_⟩
  calc 4 * q' ^ D = 4 * q' ^ (D - 1) * q' := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
    _ ≤ _ := mul_le_mul_of_nonneg_right h7 hq'.le

/-- The size of `u = λγ^{k+r}ξ_F`, `ξ_F ∈ [1/2,1]`, `T = γ^k`, lines 1393-1394: `λγ^r T/2 ≤ u ≤ γ^r T ≤ T/16`, and `2Tq^D ≤ q u` from `4q^D ≤ λγ^r q`. -/
theorem bridge_bounds {γ lam ξ q : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (h0 : 0 < lam) (h1 : lam ≤ 1) (hξ : 1 / 2 ≤ ξ) (hξ1 : ξ ≤ 1) {k r D : ℕ}
    (hr : 2 ≤ r) (hq : 0 < q) (hp : 4 * q ^ D ≤ lam * γ ^ r * q) :
    let u := lam * γ ^ (k + r) * ξ
    lam * γ ^ r * γ ^ k / 2 ≤ u ∧ u ≤ γ ^ r * γ ^ k ∧ γ ^ r * γ ^ k ≤ γ ^ k / 16 ∧ 0 < u ∧ 2 * γ ^ k * q ^ D ≤ q * u := by
  intro u
  have hu : u = lam * γ ^ r * γ ^ k * ξ := by simp only [u, pow_add]; ring
  have hk : 0 < γ ^ k := pow_pos hγ k
  have hr' : 0 < γ ^ r := pow_pos hγ r
  have h2 : γ ^ r ≤ 1 / 16 := (pow_le_pow_of_le_one hγ.le (by linarith) hr).trans ((pow_le_pow_left₀ hγ.le hγ8 2).trans (by norm_num))
  have h3 : 0 < lam * γ ^ r * γ ^ k := by positivity
  have h4 : lam * γ ^ r * γ ^ k / 2 ≤ u := by rw [hu]; nlinarith
  refine ⟨h4, ?_, ?_, by linarith, ?_⟩
  · rw [hu, mul_assoc lam, mul_assoc lam]
    refine mul_le_of_le_one_left (by positivity) h1 |> le_trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hξ1) h0.le
  · rw [mul_comm]; linarith [mul_le_mul_of_nonneg_left h2 hk.le]
  · calc 2 * γ ^ k * q ^ D = γ ^ k / 2 * (4 * q ^ D) := by ring
      _ ≤ γ ^ k / 2 * (lam * γ ^ r * q) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = q * (lam * γ ^ r * γ ^ k / 2) := by ring
      _ ≤ q * u := mul_le_mul_of_nonneg_left h4 hq.le

variable {m : ℕ}

theorem omegaSign_eq (m : ℕ) : omegaSign m = ((√2 : ℝ) : ℂ)⁻¹ • (tensorVec (pVec m 1) (pVec m 1) +
    tensorVec (qVec m (2 ^ (m - 1))) (qVec m (2 ^ (m - 1)))) := rfl

theorem tensorVec_smul {α β : Type*} (a b : ℂ) (φ : α → ℂ) (χ : β → ℂ) : tensorVec (a • φ) (b • χ) = (a * b) • tensorVec φ χ := by
  funext p; simp only [tensorVec, Pi.smul_apply, smul_eq_mul]; ring

/-- `p_1`, `q_D` are orthonormal. -/
theorem braket_pq (hm : 1 ≤ m) : braket (pVec m 1) (pVec m 1) = 1 ∧ braket (qVec m (2 ^ (m - 1))) (qVec m (2 ^ (m - 1))) = 1 ∧
    braket (pVec m 1) (qVec m (2 ^ (m - 1))) = 0 ∧ braket (qVec m (2 ^ (m - 1))) (pVec m 1) = 0 := by
  have hD : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  exact ⟨(braket_pVec_pVec hm ⟨le_rfl, hD⟩ ⟨le_rfl, hD⟩).trans (ite_eq_left rfl), (braket_qVec_qVec hm ⟨hD, le_rfl⟩ ⟨hD, le_rfl⟩).trans (ite_eq_left rfl),
    braket_pVec_qVec hm ⟨le_rfl, hD⟩ ⟨hD, le_rfl⟩, braket_qVec_pVec hm ⟨hD, le_rfl⟩ ⟨le_rfl, hD⟩⟩

/-- `P_*Ω = Ω`. -/
theorem projP0_kronecker_omegaSign (hm : 1 ≤ m) : (projP0 m ⊗ₖ projP0 m) *ᵥ omegaSign m = omegaSign m := by
  obtain ⟨h1, h2, h3, h4⟩ := braket_pq hm
  have hp : projP0 m *ᵥ pVec m 1 = pVec m 1 := by rw [projP0, add_mulVec, ketbra_mulVec, ketbra_mulVec, h1, h4, one_smul, zero_smul, add_zero]
  have hq : projP0 m *ᵥ qVec m (2 ^ (m - 1)) = qVec m (2 ^ (m - 1)) := by
    rw [projP0, add_mulVec, ketbra_mulVec, ketbra_mulVec, h2, h3, one_smul, zero_smul, zero_add]
  rw [omegaSign_eq, mulVec_smul, mulVec_add, kronecker_mulVec_tensorVec, kronecker_mulVec_tensorVec, hp, hq]

theorem IsSpectralProjection.commute {ι : Type*} [Fintype ι] [DecidableEq ι] {A P : Matrix ι ι ℂ} {S : Set ℝ} (hA : A.IsHermitian)
    (hP : IsSpectralProjection A S P) : P * A = A * P := by
  classical
  have h1 : P * A = eigDiag hA (fun x => if x ∈ S then 1 else 0) * eigDiag hA fun x => (x : ℂ) := by rw [eigDiag_id, ← hP.eq_eigDiag hA]
  have h2 : A * P = eigDiag hA (fun x => (x : ℂ)) * eigDiag hA fun x => if x ∈ S then 1 else 0 := by rw [eigDiag_id, ← hP.eq_eigDiag hA]
  rw [h1, h2, eigDiag_mul, eigDiag_mul]
  congr 1; funext x; ring

/-- The operator `G` of (4.5). -/
noncomputable def opG (vL : Fin m → ℝ) (tL : ℝ) (vR : Fin m → ℝ) (tR u : ℝ) : Matrix (SignVec m × SignVec m) (SignVec m × SignVec m) ℂ :=
  opK vL tL ⊗ₖ (1 : Matrix (SignVec m) (SignVec m) ℂ) + (1 : Matrix (SignVec m) (SignVec m) ℂ) ⊗ₖ opK vR tR +
    (u : ℂ) • ketbra (omegaSign m) (omegaSign m)

namespace TwoWordData

variable {vL vR : Fin m → ℝ} {tL tR T q u : ℝ} {PL PR : Matrix (SignVec m) (SignVec m) ℂ} (h : TwoWordData m vL tL vR tR T q PL PR)
include h

/-- `P` commutes with `G₀`, line 1389. -/
theorem commute : (PL ⊗ₖ PR) * opG₀ vL tL vR tR = opG₀ vL tL vR tR * (PL ⊗ₖ PR) := by
  unfold opG₀
  rw [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    h.pL.commute (opK_isHermitian vL tL), h.pR.commute (opK_isHermitian vR tR)]
  simp only [Matrix.one_mul, Matrix.mul_one]

/-- `PΩ ≠ 0` and `‖(1-P)Ω‖ ≤ 4q`. -/
theorem omega_spec : (PL ⊗ₖ PR) *ᵥ omegaSign m ≠ 0 ∧
    ‖ketbra (omegaSign m) (omegaSign m) - ketbra (omegaP (PL ⊗ₖ PR) (omegaSign m)) (omegaP (PL ⊗ₖ PR) (omegaSign m))‖ ≤ 4 * q ∧
      vnorm ((1 - PL ⊗ₖ PR) *ᵥ omegaSign m) ≤ 4 * q := by
  have h1 := h.norm_sub_and_norm_mul_le.1
  have h2 := h1.1.trans h1.2
  obtain ⟨a1, a2, a3, a4⟩ := norm_ketbra_sub_omegaP h.isProj (braket_omegaSign h.hm) (projP0_kronecker_omegaSign h.hm)
    (lt_of_le_of_lt h2 (by linarith [h.hq']))
  exact ⟨a1, a2.le.trans (a3.le.trans (a4.trans h2)), a4.trans h2⟩

/-- Lines 1393-1402, (4.14): `‖G - G_*‖/u ≤ 2Tq^D/u + 4q ≤ 5q`. The last inequality is the premise `hp : 2Tq^D ≤ q u`, supplied by
`bridge_bounds` with `four_mul_pow_le` (`2^{14-3r} ≤ λ`) or `four_mul_pow_le_small` (smaller `λ`, smaller `q`). -/
theorem norm_sub_gStar_le (hu : 0 < u) (hp : 2 * T * q ^ (2 ^ (m - 1)) ≤ q * u) :
    ‖opG₀ vL tL vR tR + (u : ℂ) • ketbra (omegaSign m) (omegaSign m) - gStar (opG₀ vL tL vR tR) (PL ⊗ₖ PR) u (omegaP (PL ⊗ₖ PR) (omegaSign m))‖ / u ≤
        2 * T * q ^ (2 ^ (m - 1)) / u + 4 * q ∧
      2 * T * q ^ (2 ^ (m - 1)) / u + 4 * q ≤ 5 * q := by
  constructor
  · rw [sub_gStar h.isProj h.commute, div_le_iff₀ hu, add_mul, div_mul_cancel₀ _ hu.ne']
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Matrix.mul_assoc]
      obtain ⟨-, a, b, c⟩ := h.norm_sub_and_norm_mul_le
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h.isProj.norm_le).trans (a.trans (b.trans c)))
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hu.le, mul_comm]
      exact mul_le_mul_of_nonneg_right h.omega_spec.2.1 hu.le
  · have : 2 * T * q ^ (2 ^ (m - 1)) / u ≤ q := (div_le_iff₀ hu).2 hp
    linarith

/-- The data of the comparison, `ε = 5q`; `u ≤ T/16` gives `T/8 ≥ 2u`. -/
theorem comparison (hu : 0 < u) (huT : u ≤ T / 16) (hp : 2 * T * q ^ (2 ^ (m - 1)) ≤ q * u) :
    Comparison (opG₀ vL tL vR tR) (PL ⊗ₖ PR) u (5 * q) (omegaSign m) (omegaP (PL ⊗ₖ PR) (omegaSign m)) := by
  obtain ⟨a1, a2, -, -⟩ := omegaP_spec h.isProj (braket_omegaSign h.hm) h.omega_spec.1
  refine ⟨opG₀_isHermitian _ _ _ _, h.isProj, h.commute, hu, a1, a2, fun w hw => ?_, by linarith [h.hq'], ?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith) (vnorm_nonneg w)).trans (h.le_norm_opG₀.1 w hw)
  · obtain ⟨b1, b2⟩ := h.norm_sub_gStar_le hu hp
    exact (div_le_iff₀ hu).1 (b1.trans b2)

/-- Lines 1415-1423, (4.16): a unit eigenvector `φ` of `G` for an eigenvalue `μ` with `|μ - u| ≤ 5qu`, with the phase `⟨ω,φ⟩ ≥ 0`, satisfies
`‖φ - Ω‖ ≤ ‖φ - ω‖ + ‖ω - Ω‖ ≤ √2(‖(1-|ω⟩⟨ω|)φ‖ + ‖(1-P)Ω‖) ≤ √2(5q/(1-5q) + 4q) < 1/32`. -/
theorem vnorm_sub_omegaSign_le (hu : 0 < u) (huT : u ≤ T / 16) (hp : 2 * T * q ^ (2 ^ (m - 1)) ≤ q * u) {μ : ℝ} (hμ : |μ - u| ≤ 5 * q * u)
    {φ : SignVec m × SignVec m → ℂ} (hφ : braket φ φ = 1) (hE : opG vL tL vR tR u *ᵥ φ = (μ : ℂ) • φ) {x : ℝ} (hx : 0 ≤ x)
    (hph : braket (omegaP (PL ⊗ₖ PR) (omegaSign m)) φ = x) :
    let ω := omegaP (PL ⊗ₖ PR) (omegaSign m)
    vnorm (φ - omegaSign m) ≤ vnorm (φ - ω) + vnorm (ω - omegaSign m) ∧
      vnorm (φ - ω) + vnorm (ω - omegaSign m) ≤ √2 * (vnorm ((1 - ketbra ω ω) *ᵥ φ) + vnorm ((1 - PL ⊗ₖ PR) *ᵥ omegaSign m)) ∧
      √2 * (vnorm ((1 - ketbra ω ω) *ᵥ φ) + vnorm ((1 - PL ⊗ₖ PR) *ᵥ omegaSign m)) ≤ √2 * (5 * q / (1 - 5 * q) + 4 * q) ∧
      √2 * (5 * q / (1 - 5 * q) + 4 * q) < 1 / 32 := by
  intro ω
  have hΩ := braket_omegaSign h.hm
  have hc := h.comparison hu huT hp
  have hq := h.hq
  have hq' := h.hq'
  have h5 : 0 < 1 - 5 * q := by linarith
  have h2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  obtain ⟨w1, w2, w3, w4⟩ := omegaP_spec h.isProj hΩ h.omega_spec.1
  refine ⟨?_, ?_, mul_le_mul_of_nonneg_left (add_le_add ?_ h.omega_spec.2.2) h2, ?_⟩
  · have := vnorm_add_le (φ - ω) (ω - omegaSign m)
    rwa [sub_add_sub_cancel] at this
  · rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [one_sub_ketbra_mulVec]; exact vnorm_sub_le_sqrt_two w1 hφ hx hph
    · have a1 := vnorm_sub_le_sqrt_two w1 hΩ (vnorm_nonneg _) w3
      have a2 := vnorm_sub_braket_smul (b := omegaSign m) w1
      rw [w3, vnorm_of_unit hΩ, Complex.norm_real, Real.norm_of_nonneg (vnorm_nonneg _)] at a2
      have a3 : vnorm (omegaSign m - braket ω (omegaSign m) • ω) = vnorm ((1 - PL ⊗ₖ PR) *ᵥ omegaSign m) := by
        refine (sq_eq_sq₀ (vnorm_nonneg _) (vnorm_nonneg _)).1 ?_
        change vnorm (omegaSign m - braket (omegaP (PL ⊗ₖ PR) (omegaSign m)) (omegaSign m) • omegaP (PL ⊗ₖ PR) (omegaSign m)) ^ 2 = _
        rw [w3, a2]; linarith
      rw [← a3, ← neg_sub (omegaSign m) ω, vnorm_neg]
      exact a1
  · rw [le_div_iff₀' h5]
    exact (hc.norm_component_le hμ hφ hE).2.2
  · have h3 : 5 * q / (1 - 5 * q) ≤ 5 / 507 := by rw [div_le_iff₀ h5]; linarith
    have h4 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h6 : 0 ≤ 5 * q / (1 - 5 * q) := by positivity
    nlinarith

/-- `G` has a unit eigenvector `φ` with `‖φ - Ω‖ < 1/32` (lines 1406-1424). -/
theorem exists_eigenvector (hu : 0 < u) (huT : u ≤ T / 16) (hp : 2 * T * q ^ (2 ^ (m - 1)) ≤ q * u) :
    ∃ (μ : ℝ) (φ : SignVec m × SignVec m → ℂ), |μ - u| ≤ 5 * q * u ∧ braket φ φ = 1 ∧ opG vL tL vR tR u *ᵥ φ = (μ : ℂ) • φ ∧
      vnorm (φ - omegaSign m) < 1 / 32 := by
  obtain ⟨μ, φ, h1, h2, h3⟩ := (h.comparison hu huT hp).spectrum_gStar.2.2
  obtain ⟨c, x, hc, hx, hcx⟩ := exists_phase (omegaP (PL ⊗ₖ PR) (omegaSign m)) φ
  have h2' : braket (c • φ) (c • φ) = 1 := by rw [braket_smul_left, braket_smul_right, h2, mul_one, hc]
  have h3' : opG vL tL vR tR u *ᵥ (c • φ) = (μ : ℂ) • (c • φ) := by rw [mulVec_smul, smul_comm (μ : ℂ) c]; exact congrArg _ h3
  obtain ⟨a1, a2, a3, a4⟩ := h.vnorm_sub_omegaSign_le hu huT hp h1 h2' h3' hx hcx
  exact ⟨μ, c • φ, h1, h2', h3', lt_of_le_of_lt (a1.trans (a2.trans a3)) a4⟩

end TwoWordData

/-! ### The covariance -/

/-- Lines 1435-1436: if `J p_1 = i q_D` and `J q_D = -i p_1` (lines 1426-1443), then for `A = J ⊗ 1`, `B = 1 ⊗ J`:
`ABΩ = -Ω`, `⟨Ω,AΩ⟩ = ⟨Ω,BΩ⟩ = 0`. -/
theorem current_omegaSign (hm : 1 ≤ m) {J : Matrix (SignVec m) (SignVec m) ℂ} (h1 : J *ᵥ pVec m 1 = Complex.I • qVec m (2 ^ (m - 1)))
    (h2 : J *ᵥ qVec m (2 ^ (m - 1)) = (-Complex.I) • pVec m 1) :
    ((J ⊗ₖ (1 : Matrix (SignVec m) (SignVec m) ℂ)) * ((1 : Matrix (SignVec m) (SignVec m) ℂ) ⊗ₖ J)) *ᵥ omegaSign m = -omegaSign m ∧
      braket (omegaSign m) ((J ⊗ₖ (1 : Matrix (SignVec m) (SignVec m) ℂ)) *ᵥ omegaSign m) = 0 ∧
      braket (omegaSign m) (((1 : Matrix (SignVec m) (SignVec m) ℂ) ⊗ₖ J) *ᵥ omegaSign m) = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := braket_pq hm
  have e1 : ∀ φ : SignVec m → ℂ, tensorVec (Complex.I • φ) (Complex.I • φ) = -tensorVec φ φ := fun φ => by
    rw [tensorVec_smul, Complex.I_mul_I, neg_one_smul]
  have e2 : ∀ φ : SignVec m → ℂ, tensorVec ((-Complex.I) • φ) ((-Complex.I) • φ) = -tensorVec φ φ := fun φ => by
    rw [tensorVec_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, omegaSign_eq, mulVec_smul, mulVec_add, kronecker_mulVec_tensorVec,
      kronecker_mulVec_tensorVec, h1, h2, e1, e2, ← smul_neg, neg_add]
    congr 1; abel
  · rw [omegaSign_eq, mulVec_smul, mulVec_add, kronecker_mulVec_tensorVec, kronecker_mulVec_tensorVec, h1, h2, one_mulVec, one_mulVec,
      braket_smul_left, braket_smul_right, braket_add_left, braket_add_right, braket_add_right, braket_tensorVec, braket_tensorVec, braket_tensorVec,
      braket_tensorVec]
    simp only [braket_smul_right, a1, a2, a3, a4]; ring
  · rw [omegaSign_eq, mulVec_smul, mulVec_add, kronecker_mulVec_tensorVec, kronecker_mulVec_tensorVec, h1, h2, one_mulVec, one_mulVec,
      braket_smul_left, braket_smul_right, braket_add_left, braket_add_right, braket_add_right, braket_tensorVec, braket_tensorVec, braket_tensorVec,
      braket_tensorVec]
    simp only [braket_smul_right, a1, a2, a3, a4]; ring

/-- An expectation changes by at most `2‖C‖‖φ - Ω‖`. -/
theorem norm_expectation_sub_le_two_mul {κ : Type*} [Fintype κ] [DecidableEq κ] {φ Ω : κ → ℂ} (hφ : braket φ φ = 1) (hΩ : braket Ω Ω = 1) {C : Matrix κ κ ℂ}
    (hC : ‖C‖ ≤ 1) : ‖braket φ (C *ᵥ φ) - braket Ω (C *ᵥ Ω)‖ ≤ 2 * vnorm (φ - Ω) := by
  have e : braket φ (C *ᵥ φ) - braket Ω (C *ᵥ Ω) = braket φ (C *ᵥ (φ - Ω)) + braket (φ - Ω) (C *ᵥ Ω) := by
    rw [mulVec_sub, braket_sub_right, braket_sub_left]; ring
  have h1 : ∀ x y : κ → ℂ, ‖braket x (C *ᵥ y)‖ ≤ vnorm x * vnorm y := fun x y =>
    (norm_braket_le x _).trans (mul_le_mul_of_nonneg_left ((vnorm_mulVec_le C y).trans (mul_le_of_le_one_left (vnorm_nonneg y) hC)) (vnorm_nonneg x))
  have h2 := h1 φ (φ - Ω)
  have h3 := h1 (φ - Ω) Ω
  rw [vnorm_of_unit hφ, one_mul] at h2
  rw [vnorm_of_unit hΩ, mul_one] at h3
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

/-- Lines 1436-1443: if `ABΩ = -Ω`, `⟨Ω,AΩ⟩ = ⟨Ω,BΩ⟩ = 0`, `‖A‖, ‖B‖ ≤ 1` and `‖φ - Ω‖ < 1/32`, each of the three expectations changes by at most
`2‖φ - Ω‖ < 1/16` and `|Cov_φ(A,B)| ≥ 1 - 1/16 - 1/16² ≥ 1/2`. -/
theorem half_le_norm_cov {κ : Type*} [Fintype κ] [DecidableEq κ] {φ Ω : κ → ℂ} (hφ : braket φ φ = 1) (hΩ : braket Ω Ω = 1) {A B : Matrix κ κ ℂ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hAB : (A * B) *ᵥ Ω = -Ω) (hA0 : braket Ω (A *ᵥ Ω) = 0) (hB0 : braket Ω (B *ᵥ Ω) = 0) (hd : vnorm (φ - Ω) < 1 / 32) :
    1 - 1 / 16 - 1 / 16 ^ 2 ≤ ‖cov φ A B‖ ∧ 1 / 2 ≤ ‖cov φ A B‖ := by
  have h1 := norm_expectation_sub_le_two_mul hφ hΩ ((norm_mul_le A B).trans (mul_le_one₀ hA (norm_nonneg B) hB))
  have h2 := norm_expectation_sub_le_two_mul hφ hΩ hA
  have h3 := norm_expectation_sub_le_two_mul hφ hΩ hB
  have h0 : braket Ω (-Ω) = -1 := by rw [← hΩ]; simp [braket]
  rw [hAB, h0, sub_neg_eq_add] at h1
  rw [hA0, sub_zero] at h2
  rw [hB0, sub_zero] at h3
  have h4 : 1 - ‖braket φ ((A * B) *ᵥ φ) + 1‖ ≤ ‖braket φ ((A * B) *ᵥ φ)‖ := by
    have := norm_sub_le (braket φ ((A * B) *ᵥ φ) + 1) (braket φ ((A * B) *ᵥ φ))
    rw [add_sub_cancel_left, norm_one] at this
    linarith
  have h5 : ‖braket φ (A *ᵥ φ) * braket φ (B *ᵥ φ)‖ ≤ 1 / 16 * (1 / 16) := by
    rw [norm_mul]; exact mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by norm_num)
  have h6 := norm_sub_norm_le (braket φ ((A * B) *ᵥ φ)) (braket φ (A *ᵥ φ) * braket φ (B *ᵥ φ))
  have h7 : 1 - 1 / 16 - 1 / 16 ^ 2 ≤ ‖cov φ A B‖ := by unfold cov; linarith
  exact ⟨h7, by linarith⟩

/-- The result of lines 1339-1443: under (2.17) for both words, (4.6) and (4.14), `G` has a unit eigenvector with covariance of modulus
at least `1/2`. `J` is the current on the pair `(s_2,-s_2)` of one word (lines 1426-1443). -/
theorem exists_correlated_eigenvector (hm : 1 ≤ m) {vL vR : Fin m → ℝ} {tL tR T q u : ℝ} (hT : 0 < T) (hq : 0 < q) (hq' : q ≤ 1 / 512)
    (hL : 3 / 4 * T ≤ tL ∧ tL ≤ T) (hR : 1 / 4 * T ≤ tR ∧ tR ≤ 3 / 8 * T) (fL : SmallFields vL tL q) (fR : SmallFields vR tR q)
    (hu : 0 < u) (huT : u ≤ T / 16) (hp : 2 * T * q ^ (2 ^ (m - 1)) ≤ q * u) {J : Matrix (SignVec m) (SignVec m) ℂ} (hJ : ‖J‖ ≤ 1)
    (h1 : J *ᵥ pVec m 1 = Complex.I • qVec m (2 ^ (m - 1))) (h2 : J *ᵥ qVec m (2 ^ (m - 1)) = (-Complex.I) • pVec m 1) :
    ∃ (μ : ℝ) (φ : SignVec m × SignVec m → ℂ), braket φ φ = 1 ∧ opG vL tL vR tR u *ᵥ φ = (μ : ℂ) • φ ∧
      1 / 2 ≤ ‖cov φ (J ⊗ₖ (1 : Matrix (SignVec m) (SignVec m) ℂ)) ((1 : Matrix (SignVec m) (SignVec m) ℂ) ⊗ₖ J)‖ := by
  obtain ⟨PL, PR, h⟩ := TwoWordData.exists_data hm hT hq hq' hL hR fL fR
  obtain ⟨μ, φ, -, a2, a3, a4⟩ := h.exists_eigenvector hu huT hp
  obtain ⟨b1, b2, b3⟩ := current_omegaSign hm h1 h2
  exact ⟨μ, φ, a2, a3, (half_le_norm_cov a2 (braket_omegaSign hm) ((norm_kronecker_one_le J).trans hJ) ((norm_one_kronecker_le J).trans hJ)
    b1 b2 b3 a4).2⟩

end SpinCorrelations

end
