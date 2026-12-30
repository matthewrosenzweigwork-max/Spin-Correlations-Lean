module

public import SpinCorrelations.Lib.Matrix.VecNorm
public import SpinCorrelations.Lib.Matrix.LevelPair
public import SpinCorrelations.Lib.Matrix.MatchedBasis
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! Comparison of `G = G₀ + u|Ω⟩⟨Ω|` with `G_* = (1-P)G₀(1-P) + u|ω⟩⟨ω|`, for any Hermitian `G₀` and any projection `P` commuting with it
(lines 1374-1424). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `ω = PΩ/‖PΩ‖`. -/
noncomputable def omegaP (P : Matrix κ κ ℂ) (Ω : κ → ℂ) : κ → ℂ := (((vnorm (P *ᵥ Ω))⁻¹ : ℝ) : ℂ) • (P *ᵥ Ω)

/-- `G_*`, lines 1379-1381. -/
noncomputable def gStar (G₀ P : Matrix κ κ ℂ) (u : ℝ) (ω : κ → ℂ) : Matrix κ κ ℂ := (1 - P) * G₀ * (1 - P) + (u : ℂ) • ketbra ω ω

section omega
variable {P Ps : Matrix κ κ ℂ} {Ω : κ → ℂ}

theorem omegaP_spec (hP : IsStarProjection P) (hΩ : braket Ω Ω = 1) (h0 : P *ᵥ Ω ≠ 0) :
    braket (omegaP P Ω) (omegaP P Ω) = 1 ∧ P *ᵥ omegaP P Ω = omegaP P Ω ∧ braket (omegaP P Ω) Ω = ((vnorm (P *ᵥ Ω) : ℝ) : ℂ) ∧
      vnorm (P *ᵥ Ω) ^ 2 + vnorm ((1 - P) *ᵥ Ω) ^ 2 = 1 := by
  have hn : vnorm (P *ᵥ Ω) ≠ 0 := fun h => h0 (vnorm_eq_zero h)
  have hH : P.IsHermitian := hP.isSelfAdjoint
  have hPP : P *ᵥ (P *ᵥ Ω) = P *ᵥ Ω := by rw [mulVec_mulVec, hP.isIdempotentElem.eq]
  have h1 : braket (P *ᵥ Ω) Ω = ((vnorm (P *ᵥ Ω) ^ 2 : ℝ) : ℂ) := by
    rw [← braket_self_vnorm, braket_mulVec_of_isHermitian hH, braket_mulVec_of_isHermitian hH, hPP]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine braket_of_vnorm ?_
    rw [omegaP, vnorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (vnorm_nonneg _)), inv_mul_cancel₀ hn]
  · rw [omegaP, mulVec_smul, hPP]
  · rw [omegaP, braket_smul_left, h1, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    field_simp
  · have h2 : braket (P *ᵥ Ω) ((1 - P) *ᵥ Ω) = 0 := by
      rw [sub_mulVec, one_mulVec, braket_sub_right, h1, ← braket_self_vnorm, sub_self]
    have h3 := vnorm_add_sq h2
    rw [← add_mulVec, add_sub_cancel, one_mulVec, vnorm_of_unit hΩ] at h3
    linarith

/-- Lines 1383-1388: since `P_*Ω = Ω`, `‖|Ω⟩⟨Ω| - |ω⟩⟨ω|‖ = (1 - |⟨ω,Ω⟩|²)^{1/2} = ‖(1-P)Ω‖ ≤ ‖P - P_*‖`, which is at most `4q` by lines 1345-1372.
In particular `PΩ ≠ 0` if `‖P - P_*‖ < 1`. -/
theorem norm_ketbra_sub_omegaP (hP : IsStarProjection P) (hΩ : braket Ω Ω = 1) (hs : Ps *ᵥ Ω = Ω) (hlt : ‖P - Ps‖ < 1) :
    P *ᵥ Ω ≠ 0 ∧ ‖ketbra Ω Ω - ketbra (omegaP P Ω) (omegaP P Ω)‖ = √(1 - ‖braket (omegaP P Ω) Ω‖ ^ 2) ∧
      √(1 - ‖braket (omegaP P Ω) Ω‖ ^ 2) = vnorm ((1 - P) *ᵥ Ω) ∧ vnorm ((1 - P) *ᵥ Ω) ≤ ‖P - Ps‖ := by
  have h1 : vnorm ((1 - P) *ᵥ Ω) ≤ ‖P - Ps‖ := by
    have e : (1 - P) *ᵥ Ω = -((P - Ps) *ᵥ Ω) := by rw [sub_mulVec, sub_mulVec, one_mulVec, hs, neg_sub]
    rw [e, vnorm_neg]
    simpa [vnorm_of_unit hΩ] using vnorm_mulVec_le (P - Ps) Ω
  have h0 : P *ᵥ Ω ≠ 0 := fun h => by
    rw [sub_mulVec, one_mulVec, h, sub_zero, vnorm_of_unit hΩ] at h1
    linarith
  obtain ⟨w1, -, w3, w4⟩ := omegaP_spec hP hΩ h0
  refine ⟨h0, ?_, ?_, h1⟩
  · rw [norm_ketbra_sub_ketbra hΩ w1, ← star_braket (omegaP P Ω) Ω, norm_star]
  · rw [w3, Complex.norm_real, Real.norm_of_nonneg (vnorm_nonneg _), show 1 - vnorm (P *ᵥ Ω) ^ 2 = vnorm ((1 - P) *ᵥ Ω) ^ 2 by linarith,
      Real.sqrt_sq (vnorm_nonneg _)]

end omega

/-- Lines 1389-1392: if `P` commutes with `G₀` then `G - G_* = P G₀ P + u(|Ω⟩⟨Ω| - |ω⟩⟨ω|)`. The spectral projections commute with
`G₀`: `TwoWordData.commute`. -/
theorem sub_gStar {G₀ P : Matrix κ κ ℂ} (hP : IsStarProjection P) (hc : P * G₀ = G₀ * P) (u : ℝ) (Ω ω : κ → ℂ) :
    G₀ + (u : ℂ) • ketbra Ω Ω - gStar G₀ P u ω = P * G₀ * P + (u : ℂ) • (ketbra Ω Ω - ketbra ω ω) := by
  have h1 : P * P = P := hP.isIdempotentElem
  have h2 : P * G₀ * P = G₀ * P := by rw [hc, Matrix.mul_assoc, h1]
  have h3 : (1 - P) * G₀ * (1 - P) = G₀ - G₀ * P := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, h2, hc, sub_self, sub_zero]
  rw [gStar, h3, h2, smul_sub]
  abel

/-- What Section 4.1 uses of `G₀`, `P`, `ω`, `u`, with `ε = 5q`: (4.14) `‖G - G_*‖ ≤ ε u`, and `‖G₀w‖ ≥ 2u‖w‖` for `Pw = 0` (lines 1345-1372 and `T/8 ≥ 2u`). -/
structure Comparison (G₀ P : Matrix κ κ ℂ) (u ε : ℝ) (Ω ω : κ → ℂ) : Prop where
  herm : G₀.IsHermitian
  proj : IsStarProjection P
  comm : P * G₀ = G₀ * P
  hu : 0 < u
  unit : braket ω ω = 1
  mem : P *ᵥ ω = ω
  gap : ∀ w, P *ᵥ w = 0 → 2 * u * vnorm w ≤ vnorm (G₀ *ᵥ w)
  hε : ε < 1
  pert : ‖G₀ + (u : ℂ) • ketbra Ω Ω - gStar G₀ P u ω‖ ≤ ε * u

omit [Fintype κ] [DecidableEq κ] in
theorem isHermitian_ketbra_smul (u : ℝ) (ω : κ → ℂ) : ((u : ℂ) • ketbra ω ω).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, ketbra_conjTranspose, Complex.star_def, Complex.conj_ofReal]

namespace Comparison

variable {G₀ P : Matrix κ κ ℂ} {u ε : ℝ} {Ω ω : κ → ℂ} (h : Comparison G₀ P u ε Ω ω)
include h

theorem isHermitian_gStar : (gStar G₀ P u ω).IsHermitian := by
  have hP : Pᴴ = P := h.proj.isSelfAdjoint
  refine IsHermitian.add ?_ (isHermitian_ketbra_smul u ω)
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hP, h.herm.eq, Matrix.mul_assoc]

theorem isHermitian_G : (G₀ + (u : ℂ) • ketbra Ω Ω).IsHermitian := h.herm.add (isHermitian_ketbra_smul u Ω)

theorem gStar_mulVec (w : κ → ℂ) : gStar G₀ P u ω *ᵥ w = G₀ *ᵥ (w - P *ᵥ w) + (u * braket ω w) • ω := by
  have h1 : P * P = P := h.proj.isIdempotentElem
  have h3 : (1 - P) * G₀ * (1 - P) = G₀ * (1 - P) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, h.comm, Matrix.mul_assoc G₀ P, Matrix.mul_sub P, Matrix.mul_one, h1, sub_self,
      Matrix.mul_zero, sub_zero]
  rw [gStar, h3, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec, ketbra_mulVec, smul_smul]

theorem mulVec_sub_self (w : κ → ℂ) : P *ᵥ (w - P *ᵥ w) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, h.proj.isIdempotentElem.eq, sub_self]

theorem mulVec_G₀_of {w : κ → ℂ} (hw : P *ᵥ w = 0) : P *ᵥ (G₀ *ᵥ w) = 0 := by rw [mulVec_mulVec, h.comm, ← mulVec_mulVec, hw, mulVec_zero]

/-- On `ran P` the operator `G_*` is `u|ω⟩⟨ω|` (eigenvalues `0,0,0,u`, line 1402), and off `ran P` it is `G₀`. -/
theorem gStar_cases (w : κ → ℂ) : (P *ᵥ w = w → gStar G₀ P u ω *ᵥ w = (u * braket ω w) • ω) ∧ (P *ᵥ w = 0 → gStar G₀ P u ω *ᵥ w = G₀ *ᵥ w) := by
  refine ⟨fun hw => by rw [h.gStar_mulVec, hw, sub_self, mulVec_zero, zero_add], fun hw => ?_⟩
  have h1 : braket ω w = 0 := by rw [← h.mem, braket_mulVec_of_isHermitian h.proj.isSelfAdjoint, hw]; simp [braket]
  rw [h.gStar_mulVec, hw, sub_zero, h1, mul_zero, zero_smul, add_zero]

theorem gStar_omega : gStar G₀ P u ω *ᵥ ω = (u : ℂ) • ω := by rw [(h.gStar_cases ω).1 h.mem, h.unit, mul_one]

theorem braket_gStar (w : κ → ℂ) : braket ω (gStar G₀ P u ω *ᵥ w) = u * braket ω w := by
  rw [← braket_mulVec_of_isHermitian h.isHermitian_gStar, h.gStar_omega, braket_smul_left, Complex.star_def, Complex.conj_ofReal]

/-- Lines 1402-1408: `u` is a simple eigenvalue of `G_*` (its eigenvectors are the multiples of `ω`), every other eigenvalue has distance at least `u`
from `u`, and `G` has an eigenvalue `μ` with `|μ - u| ≤ ε u`, `ε = 5q`. The premises lines 1345-1372 and (4.14) are the fields `gap`, `pert`. -/
theorem spectrum_gStar : (gStar G₀ P u ω *ᵥ ω = (u : ℂ) • ω ∧ ∀ w, gStar G₀ P u ω *ᵥ w = (u : ℂ) • w → w = braket ω w • ω) ∧
    (∀ (E : ℝ) (w : κ → ℂ), w ≠ 0 → gStar G₀ P u ω *ᵥ w = (E : ℂ) • w → E ≠ u → u ≤ |E - u|) ∧
    ∃ (μ : ℝ) (φ : κ → ℂ), |μ - u| ≤ ε * u ∧ braket φ φ = 1 ∧ (G₀ + (u : ℂ) • ketbra Ω Ω) *ᵥ φ = (μ : ℂ) • φ := by
  have hu := h.hu
  -- an eigenvector orthogonal to `ω`: `E = 0` or it lies off `ran P`
  have key : ∀ (E : ℝ) (w : κ → ℂ), braket ω w = 0 → gStar G₀ P u ω *ᵥ w = (E : ℂ) • w → E ≠ 0 → 2 * u * vnorm w ≤ |E| * vnorm w := by
    intro E w h1 h2 h3
    have h4 : P *ᵥ w = 0 := by
      have h5 := congrArg (fun x => P *ᵥ x) h2
      rw [h.gStar_mulVec, h1, mul_zero, zero_smul, add_zero, h.mulVec_G₀_of (h.mulVec_sub_self w), mulVec_smul] at h5
      exact (smul_eq_zero.1 h5.symm).resolve_left (by exact_mod_cast h3)
    have h5 := h.gap w h4
    rwa [← (h.gStar_cases w).2 h4, h2, vnorm_smul, Complex.norm_real, Real.norm_eq_abs] at h5
  refine ⟨⟨h.gStar_omega, fun w hw => ?_⟩, fun E w hw hE hne => ?_, ?_⟩
  · have h1 : braket ω (w - braket ω w • ω) = 0 := by rw [braket_sub_right, braket_smul_right, h.unit, mul_one, sub_self]
    have h2 : gStar G₀ P u ω *ᵥ (w - braket ω w • ω) = (u : ℂ) • (w - braket ω w • ω) := by
      rw [mulVec_sub, mulVec_smul, hw, h.gStar_omega, smul_sub, smul_comm]
    have h3 := key u _ h1 h2 hu.ne'
    rw [abs_of_pos hu] at h3
    have h4 : vnorm (w - braket ω w • ω) = 0 := by nlinarith [vnorm_nonneg (w - braket ω w • ω)]
    exact sub_eq_zero.1 (vnorm_eq_zero h4)
  · have h1 : braket ω w = 0 := by
      have h2 := h.braket_gStar w
      rw [hE, braket_smul_right] at h2
      by_contra h3
      exact hne (by exact_mod_cast mul_right_cancel₀ h3 h2)
    rcases eq_or_ne E 0 with h0 | h0
    · rw [h0, zero_sub, abs_neg, abs_of_pos hu]
    · have h2 := le_of_mul_le_mul_right (key E w h1 hE h0) (lt_of_le_of_ne (vnorm_nonneg w) fun e => hw (vnorm_eq_zero e.symm))
      have h3 := abs_sub_abs_le_abs_sub E u
      rw [abs_of_pos hu] at h3
      linarith
  · -- Weyl: the ordered eigenvalue of `G` with the index of `u`
    have hG := h.isHermitian_G
    have hS := h.isHermitian_gStar
    have h1 : (u : ℂ) ∈ (gStar G₀ P u ω).charpoly.roots := by
      rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, ← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.spectrum_mulVecLin]
      refine Module.End.HasEigenvalue.mem_spectrum (Module.End.hasEigenvalue_of_hasEigenvector (x := ω) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h0 => ?_⟩)
      · rw [Matrix.mulVecLin_apply]; exact h.gStar_omega
      · have h2 := h.unit
        rw [h0] at h2; simp [braket] at h2
    rw [hS.roots_charpoly_eq_eigenvalues₀] at h1
    obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 h1
    have hk' : hS.eigenvalues₀ k = u := Complex.ofReal_injective hk
    have h2 := abs_eigenvalues₀_sub_le hG hS k
    rw [hk'] at h2
    obtain ⟨i, hi⟩ := (Fintype.equivOfCardEq (Fintype.card_fin _) : Fin (Fintype.card κ) ≃ κ).symm.surjective k
    have h3 : hG.eigenvalues i = hG.eigenvalues₀ k := congrArg hG.eigenvalues₀ hi
    exact ⟨hG.eigenvalues i, _, by rw [h3]; exact h2.trans h.pert, (braket_eigenvectorBasis hG i i).trans (by simp),
      mulVec_eigenvectorBasis_ofReal hG i⟩

/-- Lines 1409-1414: for a unit eigenvector `φ` of `G` with eigenvalue `μ`, `|μ - u| ≤ εu`:
`(1-ε) u ‖(1-|ω⟩⟨ω|)φ‖ ≤ ‖(G_* - μ)(1-|ω⟩⟨ω|)φ‖ ≤ ‖G_* - G‖ ≤ ε u`, `ε = 5q`. -/
theorem norm_component_le {μ : ℝ} (hμ : |μ - u| ≤ ε * u) {φ : κ → ℂ} (hφ : braket φ φ = 1) (hE : (G₀ + (u : ℂ) • ketbra Ω Ω) *ᵥ φ = (μ : ℂ) • φ) :
    let w := (1 - ketbra ω ω) *ᵥ φ
    (1 - ε) * u * vnorm w ≤ vnorm (gStar G₀ P u ω *ᵥ w - (μ : ℂ) • w) ∧
      vnorm (gStar G₀ P u ω *ᵥ w - (μ : ℂ) • w) ≤ ‖G₀ + (u : ℂ) • ketbra Ω Ω - gStar G₀ P u ω‖ ∧ (1 - ε) * vnorm w ≤ ε := by
  intro w
  have hu := h.hu
  have hw : w = φ - braket ω φ • ω := one_sub_ketbra_mulVec ω φ
  have hw0 : braket ω w = 0 := by rw [hw, braket_sub_right, braket_smul_right, h.unit, mul_one, sub_self]
  have hμ1 := abs_le.1 hμ
  have hε := h.hε
  have hμ0 : (1 - ε) * u ≤ μ := by linarith
  have hμpos : 0 < μ := lt_of_lt_of_le (mul_pos (by linarith) hu) hμ0
  have h1 : (1 - ε) * u * vnorm w ≤ vnorm (gStar G₀ P u ω *ᵥ w - (μ : ℂ) • w) := by
    set a := P *ᵥ w with ha
    set b := w - P *ᵥ w with hb
    have hPb : P *ᵥ b = 0 := h.mulVec_sub_self w
    have hab : w = a + b := by rw [ha, hb]; abel
    have orth : ∀ y, P *ᵥ y = 0 → ∀ c : ℂ, braket (c • a) y = 0 := fun y hy c => by
      rw [braket_smul_left, ha, braket_mulVec_of_isHermitian h.proj.isSelfAdjoint, hy]; simp [braket]
    have e1 : gStar G₀ P u ω *ᵥ w - (μ : ℂ) • w = (-(μ : ℂ)) • a + (G₀ *ᵥ b - (μ : ℂ) • b) := by
      rw [h.gStar_mulVec, hw0, mul_zero, zero_smul, add_zero, ← hb]
      conv_lhs => rw [hab]
      rw [smul_add, neg_smul]; abel
    have hPy : P *ᵥ (G₀ *ᵥ b - (μ : ℂ) • b) = 0 := by rw [mulVec_sub, mulVec_smul, hPb, h.mulVec_G₀_of hPb, smul_zero, sub_zero]
    have h2 : (1 - ε) * u * vnorm b ≤ vnorm (G₀ *ᵥ b - (μ : ℂ) • b) := by
      have h3 := h.gap b hPb
      have h4 := vnorm_add_le (G₀ *ᵥ b - (μ : ℂ) • b) ((μ : ℂ) • b)
      rw [sub_add_cancel, vnorm_smul, Complex.norm_real, Real.norm_of_nonneg hμpos.le] at h4
      have h5 : μ * vnorm b ≤ (1 + ε) * u * vnorm b := mul_le_mul_of_nonneg_right (by linarith) (vnorm_nonneg b)
      linarith
    have h3 : (1 - ε) * u * vnorm a ≤ vnorm ((-(μ : ℂ)) • a) := by
      rw [vnorm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hμpos.le]
      exact mul_le_mul_of_nonneg_right hμ0 (vnorm_nonneg a)
    have hc : 0 ≤ (1 - ε) * u := (mul_pos (by linarith) hu).le
    refine le_of_sq_le_sq_real ?_ (vnorm_nonneg _)
    rw [e1, vnorm_add_sq (orth _ hPy _), mul_pow]
    have h4 : vnorm w ^ 2 = vnorm a ^ 2 + vnorm b ^ 2 := by
      conv_lhs => rw [hab]
      have := orth b hPb 1
      rw [one_smul] at this
      exact vnorm_add_sq this
    have h5 := pow_le_pow_left₀ (mul_nonneg hc (vnorm_nonneg a)) h3 2
    have h6 := pow_le_pow_left₀ (mul_nonneg hc (vnorm_nonneg b)) h2 2
    rw [h4, mul_add, ← mul_pow, ← mul_pow]
    exact add_le_add h5 h6
  have h2 : vnorm (gStar G₀ P u ω *ᵥ w - (μ : ℂ) • w) ≤ ‖G₀ + (u : ℂ) • ketbra Ω Ω - gStar G₀ P u ω‖ := by
    set y := (G₀ + (u : ℂ) • ketbra Ω Ω - gStar G₀ P u ω) *ᵥ φ with hy
    have hy1 : y = (μ : ℂ) • φ - gStar G₀ P u ω *ᵥ φ := by rw [hy, sub_mulVec, hE]
    have e : gStar G₀ P u ω *ᵥ w - (μ : ℂ) • w = -(y - braket ω y • ω) := by
      rw [hy1, braket_sub_right, braket_smul_right, h.braket_gStar, hw, mulVec_sub, mulVec_smul, h.gStar_omega, smul_sub, smul_smul, smul_smul, sub_smul,
        mul_comm (braket ω φ) (u : ℂ)]
      abel
    have h3 := vnorm_sub_braket_smul (b := y) h.unit
    have h4 : vnorm (y - braket ω y • ω) ≤ vnorm y := le_of_sq_le_sq_real (by rw [h3]; linarith [sq_nonneg ‖braket ω y‖]) (vnorm_nonneg _)
    rw [e, vnorm_neg]
    refine h4.trans ?_
    have h5 := vnorm_mulVec_le (G₀ + (u : ℂ) • ketbra Ω Ω - gStar G₀ P u ω) φ
    rwa [vnorm_of_unit hφ, mul_one] at h5
  refine ⟨h1, h2, ?_⟩
  have h3 := h1.trans (h2.trans h.pert)
  exact le_of_mul_le_mul_right (by linarith) hu

end Comparison

omit [DecidableEq κ] in
/-- A unit vector multiplied by a phase so that `⟨a,φ⟩ ≥ 0`. -/
theorem exists_phase (a φ : κ → ℂ) : ∃ (c : ℂ) (x : ℝ), star c * c = 1 ∧ 0 ≤ x ∧ braket a (c • φ) = x := by
  by_cases h : braket a φ = 0
  · exact ⟨1, 0, by simp, le_rfl, by simp [h]⟩
  · exact ⟨phaseOf (braket a φ), _, star_phaseOf_mul_self h, norm_nonneg _, by rw [braket_smul_right, phaseOf_mul_self]⟩

end SpinCorrelations

end
