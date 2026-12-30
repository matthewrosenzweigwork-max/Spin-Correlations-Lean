module

public import SpinCorrelations.Lib.Matrix.EdgeState
public import SpinCorrelations.Lib.Matrix.TwoWordEigen
public import SpinCorrelations.Definitions

/-! Two printed places stated in full: the trial vector of lines 538-541, and the levels of `G_*` in lines 1404-1405. -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

variable {m : ℕ}

/-- Lines 538-541, with the indices of the text: for `u_j = trialVec v t (j-1)`, `d_j = s^j·v`, `D = 2^{m-1}`,
`u_1 = 1` and `u_{j+1} = -(d_j/t) u_j = (-1)^j ∏_{i=1}^j d_i/t` for `1 ≤ j < D`. -/
theorem trialVec_display (v : Fin m → ℝ) (t : ℝ) :
    let u : ℕ → ℝ := fun j => trialVec v t (j - 1)
    let d : ℕ → ℝ := fun j => signDot (signSeq m j) v
    u 1 = 1 ∧ ∀ j, 1 ≤ j → j < 2 ^ (m - 1) → u (j + 1) = -(d j / t) * u j ∧ -(d j / t) * u j = (-1) ^ j * ∏ i ∈ Finset.Icc 1 j, d i / t := by
  intro u d
  have h : ∀ j, 1 ≤ j → u (j + 1) = -(d j / t) * u j := fun j hj => by
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    exact trialVec_succ v t l
  refine ⟨trialVec_zero v t, fun j hj _ => ⟨h j hj, (h j hj).symm.trans ?_⟩⟩
  change (-1) ^ j * ∏ i ∈ Finset.range j, signDot (signSeq m (i + 1)) v / t = _
  congr 1
  rw [Finset.range_eq_Ico, Finset.prod_Ico_add' (fun i => signDot (signSeq m i) v / t) 0 j 1]
  rfl

/-- The range of a projection of trace `n` has an orthonormal basis of `n` vectors. -/
theorem exists_basis_of_isStarProjection {κ : Type*} [Fintype κ] [DecidableEq κ] {Q : Matrix κ κ ℂ} (hQ : IsStarProjection Q) {n : ℕ}
    (ht : Q.trace = n) : ∃ e : Fin n → κ → ℂ, (∀ i j, braket (e i) (e j) = if i = j then 1 else 0) ∧ (∀ i, Q *ᵥ e i = e i) ∧
      ∀ w, Q *ᵥ w = ∑ i, braket (e i) w • e i := by
  classical
  have hH : Q.IsHermitian := hQ.isSelfAdjoint
  have h1 : ∀ i, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := fun i => by
    have h2 := mulVec_eigenvectorBasis_ofReal hH i
    have h3 : Q *ᵥ (Q *ᵥ ⇑(hH.eigenvectorBasis i)) = Q *ᵥ ⇑(hH.eigenvectorBasis i) := by rw [mulVec_mulVec, hQ.isIdempotentElem.eq]
    rw [h2, mulVec_smul, h2] at h3
    have h4 := congrArg (braket ⇑(hH.eigenvectorBasis i)) h3
    rw [braket_smul_right, braket_smul_right, braket_eigenvectorBasis, ite_eq_left rfl, mul_one] at h4
    have h5 : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by exact_mod_cast h4
    rcases eq_or_ne (hH.eigenvalues i) 0 with h6 | h6
    · exact Or.inl h6
    · exact Or.inr (mul_left_cancel₀ h6 (by rw [h5, mul_one]))
  obtain ⟨s, hs⟩ : ∃ s : Finset κ, ∀ i, i ∈ s ↔ hH.eigenvalues i = 1 := ⟨Finset.univ.filter fun i => hH.eigenvalues i = 1, by simp⟩
  have hc : s.card = n := by
    have h2 : Q.trace = ∑ i, (hH.eigenvalues i : ℂ) := by
      have h3 := trace_eigDiag hH fun x => (x : ℂ)
      rwa [eigDiag_id] at h3
    have h3 : ∑ i, (hH.eigenvalues i : ℂ) = ∑ i, if i ∈ s then (1 : ℂ) else 0 := Finset.sum_congr rfl fun i _ => by
      rcases h1 i with h4 | h4
      · rw [ite_eq_right (fun h => by rw [(hs i).1 h] at h4; exact one_ne_zero h4), h4, Complex.ofReal_zero]
      · rw [ite_eq_left ((hs i).2 h4), h4, Complex.ofReal_one]
    rw [ht, h3, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    exact_mod_cast h2.symm
  let g : Fin n ≃ s := (s.equivFinOfCardEq hc).symm
  have he : ∀ i, Q *ᵥ ⇑(hH.eigenvectorBasis (g i)) = ⇑(hH.eigenvectorBasis (g i)) := fun i => by
    rw [mulVec_eigenvectorBasis_ofReal, (hs _).1 (g i).2, Complex.ofReal_one, one_smul]
  refine ⟨fun i => ⇑(hH.eigenvectorBasis (g i)), fun i j => ?_, he, fun w => ?_⟩
  · rw [braket_eigenvectorBasis]
    by_cases h : i = j
    · rw [h, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (g.injective (Subtype.ext h'))]
  · have h2 : Q = ∑ i, ketbra ⇑(hH.eigenvectorBasis (g i)) ⇑(hH.eigenvectorBasis (g i)) := by
      refine ext_eigenvectorBasis hH fun j => ?_
      simp only [Matrix.sum_mulVec, ketbra_mulVec, braket_eigenvectorBasis]
      by_cases hj : j ∈ s
      · rw [Finset.sum_eq_single (g.symm ⟨j, hj⟩)]
        · rw [Equiv.apply_symm_apply, ite_eq_left rfl, one_smul, mulVec_eigenvectorBasis_ofReal, (hs j).1 hj, Complex.ofReal_one, one_smul]
        · intro i _ hi
          rw [ite_eq_right fun h => hi (by rw [Equiv.eq_symm_apply]; exact Subtype.ext h), zero_smul]
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero fun i _ => by rw [ite_eq_right fun h : ((g i : s) : κ) = j => hj (h ▸ (g i).2), zero_smul], mulVec_eigenvectorBasis_ofReal,
          (h1 j).resolve_right fun h => hj ((hs j).2 h), Complex.ofReal_zero, zero_smul]
    conv_lhs => rw [h2]
    simp only [Matrix.sum_mulVec, ketbra_mulVec]

/-- Lines 1404-1405: "On the range of `P`, the eigenvalues of `G_*` are `0,0,0,u`. On its orthogonal complement, they have modulus at least `T/8 ≥ 2u`."
The premises are those of (4.14): `r ∈ 𝒟_m`, `2^{14-3r} ≤ λ ≤ 1`, `ξ_F ∈ [1/2,1]`, `T = γ^k`, `q = 2^{-12}γ^8`, `u = λγ^{k+r}ξ_F`, and the event for the two
words. The first sentence: `ran P` has an orthonormal basis of four eigenvectors of `G_*` for `0, 0, 0, u`, the last one being `ω`. The second: if `Pw = 0`
and `w ≠ 0` is an eigenvector of `G_*` for `E`, then `|E| ≥ T/8`; and `T/8 ≥ 2u`. -/
theorem TwoWordData.levels_gStar {γ lam ξ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ} (hm : 8 ≤ m) (hr : r ∈ bridgeDist m)
    (hlam : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam) (h1 : lam ≤ 1) (hξ : 1 / 2 ≤ ξ) (hξ1 : ξ ≤ 1) {vL vR : Fin m → ℝ} {tL tR : ℝ}
    {PL PR : Matrix (SignVec m) (SignVec m) ℂ} (h : TwoWordData m vL tL vR tR (γ ^ wordLen m) ((2 : ℝ)⁻¹ ^ 12 * γ ^ 8) PL PR) :
    let T := γ ^ wordLen m
    let u := lam * γ ^ (wordLen m + r) * ξ
    let P := PL ⊗ₖ PR
    let ω := omegaP P (omegaSign m)
    let Gs := gStar (opG₀ vL tL vR tR) P u ω
    (∃ e : Fin 4 → SignVec m × SignVec m → ℂ, (∀ i j, braket (e i) (e j) = if i = j then 1 else 0) ∧ (∀ i, P *ᵥ e i = e i) ∧
        (∀ w, P *ᵥ w = w → w = ∑ i, braket (e i) w • e i) ∧ e 3 = ω ∧ ∀ i, Gs *ᵥ e i = (((![0, 0, 0, u] : Fin 4 → ℝ) i : ℝ) : ℂ) • e i) ∧
      (∀ (E : ℝ) (w : SignVec m × SignVec m → ℂ), P *ᵥ w = 0 → w ≠ 0 → Gs *ᵥ w = (E : ℂ) • w → T / 8 ≤ |E|) ∧ 2 * u ≤ T / 8 := by
  intro T u P ω Gs
  obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.1 hr
  have hγ1 : γ ≤ 1 := by linarith
  have hD4 : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
  have hD2 : 2 ≤ 2 ^ (m - 1) := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have h28 : 2 ≤ r := le_trans (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hm : 2 ^ 8 ≤ 2 ^ m)) hr1
  have h0 : 0 < lam := (zpow_pos two_pos _).trans_le hlam
  obtain ⟨-, b2, b3, hu, b5⟩ := bridge_bounds hγ hγ8 h0 h1 hξ hξ1 (k := wordLen m) h28 h.hq (four_mul_pow_le hγ hγ1 hD2 (hD4 ▸ hr2) hlam)
  have huT : u ≤ T / 16 := b2.trans b3
  have hc := h.comparison hu huT b5
  have hP : IsStarProjection P := h.isProj
  have hPP : P * P = P := hP.isIdempotentElem
  have hPH : P.IsHermitian := hP.isSelfAdjoint
  have hω : braket ω ω = 1 := hc.unit
  have hPω : P *ᵥ ω = ω := hc.mem
  refine ⟨?_, fun E w hw hw0 hE => h.le_norm_opG₀.2 E w hw hw0 (((hc.gStar_cases w).2 hw).symm.trans hE), by linarith⟩
  -- the rest of the range: `P - |ω⟩⟨ω|` has trace `3`
  have hK : ketbra ω ω * ketbra ω ω = ketbra ω ω := by
    refine Matrix.ext_of_mulVec_single fun s => ?_
    rw [← mulVec_mulVec, ketbra_mulVec ω ω (Pi.single s 1), mulVec_smul, ketbra_mulVec, hω, one_smul]
  have hPK : P * ketbra ω ω = ketbra ω ω := by unfold ketbra; rw [mul_vecMulVec, hPω]
  have hKP : ketbra ω ω * P = ketbra ω ω := by
    have h2 := congrArg conjTranspose hPK
    rwa [conjTranspose_mul, ketbra_conjTranspose, hPH.eq] at h2
  have hQ : IsStarProjection (P - ketbra ω ω) := by
    refine ⟨?_, ?_⟩
    · change (P - ketbra ω ω) * (P - ketbra ω ω) = _
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, hPK, hKP, hK, sub_self, sub_zero]
    · exact hPH.sub (ketbra_conjTranspose ω ω)
  have hq4 : (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 < 1 / 4 := lt_of_le_of_lt h.hq' (by norm_num)
  have htr : (P - ketbra ω ω).trace = ((3 : ℕ) : ℂ) := by
    rw [trace_sub, trace_ketbra_self, hω, trace_kronecker, (rank_central vL h.hm h.tL_pos h.hq hq4 h.fL h.pL).2.2.1,
      (rank_central vR h.hm h.tR_pos h.hq hq4 h.fR h.pR).2.2.1]
    norm_num
  obtain ⟨e, e1, e2, e3⟩ := exists_basis_of_isStarProjection hQ htr
  have e4 : ∀ i, braket ω (e i) = 0 := fun i => by
    rw [← e2 i, ← braket_mulVec_of_isHermitian (show (P - ketbra ω ω).IsHermitian from hQ.isSelfAdjoint), sub_mulVec, hPω, ketbra_mulVec, hω, one_smul,
      sub_self]
    simp [braket]
  have e5 : ∀ i, braket (e i) ω = 0 := fun i => by rw [← star_braket, e4, star_zero]
  have e6 : ∀ i, P *ᵥ e i = e i := fun i => by
    have h2 := e2 i
    rwa [sub_mulVec, ketbra_mulVec, e4, zero_smul, sub_zero] at h2
  have e7 : ∀ i, Gs *ᵥ e i = ((0 : ℝ) : ℂ) • e i := fun i => by
    rw [(hc.gStar_cases (e i)).1 (e6 i), e4, mul_zero, zero_smul, Complex.ofReal_zero, zero_smul]
  refine ⟨![e 0, e 1, e 2, ω], fun i j => ?_, fun i => ?_, fun w hw => ?_, rfl, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [e1, e4, e5, hω]
  · fin_cases i
    exacts [e6 0, e6 1, e6 2, hPω]
  · have h2 := e3 w
    rw [sub_mulVec, hw, ketbra_mulVec, sub_eq_iff_eq_add, Fin.sum_univ_three] at h2
    rw [Fin.sum_univ_four]
    exact h2
  · fin_cases i
    exacts [e7 0, e7 1, e7 2, hc.gStar_omega]

end SpinCorrelations

end
