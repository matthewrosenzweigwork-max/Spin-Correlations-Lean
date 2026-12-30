module

public import SpinCorrelations.Lib.Matrix.EdgeState
public import SpinCorrelations.Lib.Matrix.SpectralProj

/-! The doublet lemma: the central pair of eigenvalues of `K(v,t)` and its spectral projection (lines 521-555). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

theorem opK_isHermitian (v : Fin m → ℝ) (t : ℝ) : (opK v t).IsHermitian := by
  unfold opK
  refine (isHermitian_diagonal_of_self_adjoint _ (funext fun s => Complex.conj_ofReal _)).add ?_
  rw [IsHermitian, conjTranspose_smul, opV_isHermitian m]
  simp

/-- The noncentral singular values of `M`. -/
noncomputable def upperLevels (v : Fin m → ℝ) (t : ℝ) : Multiset ℝ := (Multiset.range (2 ^ (m - 1) - 1)).map (sv (matM v t))

theorem card_upperLevels (v : Fin m → ℝ) (t : ℝ) : (upperLevels v t).card = 2 ^ (m - 1) - 1 := by simp [upperLevels]

theorem sMin_eq_sv_last (v : Fin m → ℝ) (t : ℝ) : sMin (matM v t) = sv (matM v t) (2 ^ (m - 1) - 1) := by
  have : Nonempty (Fin (2 ^ (m - 1))) := ⟨⟨0, by positivity⟩⟩
  rw [sMin_eq_sv, Fintype.card_fin]

theorem sMin_nonneg (v : Fin m → ℝ) (t : ℝ) : 0 ≤ sMin (matM v t) := by rw [sMin_eq_sv_last]; exact sv_nonneg _ _

theorem sMin_le_of_mem_upperLevels {v : Fin m → ℝ} {t E : ℝ} (hE : E ∈ upperLevels v t) : sMin (matM v t) ≤ E := by
  obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.1 hE
  rw [sMin_eq_sv_last]
  exact sv_antitone _ (Multiset.mem_range.1 hn).le

/-- The eigenvalues of `K(v,t)` with multiplicity: `±s_min(M)` and the pairs `±E` of the other singular values. -/
theorem roots_charpoly_opK_central (hm : 1 ≤ m) (v : Fin m → ℝ) (t : ℝ) :
    (opK v t).charpoly.roots =
      (({sMin (matM v t), -sMin (matM v t)} + (upperLevels v t + (upperLevels v t).map fun E => -E) : Multiset ℝ)).map Complex.ofReal := by
  have hD : 2 ^ (m - 1) - 1 + 1 = 2 ^ (m - 1) := Nat.sub_add_cancel Nat.one_le_two_pow
  have h1 := map_sqrt_eigenvalues (matM v t)
  have hR : Multiset.range (2 ^ (m - 1)) = (2 ^ (m - 1) - 1) ::ₘ Multiset.range (2 ^ (m - 1) - 1) := by
    rw [← Multiset.range_succ, Nat.succ_eq_add_one, hD]
  rw [Fintype.card_fin, hR, Multiset.map_cons, ← sMin_eq_sv_last] at h1
  have h2 := congrArg (Multiset.map fun x : ℝ => (x : ℂ)) h1
  have h3 := congrArg (Multiset.map fun x : ℝ => ((-x : ℝ) : ℂ)) h1
  rw [Multiset.map_map] at h2 h3
  rw [roots_charpoly_opK hm]
  refine (congrArg₂ (· + ·) h2 h3).trans ?_
  change _ = Multiset.map _ ((sMin (matM v t) ::ₘ {-sMin (matM v t)}) + _)
  simp only [Multiset.map_cons, Multiset.map_add, Multiset.map_map, upperLevels, Function.comp_def, Multiset.cons_add,
    Multiset.singleton_add, Multiset.add_cons]
  exact Multiset.cons_swap _ _ _

section bounds
variable (v : Fin m → ℝ) {t q : ℝ}

theorem abs_sub_le_of_mem_upperLevels {v : Fin m → ℝ} (ht : 0 < t) (hq : 0 < q)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t) {E : ℝ} (hE : E ∈ upperLevels v t) : |E - t| ≤ q * t := by
  obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.1 hE
  exact (abs_sv_matM_sub_le v ht.le (by positivity) hd (by have := Multiset.mem_range.1 hn; omega)).2.2

theorem sMin_le_mul_pow (ht : 0 < t) (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t) :
    sMin (matM v t) ≤ t * q ^ (2 ^ (m - 1)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sMin_matM_le v ht hd
  rw [h1]
  exact h2.trans (h3.trans (h4.le.trans h5))

theorem mul_pow_le_mul (ht : 0 < t) (hq : 0 < q) (hq4 : q < 1 / 4) : t * q ^ (2 ^ (m - 1)) ≤ t * q :=
  mul_le_mul_of_nonneg_left (pow_le_of_le_one hq.le (by linarith) (by positivity)) ht.le

/-- Every `|s·v|` is some `|d_j|`, so `‖diag(s·v)‖ ≤ c`. -/
theorem norm_diagonal_signDot_le (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ c) :
    ‖(diagonal (fun s : SignVec m => (signDot s v : ℂ)) : Matrix _ _ ℂ)‖ ≤ c := by
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hc).2 fun s => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨j, hj, h | h⟩ := exists_signSeq hm s
  · rw [h]; exact hd j hj.1 hj.2
  · rw [h, signDot_not, abs_neg]; exact hd j hj.1 hj.2

/-- Line 548: `V² = 1 - P_0` and `‖K P‖ ≤ s_min(M) ≤ t q^D` for the spectral projection `P` of the central pair. -/
theorem norm_opK_mul_le (hm : 1 ≤ m) (ht : 0 < t) (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t)
    {P : Matrix (SignVec m) (SignVec m) ℂ} (hP : IsSpectralProjection (opK v t) {sMin (matM v t), -sMin (matM v t)} P) :
    opV m * opV m = 1 - projP0 m ∧ ‖opK v t * P‖ ≤ sMin (matM v t) ∧ ‖opK v t * P‖ ≤ t * q ^ (2 ^ (m - 1)) := by
  have h : ‖opK v t * P‖ ≤ sMin (matM v t) := by
    refine hP.norm_mul_le (opK_isHermitian v t) (sMin_nonneg v t) ?_
    rintro x (rfl | rfl)
    · rw [abs_of_nonneg (sMin_nonneg v t)]
    · rw [abs_neg, abs_of_nonneg (sMin_nonneg v t)]
  exact ⟨opV_mul_opV hm, h, h.trans (sMin_le_mul_pow v ht hd)⟩

theorem trace_projP0 (hm : 1 ≤ m) : (projP0 m).trace = 2 := by
  have hD : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have h : ∀ φ : SignVec m → ℂ, (ketbra φ φ).trace = braket φ φ := fun φ => by
    rw [ketbra, trace_vecMulVec, braket, dotProduct_comm]
  unfold projP0
  rw [trace_add, h, h, braket_pVec_pVec hm ⟨le_rfl, hD⟩ ⟨le_rfl, hD⟩, braket_qVec_qVec hm ⟨hD, le_rfl⟩ ⟨hD, le_rfl⟩]
  norm_num

theorem isStarProjection_projP0 (hm : 1 ≤ m) : IsStarProjection (projP0 m) := ⟨(projP0_isProjection_aux hm).2, (projP0_isProjection_aux hm).1⟩

/-- Lines 548-549: `t q^D < (1-q) t`, all eigenvalues other than the central two (counted with multiplicity) have modulus at least
`(1-q) t`, so `P` has rank two, like `P_0`. -/
theorem rank_central (hm : 1 ≤ m) (ht : 0 < t) (hq : 0 < q) (hq4 : q < 1 / 4)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t)
    {P : Matrix (SignVec m) (SignVec m) ℂ} (hP : IsSpectralProjection (opK v t) {sMin (matM v t), -sMin (matM v t)} P) :
    t * q ^ (2 ^ (m - 1)) < (1 - q) * t ∧ (∀ E ∈ upperLevels v t, (1 - q) * t ≤ |E| ∧ (1 - q) * t ≤ |-E|) ∧
      P.trace = 2 ∧ P.rank = 2 ∧ (projP0 m).rank = 2 := by
  classical
  have h1 : t * q ^ (2 ^ (m - 1)) < (1 - q) * t := by
    have := mul_pow_le_mul (m := m) ht hq hq4
    nlinarith
  have h2 : ∀ E ∈ upperLevels v t, (1 - q) * t ≤ E := fun E hE => by
    have := (abs_le.1 (abs_sub_le_of_mem_upperLevels ht hq hd hE)).1
    linarith
  have hσ := sMin_le_mul_pow v ht hd
  have hσ0 := sMin_nonneg v t
  have hK := opK_isHermitian v t
  have h3 : P.trace = 2 := by
    rw [hP.trace_eq hK, roots_charpoly_opK_central hm, Multiset.countP_map]
    have e : (Multiset.filter (fun x : ℝ => (x : ℂ).re ∈ ({sMin (matM v t), -sMin (matM v t)} : Set ℝ))
        ({sMin (matM v t), -sMin (matM v t)} + (upperLevels v t + (upperLevels v t).map fun E => -E) : Multiset ℝ)) =
          {sMin (matM v t), -sMin (matM v t)} := by
      rw [Multiset.filter_add, Multiset.filter_eq_self.2, Multiset.filter_eq_nil.2, add_zero]
      · intro x hx hx'
        have hpos : 0 < (1 - q) * t := by nlinarith
        simp only [Complex.ofReal_re, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
        rcases Multiset.mem_add.1 hx with hx | hx
        · have := h2 x hx
          rcases hx' with h | h <;> linarith
        · obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.1 hx
          have := h2 E hE
          rcases hx' with h | h <;> linarith
      · intro x hx
        simpa using hx
    have e' := congrArg (fun s : Multiset ℝ => ((s.card : ℕ) : ℂ)) e
    refine Eq.trans (by congr!) (e'.trans (by norm_num))
  refine ⟨h1, fun E hE => ?_, h3, ?_, ?_⟩
  · rw [abs_neg]; exact ⟨(h2 E hE).trans (le_abs_self E), (h2 E hE).trans (le_abs_self E)⟩
  · have := (trace_eq_rank (hP.isStarProjection hK)).symm.trans h3
    exact_mod_cast this
  · have := (trace_eq_rank (isStarProjection_projP0 hm)).symm.trans (trace_projP0 hm)
    exact_mod_cast this

/-- Lines 549-555: `‖P - P_0‖ = ‖(1 - P_0) P‖ = ‖V P‖ ≤ t⁻¹ (‖K P‖ + ‖diag(s·v) P‖) ≤ q^D + q ≤ 2q`. -/
theorem norm_sub_projP0_le (hm : 1 ≤ m) (ht : 0 < t) (hq : 0 < q) (hq4 : q < 1 / 4)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t)
    {P : Matrix (SignVec m) (SignVec m) ℂ} (hP : IsSpectralProjection (opK v t) {sMin (matM v t), -sMin (matM v t)} P) :
    ‖P - projP0 m‖ = ‖(1 - projP0 m) * P‖ ∧ ‖(1 - projP0 m) * P‖ = ‖opV m * P‖ ∧
      ‖opV m * P‖ ≤ t⁻¹ * (‖opK v t * P‖ + ‖diagonal (fun s : SignVec m => (signDot s v : ℂ)) * P‖) ∧
      t⁻¹ * (‖opK v t * P‖ + ‖diagonal (fun s : SignVec m => (signDot s v : ℂ)) * P‖) ≤ q ^ (2 ^ (m - 1)) + q ∧
      q ^ (2 ^ (m - 1)) + q ≤ 2 * q := by
  have hK := opK_isHermitian v t
  have hPs := hP.isStarProjection hK
  have hP0 := isStarProjection_projP0 hm
  obtain ⟨-, -, h3, -⟩ := rank_central v hm ht hq hq4 hd hP
  refine ⟨norm_sub_eq_of_trace_eq hPs hP0 (h3.trans (trace_projP0 hm).symm), ?_, ?_, ?_, ?_⟩
  · have h1 : ((1 - projP0 m) * P)ᴴ * ((1 - projP0 m) * P) = (opV m * P)ᴴ * (opV m * P) := by
      have hQ : IsStarProjection (1 - projP0 m) := hP0.one_sub
      have hQ1 : (1 - projP0 m)ᴴ = 1 - projP0 m := hQ.isSelfAdjoint
      have hQ2 : (1 - projP0 m) * (1 - projP0 m) = 1 - projP0 m := hQ.isIdempotentElem
      rw [conjTranspose_mul, conjTranspose_mul, hQ1, opV_isHermitian m]
      calc Pᴴ * (1 - projP0 m) * ((1 - projP0 m) * P) = Pᴴ * ((1 - projP0 m) * (1 - projP0 m)) * P := by simp only [Matrix.mul_assoc]
        _ = Pᴴ * (opV m * opV m) * P := by rw [hQ2, opV_mul_opV hm]
        _ = _ := by simp only [Matrix.mul_assoc]
    have h2 : ‖(1 - projP0 m) * P‖ * ‖(1 - projP0 m) * P‖ = ‖opV m * P‖ * ‖opV m * P‖ := by
      rw [← l2_opNorm_conjTranspose_mul_self, h1, l2_opNorm_conjTranspose_mul_self]
    exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h2
  · have h1 : opV m * P = ((t⁻¹ : ℝ) : ℂ) • (opK v t * P - diagonal (fun s : SignVec m => (signDot s v : ℂ)) * P) := by
      unfold opK
      rw [Matrix.add_mul, add_sub_cancel_left, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne', Complex.ofReal_one, one_smul]
    rw [h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.2 ht.le)
  · have h1 := (norm_opK_mul_le v hm ht hd hP).2.2
    have h2 : ‖diagonal (fun s : SignVec m => (signDot s v : ℂ)) * P‖ ≤ q * t := by
      refine (l2_opNorm_mul _ _).trans ?_
      calc _ ≤ q * t * 1 := mul_le_mul (norm_diagonal_signDot_le v hm (by positivity) hd) hPs.norm_le (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    calc _ ≤ t⁻¹ * (t * q ^ (2 ^ (m - 1)) + q * t) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (inv_nonneg.2 ht.le)
      _ = _ := by field_simp
  · have := pow_le_of_le_one hq.le (by linarith) (n := 2 ^ (m - 1)) (by positivity)
    linarith

/-- The doublet lemma for every `m ≥ 1`; the main theorem asks for `m ≥ 3`. -/
theorem doublet_aux (hm : 1 ≤ m) (ht : 0 < t) (hq : 0 < q) (hq4 : q < 1 / 4)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t) :
    sMin (matM v t) ≤ t * q ^ (2 ^ (m - 1)) ∧
      (∃ others : Multiset ℝ,
        (opK v t).charpoly.roots =
          (({sMin (matM v t), -sMin (matM v t)} + others : Multiset ℝ)).map Complex.ofReal ∧
        others.card = 2 * 2 ^ (m - 1) - 2 ∧
        ∀ E ∈ others, |E - t| ≤ q * t ∨ |E + t| ≤ q * t) ∧
      ∃ P, IsSpectralProjection (opK v t) {sMin (matM v t), -sMin (matM v t)} P ∧
        ‖P - projP0 m‖ ≤ 2 * q := by
  refine ⟨sMin_le_mul_pow v ht hd, ⟨_, roots_charpoly_opK_central hm v t, ?_, ?_⟩, ?_⟩
  · rw [Multiset.card_add, Multiset.card_map, card_upperLevels]; omega
  · intro E hE
    rcases Multiset.mem_add.1 hE with hE | hE
    · exact Or.inl (abs_sub_le_of_mem_upperLevels ht hq hd hE)
    · obtain ⟨E', hE', rfl⟩ := Multiset.mem_map.1 hE
      refine Or.inr ?_
      have := abs_sub_le_of_mem_upperLevels ht hq hd hE'
      rwa [neg_add_eq_sub, abs_sub_comm]
  · classical
    have hP := isSpectralProjection_eigDiag (opK_isHermitian v t) {sMin (matM v t), -sMin (matM v t)}
    obtain ⟨h1, h2, h3, h4, h5⟩ := norm_sub_projP0_le v hm ht hq hq4 hd hP
    exact ⟨_, hP, by rw [h1, h2]; exact h3.trans (h4.trans h5)⟩

end bounds

end SpinCorrelations

end
