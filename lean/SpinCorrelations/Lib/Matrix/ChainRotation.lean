module

public import SpinCorrelations.Lib.Matrix.WordRotation
public import SpinCorrelations.Lib.Rot.ChainForm

/-! The rotations on the word intervals of a chain: lines 960-975 and (3.8) in the form used in Section 3. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

/-- The numerical step of lines 1003-1005 on `𝓚_m`: `√8 · 2^{m/2} γ^{k/2} ≤ 3 · 2^{m/2} γ^{k/2} ≤ 3 γ^{k/3}`. -/
theorem sqrt_two_pow_mul_le {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (m : ℕ) :
    √(2 ^ m * (8 * (γ ^ ((wordLen m : ℝ) / 2)) ^ 2)) ≤ 3 * 2 ^ ((m : ℝ) / 2) * γ ^ ((wordLen m : ℝ) / 2) ∧
      3 * 2 ^ ((m : ℝ) / 2) * γ ^ ((wordLen m : ℝ) / 2) ≤ 3 * γ ^ ((wordLen m : ℝ) / 3) := by
  have h2 : ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = 2 ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hp : 0 < (2 : ℝ) ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
  have hg : 0 < γ ^ ((wordLen m : ℝ) / 2) := Real.rpow_pos_of_pos hγ _
  constructor
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, h2]
    nlinarith [show (0 : ℝ) < 2 ^ m * (γ ^ ((wordLen m : ℝ) / 2)) ^ 2 by positivity]
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h3 : γ ^ ((wordLen m : ℝ) / 2) = γ ^ ((wordLen m : ℝ) / 6) * γ ^ ((wordLen m : ℝ) / 3) := by
      rw [← Real.rpow_add hγ]; congr 1; ring
    have h4 : γ ^ ((wordLen m : ℝ) / 6) ≤ 2 ^ (-((m : ℝ) / 2)) := by
      calc γ ^ ((wordLen m : ℝ) / 6) ≤ (1 / 8 : ℝ) ^ ((wordLen m : ℝ) / 6) := Real.rpow_le_rpow hγ.le hγ8 (by positivity)
        _ = 2 ^ (-((wordLen m : ℝ) / 2)) := by
          rw [show (1 / 8 : ℝ) = 2 ^ (-3 : ℝ) by rw [Real.rpow_neg zero_le_two]; norm_num, ← Real.rpow_mul zero_le_two]
          congr 1; ring
        _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have : (m : ℝ) ≤ wordLen m := by exact_mod_cast (by unfold wordLen; omega : m ≤ wordLen m)
          linarith
    rw [h3, ← mul_assoc]
    refine mul_le_of_le_one_left (Real.rpow_nonneg hγ.le _) ?_
    calc _ ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * 2 ^ (-((m : ℝ) / 2)) := mul_le_mul_of_nonneg_left h4 hp.le
      _ = 1 := by rw [← Real.rpow_add two_pos]; simp

/-- The bound of lines 1001-1005 on `𝓚_m`, for `t ≤ γ^k` and `gap(D_I⁰) ≥ γ^{k/2}`, `k = k_m`. -/
theorem norm_rotU_sub_one_le {γ : ℝ} {v : Fin m → ℝ} {t : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (htk : t ≤ γ ^ wordLen m) (hg : γ ^ ((wordLen m : ℝ) / 2) ≤ gap (diagonal fun s : SignVec m => (signDot s v : ℂ))) :
    ‖rotU v t - 1‖ ≤ 3 * 2 ^ ((m : ℝ) / 2) * γ ^ ((wordLen m : ℝ) / 2) ∧ ‖rotU v t - 1‖ ≤ 3 * γ ^ ((wordLen m : ℝ) / 3) := by
  have hg0 : 0 < γ ^ ((wordLen m : ℝ) / 2) := Real.rpow_pos_of_pos hγ _
  have hsq : (γ ^ ((wordLen m : ℝ) / 2)) ^ 2 = γ ^ wordLen m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hg2 : γ ^ ((wordLen m : ℝ) / 2) ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ (wordLen m : ℝ) / 2 := by
      have : (2 : ℝ) ≤ wordLen m := by exact_mod_cast (by unfold wordLen; omega : 2 ≤ wordLen m)
      linarith
    calc _ ≤ γ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hγ (by linarith) h1
      _ ≤ 1 / 2 := by rw [Real.rpow_one]; linarith
  have h := norm_rotU_sub_one_le_sqrt (v := v) hm ht hg0 hg2 (by rw [hsq]; exact htk) fun s s' hs => by
    refine hg.trans ((gap_diagonal_le _ hs).trans (le_of_eq ?_))
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨h1, h2⟩ := sqrt_two_pow_mul_le hγ hγ8 m
  exact ⟨h.trans h1, h.trans (h1.trans h2)⟩

/-- The rotation of the word spaces used in Section 3. -/
noncomputable def wordRotation : FibreRotation where
  u _ v t := rotU v t
  mu _ v t := rotMu v t
  mem _ v t := rotU_mem v t
  eig _ v t _ _ := opK_mul_rotU v t
  mu_sub _ v _ s hm ht := abs_rotMu_sub_le (by omega) v ht s
  meas _ _ := measurable_rotU measurable_fst measurable_snd
  near _ _ _ _ hγ hγ8 hm ht htk hg := (norm_rotU_sub_one_le hγ hγ8 (by omega) ht htk hg).2

section chain
variable {n : ℕ}

/-- Lines 960-975: the rotation `U_I` of a word interval with `a` sites to its left. On `𝓚_m` it maps `|s⟩` to the unit eigenvector
`rotU v t |s⟩` of `K(v,t)` for `μ_s`, the eigenvalue with the index of `s·v` (`rotMu`), `⟨s|U_I|s⟩ ≥ 0`, and a vanishing overlap makes the first nonzero
coordinate positive; `U_I` is unitary, and the identity on configurations without a word on `I`. -/
theorem rotU_properties (v : Fin m → ℝ) (t : ℝ) (a : ℕ) (h : a + wordLen m ≤ n) :
    (∀ s, opK v t *ᵥ (rotU v t *ᵥ ket s) = ((rotMu v t s : ℝ) : ℂ) • (rotU v t *ᵥ ket s) ∧ normSqVec (rotU v t *ᵥ ket s) = 1 ∧
        (∃ x : ℝ, 0 ≤ x ∧ rotU v t s s = x) ∧
        (rotU v t s s = 0 → ∀ i, rotU v t i s ≠ 0 → (∀ j : SignVec m, toLex j < toLex i → rotU v t j s = 0) → ∃ x : ℝ, 0 < x ∧ rotU v t i s = x)) ∧
      (∀ s, rotMu v t s = (opK_isHermitian v t).eigenvalues₀ (revRank (fun s => signDot s v) (lexEnum m) s)) ∧
      rotU v t ∈ unitaryGroup (SignVec m) ℂ ∧ rotAt n m a h (rotU v t) ∈ unitaryGroup (Config n) ℂ ∧
      ∀ σ : Config n, ¬HasWord m a h σ → rotAt n m a h (rotU v t) *ᵥ ket σ = ket σ := by
  refine ⟨fun s => ⟨?_, normSqVec_rotU v t s, rotU_diag_nonneg v t s, fun h0 i hi hb => ?_⟩, fun s => rfl, rotU_mem v t,
    rotAt_mem_unitaryGroup (rotU_mem v t), fun σ hσ => rotAt_mulVec_ket _ hσ⟩
  · rw [mulVec_mulVec, opK_mul_rotU, ← mulVec_mulVec, diagonal_mulVec_ket, mulVec_smul]
  · exact matchedU_first_pos _ _ _ h0 hi fun j hj => hb j (lexEnum_lt.1 hj)

/-- Lines 970-975: with this choice (ties broken lexicographically, Gram-Schmidt on the projections of the ordered coordinate vectors,
phase convention also for vanishing overlaps) `U_I` is a measurable function of the disorder, first for one block and any measurable amplitude,
and for the rotation of every interval of the chain, with the amplitudes of any word family. -/
theorem measurable_rotAt_rotU (γ : ℝ) {a : ℕ} (h : a + wordLen m ≤ n) {t : Disorder n → ℝ} (ht : Measurable t) :
    (Measurable fun ω : Disorder n => rotAt n m a h (rotU (effField γ ω m a h) (t ω))) ∧
      ∀ (F : WordFamily) (I : Interval n), Measurable fun ω : Disorder n => (F.rotation wordRotation γ ω).U I :=
  ⟨measurable_matAdd measurable_const (measurable_wordAt h (measurable_matSub
      (measurable_rotU (measurable_pi_iff.2 fun j => measurable_effField γ m a h j) ht) measurable_const)),
    fun F I => F.measurable_rotation wordRotation γ I⟩

/-- Lines 1001-1005, (3.8): off `B_I`, for a word interval of length `k = k_m` and `0 ≤ t ≤ γ^k`,
`‖U_I - 1‖ ≤ 3·2^{m/2} γ^{k/2} ≤ 3 γ^{k/3}`. -/
theorem norm_rotAt_rotU_sub_one_le {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hm : 8 ≤ m) {I : Interval n} (hI : I.len = wordLen m)
    {ω : Disorder n} (hω : ω ∉ badEvent γ I) {t : ℝ} (ht : 0 ≤ t) (htk : t ≤ γ ^ wordLen m) :
    ‖rotAt n m I.first (hI ▸ I.first_add_len_le) (rotU (effField γ ω m I.first (hI ▸ I.first_add_len_le)) t) - 1‖ ≤
        3 * 2 ^ ((m : ℝ) / 2) * γ ^ ((wordLen m : ℝ) / 2) ∧
      3 * 2 ^ ((m : ℝ) / 2) * γ ^ ((wordLen m : ℝ) / 2) ≤ 3 * γ ^ ((wordLen m : ℝ) / 3) :=
  ⟨(norm_rotAt_sub_one_le _).trans
      (norm_rotU_sub_one_le hγ hγ8 (by omega) ht htk (not_lt.1 fun hlt => hω ⟨m, hI, hm, hlt⟩)).1, (sqrt_two_pow_mul_le hγ hγ8 m).2⟩

end chain

end SpinCorrelations

end
