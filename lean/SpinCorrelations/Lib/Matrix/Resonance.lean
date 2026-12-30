module

public import SpinCorrelations.Lib.Matrix.TwoWordEigen
public import SpinCorrelations.Lib.Prob.ResonantCount
public import SpinCorrelations.Lib.Prob.FieldEvent
public import SpinCorrelations.Lib.Prob.SimpleSpectrum

/-! On the event (2.17), (4.6) the operator `G` of the two words has a unit eigenvector with covariance at least `1/2`, for every word family
(lines 1330-1443). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

theorem flipSnd_flipSnd {m : ℕ} (s : SignVec m) : flipSnd (flipSnd s) = s := by
  funext i
  unfold flipSnd
  split_ifs <;> simp

/-- The current on the pair `(s_2, -s_2)` is unitary, so `‖J‖ ≤ 1`. -/
theorem norm_signJ_le (m : ℕ) : ‖signJ m‖ ≤ 1 := by
  have h1 : (signJ m)ᴴ * signJ m = 1 := by
    ext s s'
    rw [Matrix.mul_apply, Finset.sum_eq_single (flipSnd s')]
    · have e : ∀ b : Bool, star (if b then Complex.I else -Complex.I) * (if b then Complex.I else -Complex.I) = 1 := by
        intro b; cases b <;> simp
      rw [conjTranspose_apply, signJ, signJ, ite_eq_left rfl]
      by_cases h : s = s'
      · subst h
        rw [ite_eq_left rfl, e, Matrix.one_apply_eq]
      · rw [ite_eq_right fun h' => h (by rw [← flipSnd_flipSnd s, ← h', flipSnd_flipSnd]), star_zero, zero_mul, Matrix.one_apply_ne h]
    · intro x _ hx
      rw [show signJ m x s' = 0 from ite_eq_right hx, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 := l2_opNorm_conjTranspose_mul_self (signJ m)
  have h3 : ‖(1 : Matrix (SignVec m) (SignVec m) ℂ)‖ ≤ 1 := (IsStarProjection.one _).norm_le
  rw [h1] at h2
  nlinarith [norm_nonneg (signJ m)]

/-- The input of lines 1445-1455, for every word family, with `T = γ^k w_k` (`w_k` the word weight), `b` the bridge weight at length `k + r`, and any `0 < q ≤ 1/512`: on the event
of `twoWordEvent` with `|v_j| ≤ qT/(4m)` the operator `G` has a resonant vector, if `γ^r b ≤ w_k/16` and `4 w_k q^D ≤ q γ^r b` (this is (4.14)). -/
theorem WordFamily.resonant_of_mem_twoWordEvent (F : WordFamily) {j n a r : ℕ} (hj : F.j₀ ≤ j) {γ : ℝ} (hγ : 0 < γ)
    (hF : a + (wordLen (F.size j) + r) ≤ n) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 512) (hb : 0 < F.bridgeWt (wordLen (F.size j) + r))
    (hu : γ ^ r * F.bridgeWt (wordLen (F.size j) + r) ≤ F.wordWt (wordLen (F.size j)) / 16)
    (hp : 4 * F.wordWt (wordLen (F.size j)) * q ^ (2 ^ (F.size j - 1)) ≤ q * (γ ^ r * F.bridgeWt (wordLen (F.size j) + r))) {w : ℝ}
    (hw : w = q * (γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j))) / (4 * F.size j)) {ω : Disorder n}
    (hω : ω ∈ twoWordEvent γ (F.size j) a r hF w) :
    Resonant (opG (effField γ ω (F.size j) a (by omega)) (F.wordT γ ω j a (by omega))
      (effField γ ω (F.size j) (a + r) (by omega)) (F.wordT γ ω j (a + r) (by omega)) (F.bridgeU γ ω j a r hF)) := by
  obtain ⟨⟨h1, ⟨h2, h3⟩, h4⟩, h5, h6⟩ := hω
  have hm := F.size_ge j hj
  have hwt := F.wordWt_pos (wordLen (F.size j))
  have hk := pow_pos hγ (wordLen (F.size j))
  have hT : 0 < γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j)) := mul_pos hk hwt
  have h1' : wordAmplitude ω (F.size j) a (by omega) ≤ 1 := (ω _).2.2
  have h4' : amplitude ω (Interval.ofStartLen a (wordLen (F.size j) + r) (by unfold wordLen; omega) hF) ≤ 1 := (ω _).2.2
  have hL : 3 / 4 * (γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j))) ≤ F.wordT γ ω j a (by omega) ∧
      F.wordT γ ω j a (by omega) ≤ γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j)) := by
    unfold wordT
    exact ⟨by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 hT.le, mul_le_of_le_one_right hT.le h1'⟩
  have hR : 1 / 4 * (γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j))) ≤ F.wordT γ ω j (a + r) (by omega) ∧
      F.wordT γ ω j (a + r) (by omega) ≤ 3 / 8 * (γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j))) := by
    unfold wordT
    exact ⟨by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 hT.le, by rw [mul_comm (3 / 8 : ℝ)]; exact mul_le_mul_of_nonneg_left h3 hT.le⟩
  have hx : ∀ {v : Fin (F.size j) → ℝ} {t : ℝ}, (∀ i, |v i| ≤ w) → 1 / 4 * (γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j))) ≤ t →
      SmallFields v t q := fun {v t} hv ht i _ _ => by
    obtain ⟨a1, a2⟩ := abs_signDot_le_of_field_event (t := t) hq.le hT.le (fun i => (hv i).trans hw.le) (le_trans (le_of_eq (by ring)) ht) (signSeq _ i)
    exact a1.trans a2
  set b := F.bridgeWt (wordLen (F.size j) + r) with hbdef
  set ξ := amplitude ω (Interval.ofStartLen a (wordLen (F.size j) + r) (by unfold wordLen; omega) hF) with hξ
  have hU : F.bridgeU γ ω j a r hF = γ ^ wordLen (F.size j) * (γ ^ r * b) * ξ := by
    unfold bridgeU; rw [← hbdef, ← hξ, pow_add]; ring
  have hg : 0 < γ ^ r * b := mul_pos (pow_pos hγ r) hb
  have hkg := mul_pos hk hg
  obtain ⟨μ, φ, c1, c2, c3⟩ := exists_correlated_eigenvector (by omega : 1 ≤ F.size j) hT hq hq' hL hR (hx h5 (by linarith [hL.1])) (hx h6 hR.1)
    (u := F.bridgeU γ ω j a r hF) (by rw [hU]; exact mul_pos hkg (by linarith))
    (by
      rw [hU]
      refine (mul_le_of_le_one_right hkg.le h4').trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hu hk.le)
    (by
      rw [hU]
      have e1 := mul_le_mul_of_nonneg_left hp hk.le
      have e2 := mul_le_mul_of_nonneg_left h4 (mul_pos hq hkg).le
      linarith)
    (norm_signJ_le _) (signJ_mulVec (by omega)).1 (signJ_mulVec (by omega)).2
  exact ⟨φ, μ, c1, c2, c3⟩

/-- Lines 1445-1455 and 1464-1480 for the families with all words `m ≥ 8` and word weight one (`W(λ)`, and `agreeW`), with free `q`: for `2^m ≤ r < 2^{m+1}`, bridge weight `λ` at
length `k + r`, `0 < q ≤ 2^{-12}γ⁸` and `4q^D ≤ λγ^r q`, the expected averages are at least `2^{-2k-2} 2^{-6} (qγ^k/(4m))^{2m}`. -/
theorem expected_avg_allWords_ge (b : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {m r n a : ℕ} (hm : 8 ≤ m) (hr1 : 2 ^ m ≤ r) (hr2 : r < 2 ^ (m + 1))
    (hF : a + (wordLen m + r) ≤ n) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hb : b (wordLen m + r) = lam) {q : ℝ} (hq : 0 < q)
    (hq' : q ≤ (2 : ℝ)⁻¹ ^ 12 * γ ^ 8) (hp : 4 * q ^ (2 ^ (m - 1)) ≤ lam * γ ^ r * q) (hx : a + 9 + 2 ≤ n) {x' : ℕ} (hx' : x' + 2 ≤ n) (he : x' = a + 9 + r) :
    (∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian (allWords b).toW γ ω) (ψ ω)) →
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * wordLen m + 2) * ((2 : ℝ)⁻¹ ^ 6 * (q * γ ^ wordLen m / (4 * m)) ^ (2 * m))) ≤
        ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n (a + 9) hx) (opJAt n x' hx')) ∂disorderMeasure n) ∧
    (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ, (∀ ω, IsNeutralEigenbasis (hamiltonian (allWords b).toW γ ω) (ψ ω)) →
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * wordLen m + 2) * ((2 : ℝ)⁻¹ ^ 6 * (q * γ ^ wordLen m / (4 * m)) ^ (2 * m))) ≤
        ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n (a + 9) hx) (opJAt n x' hx')) ∂disorderMeasure n) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hg8 : γ ^ 8 ≤ 1 := pow_le_one₀ hγ.le (by linarith)
  have hgk : γ ^ wordLen m ≤ 1 := pow_le_one₀ hγ.le (by linarith)
  have hgk0 := pow_pos hγ (wordLen m)
  have hq512 : q ≤ 1 / 512 := hq'.trans ((mul_le_of_le_one_right (by positivity) hg8).trans (by norm_num))
  have hw0 : 0 ≤ q * γ ^ wordLen m / (4 * m) := by positivity
  have hw : q * γ ^ wordLen m / (4 * m) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul hq512 hgk hgk0.le (by norm_num)
    linarith
  have hgr : γ ^ r * lam ≤ 1 / 16 := by
    have h2 : 2 ≤ r := (by omega : 2 ≤ m).trans (Nat.lt_two_pow_self.le.trans hr1)
    have h3 : γ ^ r ≤ γ ^ 2 := pow_le_pow_of_le_one hγ.le (by linarith) h2
    have h4 := pow_le_pow_left₀ hγ.le hγ8 2
    have h5 := mul_le_of_le_one_right (pow_nonneg hγ.le r) h1
    norm_num at h4; linarith
  refine WordFamily.expected_avg_ge (allWords b) (j := m) (r := r) (n := n) (a := a) (w := q * γ ^ wordLen m / (4 * m)) hγ.le hγ8 hm le_rfl
    (Finset.mem_Ico.2 ⟨hr1, hr2⟩) hF hw0 hw (fun ω => ((allWords b).hamiltonian_isRealSymm γ ω).isHermitian) (ae_hasSimpleSpectrum_aux _ γ n)
    (fun ω hω => ?_) hx hx' (by omega)
  refine (allWords b).resonant_of_mem_twoWordEvent (j := m) hm hγ hF hq hq512 ?_ ?_ ?_ ?_ hω
  · change 0 < b (wordLen m + r); rw [hb]; exact h0
  · change γ ^ r * b (wordLen m + r) ≤ 1 / 16; rw [hb]; exact hgr
  · change 4 * 1 * q ^ (2 ^ (m - 1)) ≤ q * (γ ^ r * b (wordLen m + r)); rw [hb]; linarith
  · change _ = q * (γ ^ wordLen m * 1) / (4 * (m : ℝ)); rw [mul_one]

end SpinCorrelations

end
