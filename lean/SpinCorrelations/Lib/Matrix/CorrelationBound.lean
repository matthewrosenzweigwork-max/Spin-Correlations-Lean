module

public import SpinCorrelations.Lib.Matrix.Resonance
public import SpinCorrelations.Lib.Matrix.CovHamiltonian
public import SpinCorrelations.Lib.Prob.Numerics27
public import SpinCorrelations.Lib.Chain.FreeCount

/-! Assertion (3) of the main theorem, (1.6), for all families with words `m ≥ 8` and word weight one, and its extension to smaller `λ` (lines 1464-1488). -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory

/-- The conclusion of (1.6) with lower bound `L`, for the interaction `W`, sites with values `y`, `y'`: every choice of eigenbases, whole space and neutral sector. -/
def CorrelationBound (W : Interaction) (γ : ℝ) {n y y' : ℕ} (h : y + 2 ≤ n) (h' : y' + 2 ≤ n) (L : ℝ) : Prop :=
  (∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian W γ ω) (ψ ω)) →
    AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y h) (opJAt n y' h')) (disorderMeasure n) ∧
      ENNReal.ofReal L ≤ ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y h) (opJAt n y' h')) ∂disorderMeasure n) ∧
  (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ, (∀ ω, IsNeutralEigenbasis (hamiltonian W γ ω) (ψ ω)) →
    AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y h) (opJAt n y' h')) (disorderMeasure n) ∧
      ENNReal.ofReal L ≤ ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y h) (opJAt n y' h')) ∂disorderMeasure n)

/-- The expectation bound with free `q`, `m = ⌊log₂ r⌋`, together with its measurability (not discussed in the paper). -/
theorem correlationBound_allWords (b : ℕ → ℝ) (hW : ∀ ℓ, ((allWords b).toW ℓ).IsHermitian) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ} (hr : 256 ≤ r)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hb : b (wordLen (Nat.log 2 r) + r) = lam) {q : ℝ} (hq : 0 < q) (hq' : q ≤ (2 : ℝ)⁻¹ ^ 12 * γ ^ 8)
    (hp : 4 * q ^ (2 ^ (Nat.log 2 r - 1)) ≤ lam * γ ^ r * q) {n y : ℕ} (hy : 9 ≤ y) (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9)
    (h : y + 2 ≤ n) (h' : y + r + 2 ≤ n) {L : ℝ}
    (hL : L ≤ (2 : ℝ)⁻¹ ^ (2 * wordLen (Nat.log 2 r) + 2) * ((2 : ℝ)⁻¹ ^ 6 * (q * γ ^ wordLen (Nat.log 2 r) / (4 * (Nat.log 2 r : ℕ))) ^ (2 * Nat.log 2 r))) :
    CorrelationBound (allWords b).toW γ h h' L := by
  obtain ⟨a, rfl⟩ : ∃ a, y = a + 9 := ⟨y - 9, by omega⟩
  have h2 := expected_avg_allWords_ge b hγ hγ8 (Nat.le_log_of_pow_le one_lt_two (by norm_num; exact hr)) (Nat.pow_log_le_self 2 (by omega))
    (Nat.lt_pow_succ_log_self one_lt_two r) (n := n) (a := a) (by unfold wordLen; omega) h0 h1 hb hq hq' hp h h' rfl
  have h3 := aemeasurable_cov_hamiltonian hW γ (opJAt n (a + 9) h) (opJAt n (a + 9 + r) h')
  exact ⟨fun ψ hψ => ⟨(h3.1 ψ hψ).2, (ENNReal.ofReal_le_ofReal hL).trans (h2.1 ψ hψ)⟩,
    fun hn ψ hψ => ⟨(h3.2 ψ hψ).2, (ENNReal.ofReal_le_ofReal hL).trans (h2.2 hn ψ hψ)⟩⟩

/-- `r < 4D`, `D = 2^{m-1} ≥ 2`, for `m = ⌊log₂ r⌋ ≥ 8`. -/
theorem lt_four_mul_pow {r : ℕ} (hr : 256 ≤ r) : 2 ≤ 2 ^ (Nat.log 2 r - 1) ∧ r < 4 * 2 ^ (Nat.log 2 r - 1) := by
  have h8 : 8 ≤ Nat.log 2 r := Nat.le_log_of_pow_le one_lt_two (by norm_num; exact hr)
  have h2 := Nat.lt_pow_succ_log_self one_lt_two r
  obtain ⟨l, hl⟩ : ∃ l, Nat.log 2 r = l + 2 := ⟨Nat.log 2 r - 2, by omega⟩
  rw [hl] at h2 ⊢
  have h3 : l + 2 - 1 = l + 1 := by omega
  have h4 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  rw [h3]
  simp only [Nat.succ_eq_add_one, pow_succ] at h2 ⊢
  omega

/-- Lines 1748-1750, and lines 1464-1480: (1.6) with constant `27` for every family with bridge weight `λ` at length `k + r`, `2^{14-3r} ≤ λ ≤ 1`; the bridge
weights at other lengths play no part. For `b = λ` this is `W(λ)`; for `b_ℓ = 0`, `ℓ ≤ R`, `b_ℓ = λ` otherwise, it is the variant that agrees with `W(0)` up to `R`. -/
theorem correlationBound_twentyseven (b : ℕ → ℝ) (hW : ∀ ℓ, ((allWords b).toW ℓ).IsHermitian) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ} (hr : 256 ≤ r)
    {lam : ℝ} (hlam : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam) (h1 : lam ≤ 1) (hb : b (wordLen (Nat.log 2 r) + r) = lam) {n y : ℕ} (hy : 9 ≤ y)
    (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9) (h : y + 2 ≤ n) (h' : y + r + 2 ≤ n) :
    CorrelationBound (allWords b).toW γ h h' (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) :=
  correlationBound_allWords b hW hγ hγ8 hr ((zpow_pos two_pos _).trans_le hlam) h1 hb (by positivity) le_rfl
    (four_mul_pow_le hγ (by linarith) (lt_four_mul_pow hr).1 (lt_four_mul_pow hr).2 hlam) hy hfit h h'
    (exp_neg_twentyseven_le (Nat.le_log_of_pow_le one_lt_two (by norm_num; exact hr)) (Nat.pow_log_le_self 2 (by omega)) hγ (by linarith))

/-- Lines 1482-1488: for `0 < λ < 2^{14-3r}` and `θ = λ 2^{3r-14}` the proof with `q' = q θ^{1/(D-1)}` gives (1.6) with the extra factor
`θ^{2m/(D-1)}`, `m = ⌊log₂ r⌋`, `D = 2^{m-1}`. -/
theorem correlationBound_small (b : ℕ → ℝ) (hW : ∀ ℓ, ((allWords b).toW ℓ).IsHermitian) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ} (hr : 256 ≤ r)
    {lam : ℝ} (h0 : 0 < lam) (hlam : lam < (2 : ℝ) ^ (14 - 3 * (r : ℤ))) (hb : b (wordLen (Nat.log 2 r) + r) = lam) {n y : ℕ} (hy : 9 ≤ y)
    (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9) (h : y + 2 ≤ n) (h' : y + r + 2 ≤ n) :
    CorrelationBound (allWords b).toW γ h h' ((lam * (2 : ℝ) ^ (3 * (r : ℤ) - 14)) ^ (2 * (Nat.log 2 r : ℝ) / (2 ^ (Nat.log 2 r - 1) - 1)) *
      Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) := by
  obtain ⟨hD, hr4⟩ := lt_four_mul_pow hr
  obtain ⟨a1, a2, a3, a4, -, a6⟩ := four_mul_pow_le_small hγ (by linarith) hD hr4 h0 hlam
  have hl1 : lam ≤ 1 := hlam.le.trans (zpow_le_one_of_nonpos₀ one_le_two (by omega))
  refine correlationBound_allWords b hW hγ hγ8 hr h0 hl1 hb a3 a4 a6 hy hfit h h' ?_
  have h27 := exp_neg_twentyseven_le (Nat.le_log_of_pow_le one_lt_two (by norm_num; exact hr)) (Nat.pow_log_le_self 2 (by omega)) hγ (by linarith : γ ≤ 1)
  generalize lam * (2 : ℝ) ^ (3 * (r : ℤ) - 14) = θ at a1 a2 ⊢
  have e1 : (θ ^ (1 / (((2 ^ (Nat.log 2 r - 1) : ℕ) : ℝ) - 1))) ^ (2 * Nat.log 2 r) = θ ^ (2 * (Nat.log 2 r : ℝ) / (2 ^ (Nat.log 2 r - 1) - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul a1.le]
    congr 1; push_cast; ring
  refine (mul_le_mul_of_nonneg_left h27 (Real.rpow_nonneg a1.le _)).trans (le_of_eq ?_)
  rw [← e1]
  unfold fieldWindow
  rw [show ∀ x : ℝ, (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 * x * γ ^ wordLen (Nat.log 2 r) / (4 * (Nat.log 2 r : ℕ)) =
    x * ((2 : ℝ)⁻¹ ^ 12 * γ ^ 8 * γ ^ wordLen (Nat.log 2 r) / (4 * (Nat.log 2 r : ℕ))) from fun x => by ring, mul_pow]
  ring

end SpinCorrelations

end
