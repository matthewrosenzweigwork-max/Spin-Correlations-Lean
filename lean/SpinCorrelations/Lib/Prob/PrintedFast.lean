module

public import SpinCorrelations.Lib.Chain.PrintedClauses
public import SpinCorrelations.Lib.Prob.FastBridge
public import SpinCorrelations.Lib.Prob.ResonantCount

/-! # Printed members of the displays in lines 1450-1463, 1796-1810 and 1812-1821 -/

@[expose] public section

namespace SpinCorrelations

open Filter Topology Asymptotics

namespace WordFamily

variable {F : WordFamily} {j n a r : ℕ} {γ : ℝ} {ω : Disorder n}

/-- Lines 1450-1463, every member, for every word family with `ex j ≤ size j`, with `N = n - 2k`. On the resonance event (resonant vector supplied by
lines 1426-1443; simple spectrum) the average over any eigenbasis is at least `½ dim 𝓕/2^n ≥ ½ 2^{N-1}/2^n = 2^{-2k-2}`, and for even `n` the average over any
eigenbasis of the neutral sector is at least `½ binom(N,N/2)/(2 binom(n,n/2)) ≥ ¼ 2^{N-n} = 2^{-2k-2}`. -/
theorem avg_members (hj : F.j₀ ≤ j) (hex : F.ex j ≤ F.size j) (hr : r ∈ F.dist j) (hF : a + (wordLen (F.size j) + r) ≤ n)
    (hH : (hamiltonian F.toW γ ω).IsHermitian) (hs : HasSimpleSpectrum (hamiltonian F.toW γ ω))
    (hres : Resonant (opG (effField γ ω (F.size j) a (by omega)) (F.wordT γ ω j a (by omega))
      (effField γ ω (F.size j) (a + r) (by omega)) (F.wordT γ ω j (a + r) (by omega)) (F.bridgeU γ ω j a r hF)))
    (hx : a + 9 + 2 ≤ n) {x' : ℕ} (hx' : x' + 2 ≤ n) (he : x' = a + r + 9) :
    let N := n - 2 * wordLen (F.size j)
    ((∀ ψ : Config n → Config n → ℂ, IsEigenbasis (hamiltonian F.toW γ ω) ψ →
        1 / 2 * ((Module.finrank ℂ (F.freeSpace n j a (a + r)) : ℝ) / 2 ^ n) ≤ avgAbsCov ψ (opJAt n (a + 9) hx) (opJAt n x' hx')) ∧
      1 / 2 * ((2 : ℝ) ^ (N - 1) / 2 ^ n) ≤ 1 / 2 * ((Module.finrank ℂ (F.freeSpace n j a (a + r)) : ℝ) / 2 ^ n) ∧
      1 / 2 * ((2 : ℝ) ^ (N - 1) / 2 ^ n) = (2 : ℝ)⁻¹ ^ (2 * wordLen (F.size j) + 2)) ∧
    (Even n → (∀ ψ : NeutralConfig n → Config n → ℂ, IsNeutralEigenbasis (hamiltonian F.toW γ ω) ψ →
        1 / 2 * ((N.choose (N / 2) : ℝ) / (2 * (n.choose (n / 2) : ℝ))) ≤ avgAbsCov ψ (opJAt n (a + 9) hx) (opJAt n x' hx')) ∧
      1 / 4 * (2 : ℝ) ^ ((N : ℤ) - n) ≤ 1 / 2 * ((N.choose (N / 2) : ℝ) / (2 * (n.choose (n / 2) : ℝ))) ∧
      1 / 4 * (2 : ℝ) ^ ((N : ℤ) - n) = (2 : ℝ)⁻¹ ^ (2 * wordLen (F.size j) + 2)) := by
  intro N
  obtain ⟨h1, h2⟩ := card_resonant hj hr hF hH hs hres hx hx' he
  set k := wordLen (F.size j) with hk
  have hr3 : 3 * k ≤ r := F.dist_ge hj hr
  have hk0 : 0 < k := by rw [hk]; unfold wordLen; omega
  have hNn : N + 2 * k = n := by omega
  have hN1 : N - 1 + 1 = N := by omega
  have hpn : (2 : ℝ) ^ n = 2 ^ N * 2 ^ (2 * k) := by rw [← pow_add, hNn]
  have hpN : (2 : ℝ) ^ N = 2 ^ (N - 1) * 2 := by rw [← pow_succ, hN1]
  have hp : (2 : ℝ)⁻¹ ^ (2 * k + 2) = (2 ^ (2 * k))⁻¹ * (1 / 4) := by rw [pow_add, inv_pow]; norm_num
  have hfr := (F.finrank_freeSpace n j a (a + r)).1
  refine ⟨⟨fun ψ hψ => ?_, ?_, ?_⟩, fun hn => ⟨fun ψ hψ => ?_, ?_, ?_⟩⟩
  · refine le_trans ?_ (avgAbsCov_ge ψ _ _)
    have h3 : (Fintype.card (F.FreeRest n j a (a + r)) : ℝ) ≤ Nat.card {σ // 1 / 2 ≤ ‖cov (ψ σ) (opJAt n (a + 9) hx) (opJAt n x' hx')‖} := by exact_mod_cast h1 ψ hψ
    have h5 : (Fintype.card (Config n) : ℝ) = 2 ^ n := by simp [Config]
    rw [h5, hfr, inv_mul_eq_div, mul_div_assoc']
    gcongr
  · have h3 : 2 ^ (N - 1) ≤ Module.finrank ℂ (F.freeSpace n j a (a + r)) := by
      have h4 := (F.card_freeRest_ge hj hex hr hF).2
      have h5 : 2 ^ (n - 2 * k) = 2 * 2 ^ (N - 1) := by rw [← pow_succ', hN1]
      rw [← hk, h5] at h4
      rw [hfr]; omega
    have h3' : (2 : ℝ) ^ (N - 1) ≤ Module.finrank ℂ (F.freeSpace n j a (a + r)) := by exact_mod_cast h3
    gcongr
  · rw [hp, hpn, hpN]; field_simp; norm_num
  · refine le_trans ?_ (avgAbsCov_ge ψ _ _)
    have h3 := (F.card_neutral_freeRest_ge hj hex hr hF hn).2.trans (Nat.mul_le_mul_left 2 (h2 ψ hψ))
    have h4 : (N.choose (N / 2) : ℝ) ≤ 2 * ((Nat.card {σ // 1 / 2 ≤ ‖cov (ψ σ) (opJAt n (a + 9) hx) (opJAt n x' hx')‖} : ℕ) : ℝ) := by exact_mod_cast h3
    have h6 : (0 : ℝ) < n.choose (n / 2) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
    rw [card_neutralConfig hn, inv_mul_eq_div, mul_div_assoc', div_le_div_iff₀ (by positivity) h6]
    nlinarith
  · have h5 : (n.choose (n / 2) : ℝ) ≤ 2 ^ (2 * k) * (N.choose (N / 2) : ℝ) := by exact_mod_cast choose_half_le hn (by omega : 2 * k ≤ n)
    have h6 : (0 : ℝ) < n.choose (n / 2) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, hpn, div_mul_eq_div_div, div_self (by positivity), mul_div_assoc', mul_div_assoc',
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, hpn, hp]; field_simp

end WordFamily

/-! ### The logarithm of `T/u` -/

/-- Lines 1796-1802, every member: `log(T/u) ≤ log(2/λ) + r |log γ| + log(w_k/w_{k+r}) ≤ log(2/λ) + r |log γ| + exp((log(k+r))²)` for `T = γ^k w_k` and
every `u ≥ ½ λ γ^{k+r} w_{k+r}`, in particular for every realization in the event (`fast_bridge_sizes`). -/
theorem fast_log_ratio_members {lam γ : ℝ} (h0 : 0 < lam) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (k r : ℕ) {u : ℝ}
    (hu : 1 / 2 * lam * γ ^ (k + r) * fastWeight (k + r) ≤ u) :
    Real.log (γ ^ k * fastWeight k / u) ≤ Real.log (2 / lam) + r * |Real.log γ| + Real.log (fastWeight k / fastWeight (k + r)) ∧
      Real.log (2 / lam) + r * |Real.log γ| + Real.log (fastWeight k / fastWeight (k + r)) ≤
        Real.log (2 / lam) + r * |Real.log γ| + Real.exp (Real.log (k + r : ℕ) ^ 2) := by
  have hw := fastWeight_pos (k + r)
  have hwk := fastWeight_pos k
  have hg := pow_pos hγ (k + r)
  have hgk := pow_pos hγ k
  have hp : 0 < 1 / 2 * lam * γ ^ (k + r) * fastWeight (k + r) := by positivity
  constructor
  · refine (Real.log_le_log (div_pos (mul_pos hgk hwk) (hp.trans_le hu)) (div_le_div_of_nonneg_left (mul_pos hgk hwk).le hp hu)).trans (le_of_eq ?_)
    have e : γ ^ k * fastWeight k / (1 / 2 * lam * γ ^ (k + r) * fastWeight (k + r)) = 2 / lam * ((γ ^ r)⁻¹ * (fastWeight k / fastWeight (k + r))) := by
      rw [pow_add]; field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow,
      abs_of_nonpos (Real.log_nonpos hγ.le hγ1)]
    ring
  · have e1 : ∀ l : ℕ, Real.log (fastWeight l) = -Real.exp (Real.log l ^ 2) := fun l => Real.log_exp _
    rw [Real.log_div hwk.ne' hw.ne', e1, e1]
    linarith [Real.exp_pos (Real.log k ^ 2)]

/-- Lines 1808-1809, the printed form: at fixed `0 < λ ≤ 1`, `0 < γ ≤ 1/8`, `0 < q < 1`, with `k = 4j² + 10`, `D = 2^{j²-1}`, `T = γ^k w_k`, and
`u = λ γ^{k+r} w_{k+r} ξ_F` for any choice of `2^j ≤ r < 2^{j+1}` and `ξ_F ∈ [1/2, 1]` depending on `j`: `log(T/u) = o(D)`, and
`2Tq^D/u = 2 exp(D log q + log(T/u)) = 2 exp(D log q + o(D)) → 0`. -/
theorem fast_ratio_form {lam γ q : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hq : 0 < q) (hq1 : q < 1) {r : ℕ → ℕ} {ξ : ℕ → ℝ}
    (hr : ∀ᶠ j in atTop, 2 ^ j ≤ r j ∧ r j < 2 ^ (j + 1)) (hξ : ∀ᶠ j in atTop, 1 / 2 ≤ ξ j ∧ ξ j ≤ 1) :
    let T : ℕ → ℝ := fun j => γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2))
    let u : ℕ → ℝ := fun j => lam * γ ^ (wordLen (j ^ 2) + r j) * fastWeight (wordLen (j ^ 2) + r j) * ξ j
    let D : ℕ → ℕ := fun j => 2 ^ (j ^ 2 - 1)
    ((fun j => Real.log (T j / u j)) =o[atTop] fun j => (D j : ℝ)) ∧
      (∀ᶠ j in atTop, 2 * T j * q ^ D j / u j = 2 * Real.exp (D j * Real.log q + Real.log (T j / u j))) ∧
      Tendsto (fun j => 2 * T j * q ^ D j / u j) atTop (𝓝 0) := by
  intro T u D
  have hγ1 : γ ≤ 1 := by linarith
  have hT : ∀ j, 0 < T j := fun j => mul_pos (pow_pos hγ _) (fastWeight_pos _)
  have hsize : ∀ᶠ j in atTop, r j < 2 ^ (j + 1) ∧ 1 / 2 * lam * γ ^ (wordLen (j ^ 2) + r j) * fastWeight (wordLen (j ^ 2) + r j) ≤ u j ∧ u j ≤ T j / 16 ∧ 0 < u j := by
    filter_upwards [hr, hξ, eventually_ge_atTop 1] with j hrj hξj hj
    have h2 : 2 ≤ r j := le_trans (by calc 2 = 2 ^ 1 := rfl
                                       _ ≤ _ := Nat.pow_le_pow_right two_pos hj) hrj.1
    obtain ⟨a1, a2, a3⟩ := fast_bridge_sizes h0 h1 hγ hγ8 (k := wordLen (j ^ 2)) (r := r j) (by unfold wordLen; omega) h2 hξj.1 hξj.2
    refine ⟨hrj.2, a1, a2.trans a3, lt_of_lt_of_le ?_ a1⟩
    have := fastWeight_pos (wordLen (j ^ 2) + r j)
    positivity
  have hD : ∀ j, ((2 : ℝ) ^ (j ^ 2 - 1)) = (D j : ℝ) := fun j => by simp [D]
  refine ⟨?_, ?_, ?_⟩
  · refine isLittleO_iff.2 fun c hc => ?_
    obtain ⟨j₀, -, h⟩ := fast_log_ratio_little_o h0 hγ hγ1 hc
    filter_upwards [hsize, eventually_ge_atTop j₀] with j hj hj0
    have h2 := h j hj0 (r j) hj.1 (u j) hj.2.1
    rw [hD] at h2
    have h3 : 0 ≤ Real.log (T j / u j) := by
      refine Real.log_nonneg ((one_le_div hj.2.2.2).2 ?_)
      linarith [hj.2.2.1, hT j]
    rw [Real.norm_of_nonneg h3, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact h2
  · filter_upwards [hsize] with j hj
    rw [Real.exp_add, Real.exp_log (div_pos (hT j) hj.2.2.2), Real.exp_nat_mul, Real.exp_log hq]
    ring
  · refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · filter_upwards [hsize] with j hj
      exact hc.trans (div_pos (mul_pos (mul_pos two_pos (hT j)) (pow_pos hq _)) hj.2.2.2)
    · obtain ⟨j₀, -, h⟩ := fast_pert h0 hγ hγ1 hq hq1 (half_pos hc)
      filter_upwards [hsize, eventually_ge_atTop j₀] with j hj hj0
      have h2 := h j hj0 (r j) hj.1 (u j) hj.2.1
      rw [div_lt_iff₀ hj.2.2.2]
      refine lt_of_le_of_lt h2 ?_
      nlinarith [hj.2.2.2]

/-! ### The double logarithm -/

/-- Lines 1812-1821, the asymptotics in it. For `m = j²`, `k = 4j² + 10` and `log₂ s - 1 ≤ j ≤ log₂ s + 1` (so for `s = n`, `j = ⌈log₂ n⌉`, and for
`s = r`, `2^j ≤ r < 2^{j+1}`): `log k = 2 log log s + O(1)` and `log m = 2 log log s + O(1)`, with errors at most `5` for `log s ≥ 4`; and for every constant `C > 0` and
fixed `q`, `γ` the logarithm of `C [k + m (1 + |log q| + log m + k |log γ| + e^{(log k)²})]` is at most `4 (log log s)² + O(log log s)`. The bound
`C (log log s)²` with any `C > 4` is `fast_double_log`. -/
theorem fast_double_log_expansion :
    (∀ s : ℝ, 4 ≤ Real.log s → ∀ j : ℕ, Real.logb 2 s - 1 ≤ j → (j : ℝ) ≤ Real.logb 2 s + 1 →
      |Real.log (wordLen (j ^ 2) : ℕ) - 2 * Real.log (Real.log s)| ≤ 5 ∧ |Real.log ((j ^ 2 : ℕ) : ℝ) - 2 * Real.log (Real.log s)| ≤ 5) ∧
    ∀ C q γ : ℝ, 0 < C → ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 4 ≤ Real.log s → ∀ j : ℕ, Real.logb 2 s - 1 ≤ j → (j : ℝ) ≤ Real.logb 2 s + 1 →
      Real.log (C * fastExponent q γ (j ^ 2) (wordLen (j ^ 2))) ≤ 4 * Real.log (Real.log s) ^ 2 + K * Real.log (Real.log s) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  have main : ∀ s : ℝ, 4 ≤ Real.log s → ∀ j : ℕ, Real.logb 2 s - 1 ≤ j → (j : ℝ) ≤ Real.logb 2 s + 1 → 1 ≤ j ∧
      |Real.log (wordLen (j ^ 2) : ℕ) - 2 * Real.log (Real.log s)| ≤ 5 ∧ |Real.log ((j ^ 2 : ℕ) : ℝ) - 2 * Real.log (Real.log s)| ≤ 5 := by
    intro s hs j h1 h2
    set x := Real.log s with hx
    have hx0 : 0 < x := by linarith
    rw [Real.logb, ← hx] at h1 h2
    have h3 : x ≤ x / Real.log 2 := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have h4 : x / Real.log 2 ≤ 3 / 2 * x := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hj1 : x / 2 ≤ j := by linarith
    have hj2 : (j : ℝ) ≤ 2 * x := by linarith
    have hj0 : (1 : ℝ) ≤ j := by linarith
    have a1 : Real.log j ≤ Real.log 2 + Real.log x := by
      rw [← Real.log_mul two_ne_zero hx0.ne']; exact Real.log_le_log (by linarith) hj2
    have a2 : Real.log x - Real.log 2 ≤ Real.log j := by
      rw [← Real.log_div hx0.ne' two_ne_zero]; exact Real.log_le_log (by positivity) hj1
    have em : Real.log ((j ^ 2 : ℕ) : ℝ) = 2 * Real.log j := by rw [Nat.cast_pow, Real.log_pow]; norm_num
    have hm1 : (1 : ℝ) ≤ ((j ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
    have ek : ((wordLen (j ^ 2) : ℕ) : ℝ) = 4 * ((j ^ 2 : ℕ) : ℝ) + 10 := by unfold wordLen; push_cast; ring
    have b1 : Real.log ((j ^ 2 : ℕ) : ℝ) ≤ Real.log (wordLen (j ^ 2) : ℕ) := Real.log_le_log (by linarith) (by rw [ek]; linarith)
    have b2 : Real.log (wordLen (j ^ 2) : ℕ) ≤ 4 * Real.log 2 + Real.log ((j ^ 2 : ℕ) : ℝ) := by
      have e16 : 4 * Real.log 2 = Real.log 16 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      rw [e16, ← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by rw [ek]; linarith) (by rw [ek]; linarith)
    rw [em] at b1 b2 ⊢
    exact ⟨by exact_mod_cast hj0, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨fun s hs j h1 h2 => (main s hs j h1 h2).2, fun C q γ hC => ?_⟩
  set Q := |Real.log q| with hQ
  set L := |Real.log γ| with hL
  have hQ0 : 0 ≤ Q := abs_nonneg _
  have hL0 : 0 ≤ L := abs_nonneg _
  refine ⟨59 + |Real.log (C * (4 + Q + L))|, by positivity, fun s hs j h1 h2 => ?_⟩
  obtain ⟨hj, h3, h4⟩ := main s hs j h1 h2
  set y := Real.log (Real.log s) with hy
  have hy1 : 1 ≤ y := by
    rw [hy, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  set m : ℝ := ((j ^ 2 : ℕ) : ℝ) with hm
  set k : ℝ := ((wordLen (j ^ 2) : ℕ) : ℝ) with hk
  have hm1 : 1 ≤ m := by rw [hm]; exact_mod_cast Nat.one_le_pow _ _ hj
  have hk1 : 1 ≤ k := by rw [hk]; exact_mod_cast (show 1 ≤ wordLen (j ^ 2) by unfold wordLen; omega)
  have hlk := (abs_le.1 h3).2
  have hlm := (abs_le.1 h4).2
  set G := Real.exp (2 * y + 5) with hG
  set E := Real.exp ((2 * y + 5) ^ 2) with hE
  have hG1 : 1 ≤ G := Real.one_le_exp (by linarith)
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hkG : k ≤ G := (Real.log_le_iff_le_exp (by linarith)).1 (by linarith)
  have hmG : m ≤ G := (Real.log_le_iff_le_exp (by linarith)).1 (by linarith)
  have hlmG : Real.log m ≤ G := by linarith [Real.log_le_sub_one_of_pos (show 0 < m by linarith)]
  have hkE : Real.exp (Real.log k ^ 2) ≤ E := Real.exp_le_exp.2 (pow_le_pow_left₀ (Real.log_nonneg hk1) (by linarith) 2)
  have hGE : 1 ≤ G * E := one_le_mul_of_one_le_of_one_le hG1 hE1
  have hall : fastExponent q γ (j ^ 2) (wordLen (j ^ 2)) ≤ (4 + Q + L) * (G * (G * E)) := by
    have c1 : 1 + Q + Real.log m + k * L + Real.exp (Real.log k ^ 2) ≤ (3 + Q + L) * (G * E) := by
      have d1 : 1 + Q ≤ (1 + Q) * (G * E) := le_mul_of_one_le_right (by linarith) hGE
      have d2 : G ≤ G * E := le_mul_of_one_le_right (by linarith) hE1
      have d3 : E ≤ G * E := le_mul_of_one_le_left (by linarith) hG1
      have d4 : k * L ≤ L * (G * E) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hkG.trans d2) hL0
      linarith
    have c2 : m * (1 + Q + Real.log m + k * L + Real.exp (Real.log k ^ 2)) ≤ G * ((3 + Q + L) * (G * E)) :=
      mul_le_mul hmG c1 (by have := Real.log_nonneg hm1; positivity) (by linarith)
    have c3 : G ≤ G * (G * E) := le_mul_of_one_le_right (by linarith) hGE
    unfold fastExponent
    linarith
  have hpos : 0 < fastExponent q γ (j ^ 2) (wordLen (j ^ 2)) := by
    have := Real.log_nonneg hm1
    unfold fastExponent
    positivity
  have h5 : Real.log (C * fastExponent q γ (j ^ 2) (wordLen (j ^ 2))) ≤ Real.log (C * (4 + Q + L)) + ((2 * y + 5) + ((2 * y + 5) + (2 * y + 5) ^ 2)) := by
    refine (Real.log_le_log (mul_pos hC hpos) (mul_le_mul_of_nonneg_left hall hC.le)).trans (le_of_eq ?_)
    rw [← mul_assoc, Real.log_mul (by positivity) (by positivity), hG, hE, ← Real.exp_add, ← Real.exp_add, Real.log_exp]
  have h6 : Real.log (C * (4 + Q + L)) ≤ |Real.log (C * (4 + Q + L))| * y := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hy1)
  nlinarith

end SpinCorrelations

end
