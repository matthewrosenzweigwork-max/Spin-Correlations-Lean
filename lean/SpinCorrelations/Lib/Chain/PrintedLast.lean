module

public import SpinCorrelations.Lib.Chain.SmallPerturbation
public import SpinCorrelations.Lib.Chain.Memory
public import SpinCorrelations.Lib.Prob.CloseLevels

/-! # Whole printed chains: (1.7) (lines 630-635), the gap of `H_n` (lines 734-736), the trace in (5.1) (lines 1698-1705) -/

@[expose] public section

namespace SpinCorrelations

open Matrix Kronecker
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- Lines 628-635, every member of (1.7), for `λ ≥ 0`, `γ > 0`, `e^b γ < 1`, every realization and every site `x`:
`∑_{F ∋ x} e^{b|F|} ‖ΔΦ_F‖ ≤ λ ∑_{ℓ ≥ 298} (e^b γ)^ℓ ∑_{F ∋ x, |F| = ℓ} 1 ≤ λ ∑_{ℓ ≥ 298} ℓ (e^b γ)^ℓ`, and both series converge. -/
theorem small_chain {lam γ b : ℝ} (h0 : 0 ≤ lam) (hγ : 0 < γ) (hbγ : Real.exp b * γ < 1) (ω : Disorder n) (x : Fin n) :
    Summable (fun ℓ : {ℓ : ℕ // 298 ≤ ℓ} => (Real.exp b * γ) ^ (ℓ : ℕ) * ∑ _F : Interval n with _F.len = (ℓ : ℕ) ∧ x ∈ _F.sites, (1 : ℝ)) ∧
      Summable (fun ℓ : {ℓ : ℕ // 298 ≤ ℓ} => (ℓ : ℝ) * (Real.exp b * γ) ^ (ℓ : ℕ)) ∧
      ∑ F : Interval n with x ∈ F.sites, Real.exp (b * F.len) * ‖deltaPhi lam γ ω F‖ ≤
        lam * ∑' ℓ : {ℓ : ℕ // 298 ≤ ℓ}, (Real.exp b * γ) ^ (ℓ : ℕ) * ∑ _F : Interval n with _F.len = (ℓ : ℕ) ∧ x ∈ _F.sites, (1 : ℝ) ∧
      lam * ∑' ℓ : {ℓ : ℕ // 298 ≤ ℓ}, (Real.exp b * γ) ^ (ℓ : ℕ) * ∑ _F : Interval n with _F.len = (ℓ : ℕ) ∧ x ∈ _F.sites, (1 : ℝ) ≤
        lam * ∑' ℓ : {ℓ : ℕ // 298 ≤ ℓ}, (ℓ : ℝ) * (Real.exp b * γ) ^ (ℓ : ℕ) := by
  classical
  have hs2 := (deltaPhi_bound_aux h0 hγ hbγ).1
  set q := Real.exp b * γ with hq
  have hq0 : 0 < q := mul_pos (Real.exp_pos b) hγ
  let c : ℕ → ℝ := fun ℓ => ∑ _F : Interval n with _F.len = ℓ ∧ x ∈ _F.sites, (1 : ℝ)
  have hc : ∀ ℓ, c ℓ ≤ ℓ := fun ℓ => by
    simp only [c, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_intervals_mem_le x ℓ
  have hc0 : ∀ ℓ, 0 ≤ c ℓ := fun ℓ => Finset.sum_nonneg fun _ _ => zero_le_one
  have hle : ∀ ℓ : {ℓ : ℕ // 298 ≤ ℓ}, q ^ (ℓ : ℕ) * c ℓ ≤ (ℓ : ℝ) * q ^ (ℓ : ℕ) := fun ℓ => by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hc ℓ) (by positivity)
  have hs1 : Summable fun ℓ : {ℓ : ℕ // 298 ≤ ℓ} => q ^ (ℓ : ℕ) * c ℓ :=
    Summable.of_nonneg_of_le (fun ℓ => mul_nonneg (by positivity) (hc0 ℓ)) hle hs2
  refine ⟨hs1, hs2, ?_, mul_le_mul_of_nonneg_left (hs1.tsum_le_tsum hle hs2) h0⟩
  let f : ℕ → ℝ := fun ℓ => if 298 ≤ ℓ then lam * q ^ ℓ else 0
  have h1 : ∑ F : Interval n with x ∈ F.sites, Real.exp (b * F.len) * ‖deltaPhi lam γ ω F‖ ≤ ∑ F : Interval n with x ∈ F.sites, f F.len := by
    refine Finset.sum_le_sum fun I _ => ?_
    refine (mul_le_mul_of_nonneg_left (norm_deltaPhi_le h0 hγ.le ω I) (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp only [f]
    split_ifs
    · rw [hq, mul_pow, mul_comm b, Real.exp_natCast_mul]; ring
    · exact mul_zero _
  have h2 : ∑ F : Interval n with x ∈ F.sites, f F.len = ∑ ℓ ∈ Finset.range (n + 1), if 298 ≤ ℓ then lam * (q ^ ℓ * c ℓ) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun F : Interval n => x ∈ F.sites) (t := Finset.range (n + 1)) (g := fun F => F.len)
      fun F _ => Finset.mem_range.2 (Nat.lt_succ_of_le F.len_le)]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have e : ((Finset.univ.filter fun F : Interval n => x ∈ F.sites).filter fun F => F.len = ℓ) =
        Finset.univ.filter fun F : Interval n => F.len = ℓ ∧ x ∈ F.sites := by
      ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    rw [e]
    have e2 : ∑ F : Interval n with F.len = ℓ ∧ x ∈ F.sites, f F.len = f ℓ * c ℓ := by
      simp only [c]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun F hF => by rw [(Finset.mem_filter.1 hF).2.1, mul_one]
    rw [e2]
    simp only [f]
    split_ifs
    · ring
    · exact zero_mul _
  have h3 : ∑' ℓ : {ℓ : ℕ // 298 ≤ ℓ}, q ^ (ℓ : ℕ) * c ℓ = ∑ ℓ ∈ (Finset.range (n + 1)).subtype (298 ≤ ·), q ^ (ℓ : ℕ) * c ℓ := by
    refine tsum_eq_sum fun ℓ hℓ => ?_
    have hn : n + 1 ≤ ℓ := by
      by_contra hcon
      exact hℓ (Finset.mem_subtype.2 (Finset.mem_range.2 (not_le.1 hcon)))
    have : c ℓ = 0 := Finset.sum_eq_zero fun F hF => by
      have h4 := (Finset.mem_filter.1 hF).2.1
      have h5 := F.len_le
      omega
    rw [this, mul_zero]
  refine h1.trans (le_of_eq ?_)
  change _ = lam * ∑' ℓ : {ℓ : ℕ // 298 ≤ ℓ}, q ^ (ℓ : ℕ) * c ℓ
  rw [h2, h3, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.mul_sum]

/-- Lines 730-736, every member, for the gap of `H_n` with the interaction `W(λ)`, `λ` real, `n ≥ 129`, `m = ⌈log₂ n⌉`, `I` the first `k_m` sites,
`t = γ^{k_m} ξ_I`, `q = e^{-2a-4}`, `D = 2^{m-1}`: if `ξ_I ≥ 1/2` and `|v_i| ≤ q γ^{k_m}/(4m)` for all `i` (the event of (2.17)), then
`g_n ≤ 2 t q^D ≤ 2 e^{-(a+2)n} < e^{-an}`; for even `n` the gap of the neutral part has the same bounds (lines 753-756). -/
theorem gap_chain (lam : ℝ) {γ a : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (ha : 0 < a) (hn : 129 ≤ n) (h : 0 + wordLen (Nat.clog 2 n) ≤ n) {ω : Disorder n}
    (hω : ω ∈ oneWordEvent γ (Nat.clog 2 n) 0 h (Real.exp (-2 * a - 4) * γ ^ wordLen (Nat.clog 2 n) / (4 * Nat.clog 2 n))) :
    let t := γ ^ wordLen (Nat.clog 2 n) * wordAmplitude ω (Nat.clog 2 n) 0 h
    gap (hamiltonian (mainW lam) γ ω) ≤ 2 * t * Real.exp (-2 * a - 4) ^ 2 ^ (Nat.clog 2 n - 1) ∧
      2 * t * Real.exp (-2 * a - 4) ^ 2 ^ (Nat.clog 2 n - 1) ≤ 2 * Real.exp (-(a + 2) * n) ∧
      2 * Real.exp (-(a + 2) * n) < Real.exp (-a * n) ∧
      (Even n → gap (neutralPart (hamiltonian (mainW lam) γ ω)) ≤ 2 * t * Real.exp (-2 * a - 4) ^ 2 ^ (Nat.clog 2 n - 1)) := by
  intro t
  obtain ⟨h8, -, hnm, -⟩ := clog_word_fits hn
  set m := Nat.clog 2 n with hm
  set q := Real.exp (-2 * a - 4) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  obtain ⟨hξ, hv⟩ := hω
  have hT0 : 0 < γ ^ wordLen m := pow_pos hγ _
  have hξ1 : wordAmplitude ω m 0 h ≤ 1 := (ω (Sum.inr _)).2.2
  have ht0 : 0 < t := mul_pos hT0 (by linarith)
  have ht4 : γ ^ wordLen m / 4 ≤ t := by simp only [t]; nlinarith
  have ht1 : t ≤ 1 := mul_le_one₀ (pow_le_one₀ hγ.le (by linarith)) (by linarith) hξ1
  have hwt : (mainFamily lam).wordT γ ω m 0 h = t := by
    change γ ^ wordLen m * 1 * wordAmplitude ω m 0 h = _
    rw [mul_one]
  have hH := ((mainFamily lam).hamiltonian_isRealSymm γ ω).isHermitian
  obtain ⟨Hr, hHr, hpres, hsplit⟩ := (mainFamily lam).oneWord_split (j := m) h8 h hnm γ ω
  -- two orthonormal eigenvectors in the sector of any configuration of the rest
  have key : ∀ (ρ₀ : RestConfig (block n 0 (wordLen m))) (δ : ℝ), 2 * t * q ^ 2 ^ (m - 1) < δ →
      gap (hamiltonian (mainW lam) γ ω) < δ ∧ HasCloseLevels (sectorPart (restMag ρ₀) (hamiltonian (mainW lam) γ ω)) δ := by
    intro ρ₀ δ hδ
    rw [mainW_eq]
    obtain ⟨χ, E, hχ1, hχE, hχ0⟩ := exists_eigenvector_in_block hHr hpres ρ₀
    obtain ⟨σ, φ, ψ, hσ0, hσ, hφ1, hψ1, hφψ, hφ, hψ⟩ := exists_level_pair (q := q) (by omega : 1 ≤ m) (hwt ▸ ht0)
      (fun i _ _ => by
        have := abs_signDot_le_of_field_event hq0 hT0.le hv ht4 (signSeq m i)
        exact (this.1.trans this.2).trans (le_of_eq (by rw [← hwt])))
      (inj_conjTranspose_mul (glueWord_injective h)) hsplit hχ1 hχE
    have hsup : ∀ (θ : SignVec m → ℂ) (τ : Config n), magnetization τ ≠ restMag ρ₀ → (inj (glueWord n m 0) *ᵥ tensorVec θ χ) τ = 0 := by
      intro θ τ hτ
      refine Finset.sum_eq_zero fun p _ => ?_
      simp only [inj, tensorVec]
      by_cases hp : τ = glueWord n m 0 p
      · rw [hχ0 p.2 (fun he => hτ (hp ▸ (magnetization_glueWord h p).trans he)), mul_zero, mul_zero]
      · simp [hp]
    have hd : |E + σ - (E - σ)| < δ := by
      rw [show E + σ - (E - σ) = 2 * σ by ring, abs_of_nonneg (by linarith)]
      have hσ' : σ ≤ t * q ^ 2 ^ (m - 1) := hσ.trans (le_of_eq (by rw [← hwt]))
      linarith
    exact ⟨(HasCloseLevels.of_orthonormal hH hφ1 hψ1 hφψ hφ hψ hd).gap_lt,
      HasCloseLevels.sector_of_orthonormal hH (hsup φ) (hsup ψ) hφ1 hψ1 hφψ hφ hψ hd⟩
  have hD : n ≤ 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]; exact hnm
  obtain ⟨c1, c2⟩ := two_mul_pow_lt_exp ha ht1 (by omega : 1 ≤ n) hD
  refine ⟨le_of_forall_gt fun δ hδ => (key (fun _ => false) δ hδ).1, (le_of_eq (mul_assoc _ _ _)).trans c1, c2, fun hev => ?_⟩
  obtain ⟨ρ₀, hρ⟩ := exists_restMag_eq_zero h hev
  refine le_of_forall_gt fun δ hδ => ?_
  have h1 := (key ρ₀ δ hδ).2
  rw [hρ] at h1
  exact HasCloseLevels.gap_lt (A := neutralPart (hamiltonian (mainW lam) γ ω)) h1

/-- Lines 1697-1705, every member, for every word family (in particular `W(λ)`), every realization, time and site: with `Z = Z_x`, `P = P_x`,
`tr(τ_t(Z) Z) = tr(1-P) + tr(P τ_t(Z) Z P) ≥ tr(1-P) - tr P = 2^n - 2 tr P`; the second trace is real and at least `-tr P`, all traces are real, and
`‖τ_t(Z) Z‖ = 1`. -/
theorem trace_chain (F : WordFamily) (γ : ℝ) (ω : Disorder n) (t : ℝ) (x : Fin n) :
    let A := heisenberg (hamiltonian F.toW γ ω) t (pauliZ x) * pauliZ x
    let P := wordProjSum x
    trace A = trace (1 - P) + trace (P * A * P) ∧
      ((trace A).im = 0 ∧ (trace (P * A * P)).im = 0 ∧ (trace (1 - P)).im = 0 ∧ (trace P).im = 0) ∧
      ‖A‖ = 1 ∧ -(trace P).re ≤ (trace (P * A * P)).re ∧
      (trace (1 - P)).re - (trace P).re ≤ (trace A).re ∧
      (trace (1 - P)).re - (trace P).re = (2 : ℝ) ^ n - 2 * (trace P).re := by
  classical
  intro A P
  obtain ⟨h1, h2, h3⟩ := trace_heisenberg_pauliZ F γ ω t x
  have hPd : P = diagonal (fun σ => if InWord σ x then (1 : ℂ) else 0) := (wordProjSum_eq x).1
  have hPim : (trace P).im = 0 := by
    rw [hPd, trace_diagonal, Complex.im_sum]
    exact Finset.sum_eq_zero fun σ _ => by split_ifs <;> simp
  have h1n : trace (1 : Op n) = ((2 ^ n : ℝ) : ℂ) := by
    rw [trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have hQim : (trace (1 - P)).im = 0 := by rw [trace_sub, h1n, Complex.sub_im, Complex.ofReal_im, hPim, sub_zero]
  have hQre : (trace (1 - P)).re = (2 : ℝ) ^ n - (trace P).re := by rw [trace_sub, h1n, Complex.sub_re, Complex.ofReal_re]
  have h1' : trace A = trace (1 - P) + trace (P * A * P) := h1
  have h2' : (trace A).im = 0 := h2
  have h3' : (2 : ℝ) ^ n - 2 * (trace P).re ≤ (trace A).re := h3
  have him := congrArg Complex.im h1'
  have hre := congrArg Complex.re h1'
  rw [Complex.add_im] at him
  rw [Complex.add_re] at hre
  refine ⟨h1', ⟨h2', by linarith, hQim, hPim⟩, ?_, by linarith, by linarith, by linarith⟩
  -- `A` is unitary
  have hH : (hamiltonian F.toW γ ω).IsHermitian := (F.hamiltonian_isRealSymm γ ω).isHermitian
  set T := heisenberg (hamiltonian F.toW γ ω) t (pauliZ x) with hT
  have hTT : T * T = 1 := by
    obtain ⟨u1, u2⟩ := evol_mul_conjTranspose hH t
    rw [hT, heisenberg_eq hH]
    set U := evol (hamiltonian F.toW γ ω) t
    calc U * pauliZ x * Uᴴ * (U * pauliZ x * Uᴴ) = U * pauliZ x * (Uᴴ * U) * pauliZ x * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (pauliZ x * pauliZ x) * Uᴴ := by rw [u2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [pauliZ_mul_self, Matrix.mul_one, u1]
  have hAA : Aᴴ * A = 1 := by
    have hTh : Tᴴ = T := by rw [hT, conjTranspose_heisenberg hH, (pauliZ_isHermitian x).eq]
    change (T * pauliZ x)ᴴ * (T * pauliZ x) = 1
    rw [conjTranspose_mul, (pauliZ_isHermitian x).eq, hTh, Matrix.mul_assoc, ← Matrix.mul_assoc T T, hTT, Matrix.one_mul, pauliZ_mul_self]
  have h5 := l2_opNorm_conjTranspose_mul_self A
  rw [hAA, show ‖(1 : Op n)‖ = 1 from norm_one] at h5
  nlinarith [norm_nonneg A]

end SpinCorrelations

end
