module

public import SpinCorrelations.Lib.Rot.ExampleWord
public import SpinCorrelations.Lib.Rot.ExampleEvents
public import SpinCorrelations.Lib.Rot.SureCoverMeas
public import SpinCorrelations.Lib.Prob.ResonantCount
public import SpinCorrelations.Lib.Prob.SimpleSpectrum
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The limit of `E max |Cov(A_n,B_n)|` in the example (lines 1247-1261). -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {n m d : ℕ}

/-- On the event of the `i`-th interval, `H_n` has a unit eigenvector (a central eigenvector of the word, tensored with the alternating exterior) with
`|Cov(A_n,B_n)| ≥ 1 - 24q²`; it is supported on the configurations `altWord`. For every bridge weight `b`. -/
theorem exists_example_eigenvector (b : ℕ → ℝ) {γ q : ℝ} (hγ : 0 < γ) (hq : 0 < q) (hq8 : q < 1 / 8) (hd : 1 ≤ d) (hm : 8 ≤ m)
    (hmd : d ≤ 4 * m - 4) {ω : Disorder n} {i : Fin (exampleCount n m d)} (hω : ω ∈ exampleEvent n m d γ q i) :
    ∃ (u : Config n → ℂ) (E : ℝ), braket u u = 1 ∧ hamiltonian (allWords b).toW γ ω *ᵥ u = (E : ℂ) • u ∧
      1 - 24 * q ^ 2 ≤ ‖cov u (exampleA n m d) (exampleB n m d)‖ ∧
      ∀ σ, (∀ s, σ ≠ altWord n m (i * (wordLen m + d)) s) → u σ = 0 := by
  obtain ⟨h, hξ, hv⟩ := hω
  have hk := pow_pos hγ (wordLen m)
  have ht : (allWords b).wordT γ ω m (i * (wordLen m + d)) h = γ ^ wordLen m * wordAmplitude ω m (i * (wordLen m + d)) h := by
    change γ ^ wordLen m * 1 * wordAmplitude ω m (i * (wordLen m + d)) h = _
    rw [mul_one]
  have ht1 : γ ^ wordLen m / 2 ≤ γ ^ wordLen m * wordAmplitude ω m (i * (wordLen m + d)) h := by
    have := mul_le_mul_of_nonneg_left hξ hk.le
    linarith
  obtain ⟨φ, E, a1, a2, a3⟩ := exists_eigenvector_cov_letters (m := m) (by omega) (v := effField γ ω m (i * (wordLen m + d)) h)
    (t := γ ^ wordLen m * wordAmplitude ω m (i * (wordLen m + d)) h) (by linarith) hq hq8 fun j _ _ => by
      obtain ⟨c1, c2⟩ := abs_signDot_le_of_field_event (t := γ ^ wordLen m * wordAmplitude ω m (i * (wordLen m + d)) h) hq.le hk.le hv (by linarith) (signSeq m j)
      exact c1.trans c2
  obtain ⟨-, -, c, -, hc⟩ := (allWords b).hamiltonian_mul_inj_altWord (j := m) hm h γ ω
  have h1 := hc φ E (by rw [ht]; exact a2)
  refine ⟨inj (altWord n m (i * (wordLen m + d))) *ᵥ φ, E + c, (braket_inj (altWord_injective h) φ φ).trans a1, h1,
    (cov_example hd hm hmd i φ).2 q a3, fun σ hσ => ?_⟩
  refine Finset.sum_eq_zero fun s _ => ?_
  have h2 : inj (altWord n m (i * (wordLen m + d))) σ s = 0 := by simp [inj, hσ s]
  exact mul_eq_zero_of_left h2 _

/-- For a simple spectrum a unit eigenvector in the sector `p` with `|Cov| ≥ c` belongs, up to a phase, to every eigenbasis of the sector; so `max_ψ |Cov_ψ| ≥ c`. -/
theorem le_maxAbsCov_of_simple {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hs : HasSimpleSpectrum H) {p : ι → Prop} [DecidablePred p] (hcard : Fintype.card {i // p i} = Fintype.card K) {ψ : K → ι → ℂ}
    (ho : ∀ i j, braket (ψ i) (ψ j) = if i = j then 1 else 0) (hE : ∀ k, ∃ E : ℝ, H *ᵥ ψ k = (E : ℂ) • ψ k) (hψ : ∀ k i, ¬p i → ψ k i = 0)
    {u : ι → ℂ} (hu1 : braket u u = 1) {E : ℝ} (huE : H *ᵥ u = (E : ℂ) • u) (hu : ∀ i, ¬p i → u i = 0) {X Y : Matrix ι ι ℂ} {c : ℝ}
    (hc : c ≤ ‖cov u X Y‖) : c ≤ maxAbsCov ψ X Y := by
  have h1 := card_le_of_simple (R := Unit) hH hs hcard ho hE hψ (u := fun _ => u) (fun i j => by rw [hu1, ite_eq_left (Subsingleton.elim i j)])
    (fun _ => ⟨E, huE⟩) (fun _ => hu) (X := X) (Y := Y) (c := c) fun _ => hc
  rw [Fintype.card_unit] at h1
  obtain ⟨⟨k, hk⟩⟩ := (Nat.card_pos_iff.1 h1).1
  exact hk.trans (le_ciSup (f := fun i => ‖cov (ψ i) X Y‖) (Set.finite_range _).bddAbove k)

/-- Lines 1254-1258: the expected maximum is at least `(1 - (1-p_q)^M)(1-24q²)`, `p_q = ½(qγ^k/(4m))^m`, for every choice of eigenbases, in the full space
and, for even `n`, in the neutral sector; for every bridge weight, so for every `λ`. -/
theorem lintegral_example_ge (b : ℕ → ℝ) {γ q : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hq : 0 < q) (hq8 : q < 1 / 8) (hd : 1 ≤ d) (hm : 8 ≤ m) (hmd : d ≤ 4 * m - 4) :
    (∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian (allWords b).toW γ ω) (ψ ω)) →
      ENNReal.ofReal ((1 - 24 * q ^ 2) * (1 - (1 - 1 / 2 * (q * γ ^ wordLen m / (4 * m)) ^ m) ^ exampleCount n m d)) ≤
        ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) (exampleA n m d) (exampleB n m d)) ∂disorderMeasure n) ∧
    (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ, (∀ ω, IsNeutralEigenbasis (hamiltonian (allWords b).toW γ ω) (ψ ω)) →
      ENNReal.ofReal ((1 - 24 * q ^ 2) * (1 - (1 - 1 / 2 * (q * γ ^ wordLen m / (4 * m)) ^ m) ^ exampleCount n m d)) ≤
        ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) (exampleA n m d) (exampleB n m d)) ∂disorderMeasure n) := by
  obtain ⟨-, hE, hp⟩ := exampleEvent_indep (n := n) hγ hγ8 hq hq8 hd hm hmd
  have hm' : MeasurableSet (⋃ i, exampleEvent n m d γ q i) := MeasurableSet.iUnion fun i => (hE i).1
  have hc : 0 ≤ 1 - 24 * q ^ 2 := by nlinarith
  have hs := ae_hasSimpleSpectrum_aux (allWords b).toW γ n
  have hH : ∀ ω : Disorder n, (hamiltonian (allWords b).toW γ ω).IsHermitian := fun ω => ((allWords b).hamiltonian_isRealSymm γ ω).isHermitian
  have h1 := (example_intervals (n := n) hd hm hmd).1
  refine ⟨fun ψ hψ => ofReal_mul_le_lintegral hm' hc hp ?_, fun hn ψ hψ => ofReal_mul_le_lintegral hm' hc hp ?_⟩
  · filter_upwards [hs] with ω h2 hω
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hω
    obtain ⟨u, E, c1, c2, c3, -⟩ := exists_example_eigenvector b hγ hq hq8 hd hm hmd hi
    exact le_maxAbsCov_of_simple (hH ω) h2 (p := fun _ => True) (Fintype.card_congr (Equiv.Set.univ _)) (hψ ω).orthonormal (hψ ω).eigenvector
      (fun _ _ h => absurd trivial h) c1 c2 (fun _ h => absurd trivial h) c3
  · filter_upwards [hs] with ω h2 hω
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hω
    obtain ⟨u, E, c1, c2, c3, c4⟩ := exists_example_eigenvector b hγ hq hq8 hd hm hmd hi
    exact le_maxAbsCov_of_simple (hH ω) h2 (p := fun σ => magnetization σ = 0) rfl (hψ ω).orthonormal (hψ ω).eigenvector (hψ ω).neutral
      c1 c2 (fun σ hσ => c4 σ fun s hs => hσ (by rw [hs]; exact magnetization_altWord hn (h1 i) s)) c3

/-- The upper bound: `E max |Cov(A_n,B_n)| ≤ 1` for all families of unit vectors (line 1261). -/
theorem lintegral_example_le {K : Type*} {ψ : Disorder n → K → Config n → ℂ} (hψ : ∀ ω k, braket (ψ ω k) (ψ ω k) = 1) :
    ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) (exampleA n m d) (exampleB n m d)) ∂disorderMeasure n ≤ 1 := by
  calc _ ≤ ∫⁻ _ω, 1 ∂disorderMeasure n := lintegral_mono fun ω => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.iSup_le (fun k => norm_cov_le_one (hψ ω k) (prod_pauliZ _).2 (prod_pauliZ _).2) zero_le_one)
    _ = 1 := by simp

/-- Lines 1259-1260: first `n → ∞`, then `q → 0`. If `f ≤ 1` and `f(n) ≥ (1-24q²)(1-(1-p_q)^{M(n)})` for every `0 < q < 1/8`, with `0 < p_q ≤ 1` not
depending on `n` and `M(n) → ∞`, then `f → 1`; also along a filter finer than `n → ∞`, as the even integers. -/
theorem tendsto_one_of_example_bounds {l : Filter ℕ} (hl : l ≤ atTop) {f : ℕ → ENNReal} (hf : ∀ᶠ n in l, f n ≤ 1) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {p : ℝ → ℝ} (hp : ∀ q, 0 < q → q < 1 / 8 → 0 < p q ∧ p q ≤ 1)
    (h : ∀ q, 0 < q → q < 1 / 8 → ∀ᶠ n in l, ENNReal.ofReal ((1 - 24 * q ^ 2) * (1 - (1 - p q) ^ M n)) ≤ f n) : Tendsto f l (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => hf.mono fun n hn => hn.trans_lt ha⟩
  have ha' : a ≠ ⊤ := ne_top_of_lt ha
  have hx0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hx1 : a.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal ha' ENNReal.one_ne_top).2 ha
    rwa [ENNReal.toReal_one] at this
  obtain ⟨q, hq0, hq8, hq⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 / 8 ∧ a.toReal < 1 - 24 * q ^ 2 :=
    ⟨(1 - a.toReal) / 16, by linarith, by linarith, by nlinarith⟩
  obtain ⟨hp0, hp1⟩ := hp q hq0 hq8
  have h1 : Tendsto (fun n => (1 - 24 * q ^ 2) * (1 - (1 - p q) ^ M n)) l (𝓝 ((1 - 24 * q ^ 2) * (1 - 0))) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp hM).mono_left hl).const_sub 1).const_mul _
  rw [sub_zero, mul_one] at h1
  filter_upwards [h q hq0 hq8, h1.eventually (lt_mem_nhds hq)] with n h2 h3
  refine lt_of_lt_of_le ?_ h2
  rw [← ENNReal.ofReal_toReal ha']
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx0).2 h3

/-- The limits of lines 1211-1216 for every bridge weight `b` (so for every `λ`): full space, and neutral sector along the even integers. -/
theorem tendsto_example (b : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hd : 1 ≤ d) (hm : 8 ≤ m) (hmd : d ≤ 4 * m - 4) :
    (∀ ψ : ∀ n : ℕ, Disorder n → Config n → Config n → ℂ, (∀ n ω, IsEigenbasis (hamiltonian (allWords b).toW γ ω) (ψ n ω)) →
      Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ n ω) (exampleA n m d) (exampleB n m d)) ∂disorderMeasure n) atTop (𝓝 1)) ∧
    ∀ ψ : ∀ n : ℕ, Disorder n → NeutralConfig n → Config n → ℂ, (∀ n, Even n → ∀ ω, IsNeutralEigenbasis (hamiltonian (allWords b).toW γ ω) (ψ n ω)) →
      Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ n ω) (exampleA n m d) (exampleB n m d)) ∂disorderMeasure n) (atTop ⊓ 𝓟 {n | Even n}) (𝓝 1) := by
  have hM : Tendsto (fun n => exampleCount n m d) atTop atTop := Nat.tendsto_div_const_atTop (by unfold wordLen; omega)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hg : γ ^ wordLen m ≤ 1 := pow_le_one₀ hγ.le (by linarith)
  have hg0 := pow_pos hγ (wordLen m)
  have hp : ∀ q : ℝ, 0 < q → q < 1 / 8 → 0 < 1 / 2 * (q * γ ^ wordLen m / (4 * m)) ^ m ∧ 1 / 2 * (q * γ ^ wordLen m / (4 * m)) ^ m ≤ 1 := by
    intro q hq hq8
    have h1 : 0 < q * γ ^ wordLen m / (4 * m) := by positivity
    have h2 : q * γ ^ wordLen m / (4 * m) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := mul_le_mul hq8.le hg hg0.le (by norm_num)
      linarith
    exact ⟨by positivity, by linarith [pow_le_one₀ (n := m) h1.le h2]⟩
  refine ⟨fun ψ hψ => ?_, fun ψ hψ => ?_⟩
  · exact tendsto_one_of_example_bounds le_rfl (Eventually.of_forall fun n => lintegral_example_le fun ω k => ((hψ n ω).orthonormal k k).trans (ite_eq_left rfl)) hM hp
      fun q hq hq8 => Eventually.of_forall fun n => (lintegral_example_ge b hγ hγ8 hq hq8 hd hm hmd).1 (ψ n) (hψ n)
  · have he : ∀ᶠ n in atTop ⊓ 𝓟 {n : ℕ | Even n}, Even n := eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
    exact tendsto_one_of_example_bounds inf_le_left (he.mono fun n hn => lintegral_example_le fun ω k => ((hψ n hn ω).orthonormal k k).trans (ite_eq_left rfl)) hM hp
      fun q hq hq8 => he.mono fun n hn => (lintegral_example_ge b hγ hγ8 hq hq8 hd hm hmd).2 hn (ψ n) (hψ n hn)

end SpinCorrelations

end
