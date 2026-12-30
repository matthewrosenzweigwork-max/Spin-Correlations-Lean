module

public import SpinCorrelations.Lib.Prob.JointBasis
public import SpinCorrelations.Lib.Prob.WordEvent
public import SpinCorrelations.Lib.Chain.FreeCount
public import SpinCorrelations.Lib.Chain.TwoSplit
public import SpinCorrelations.Lib.Chain.WordObs
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.Card_neutralConfig
public import Mathlib.Data.Nat.Choose.Central

/-! # Many resonant eigenvectors in every eigenbasis: counting, averages, expectation -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory
open scoped Kronecker

/-- Restriction of the second factor to a block. -/
theorem intertwine_restrict {ι A R S : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]
    [Fintype S] [DecidableEq S] {f : A × R → ι} {g : S → R} {H : Matrix ι ι ℂ} {G : Matrix A A ℂ} {Hr : Matrix R R ℂ}
    {Hs : Matrix S S ℂ} (hint : H * inj f = inj f * (G ⊗ₖ 1 + 1 ⊗ₖ Hr)) (hg : Hr * inj g = inj g * Hs) :
    H * inj (fun q : A × S => f (q.1, g q.2)) = inj (fun q : A × S => f (q.1, g q.2)) * (G ⊗ₖ 1 + 1 ⊗ₖ Hs) := by
  have e : inj (fun q : A × S => f (q.1, g q.2)) = inj f * ((1 : Matrix A A ℂ) ⊗ₖ inj g) := by
    ext σ ⟨a, s⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single (a, g s)]
    · simp [inj]
    · rintro ⟨a', r⟩ _ hne
      simp only [inj, kroneckerMap_apply, Matrix.one_apply]
      split_ifs with h1 h2 h3 <;> simp_all
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e, ← Matrix.mul_assoc, hint, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  rw [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, hg]
  simp only [Matrix.one_mul, Matrix.mul_one]

/-- A block of a matrix without entries between the values `0` and `≠ 0` of `μ`. -/
theorem mul_inj_val {R : Type*} [Fintype R] [DecidableEq R] {μ : R → ℤ} {Hr : Matrix R R ℂ}
    (h : ∀ ρ ρ', μ ρ ≠ μ ρ' → Hr ρ ρ' = 0) :
    Hr * inj (Subtype.val : {ρ // μ ρ = 0} → R) = inj (Subtype.val : {ρ // μ ρ = 0} → R) * Hr.submatrix Subtype.val Subtype.val := by
  ext ρ s
  rw [Matrix.mul_apply, Finset.sum_eq_single s.1]
  · rw [Matrix.mul_apply]
    by_cases hρ : μ ρ = 0
    · rw [Finset.sum_eq_single (⟨ρ, hρ⟩ : {ρ // μ ρ = 0})]
      · simp [inj]
      · intro s' _ hne
        have : ρ ≠ s'.1 := fun h => hne (Subtype.ext h.symm)
        simp [inj, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [h ρ s.1 (by rw [s.2]; exact hρ), zero_mul, Finset.sum_eq_zero]
      intro s' _
      have : ρ ≠ s'.1 := fun h => hρ (h ▸ s'.2)
      simp [inj, this]
  · intro ρ' _ hne; simp [inj, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The version of `card_resonant_le` for a sector: only the vectors of the rest with `μ ρ = 0` are used, and `f (s, ρ)` lies in the
sector for these. -/
theorem card_resonant_sector_le {ι K A R : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
    [Fintype R] [DecidableEq R] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hs : HasSimpleSpectrum H) {p : ι → Prop} [DecidablePred p]
    (hcard : Fintype.card {i // p i} = Fintype.card K) {ψ : K → ι → ℂ}
    (ho : ∀ i j, braket (ψ i) (ψ j) = if i = j then 1 else 0) (hE : ∀ k, ∃ E : ℝ, H *ᵥ ψ k = (E : ℂ) • ψ k)
    (hψ : ∀ k i, ¬p i → ψ k i = 0) {f : A × R → ι} (hf : Function.Injective f) {μ : R → ℤ} (hfp : ∀ q, μ q.2 = 0 → p (f q))
    {G : Matrix A A ℂ} {Hr : Matrix R R ℂ} (hHr : Hr.IsHermitian) (hμ : ∀ ρ ρ', μ ρ ≠ μ ρ' → Hr ρ ρ' = 0)
    (hint : H * inj f = inj f * (G ⊗ₖ 1 + 1 ⊗ₖ Hr))
    {φ : A → ℂ} (hφ1 : braket φ φ = 1) {E : ℝ} (hφ : G *ᵥ φ = (E : ℂ) • φ) {X Y : Matrix ι ι ℂ} {X₀ Y₀ : Matrix A A ℂ}
    (hX : X * inj f = inj f * (X₀ ⊗ₖ 1)) (hY : Y * inj f = inj f * (Y₀ ⊗ₖ 1)) {c : ℝ} (hc : c ≤ ‖cov φ X₀ Y₀‖) :
    Nat.card {ρ // μ ρ = 0} ≤ Nat.card {k // c ≤ ‖cov (ψ k) X Y‖} := by
  have hX' : ∀ {X : Matrix ι ι ℂ} {X₀ : Matrix A A ℂ}, X * inj f = inj f * (X₀ ⊗ₖ 1) →
      X * inj (fun q : A × {ρ // μ ρ = 0} => f (q.1, q.2.1)) = inj (fun q : A × {ρ // μ ρ = 0} => f (q.1, q.2.1)) * (X₀ ⊗ₖ 1) := by
    intro X X₀ h
    have h0 : (0 : Matrix R R ℂ) * inj (Subtype.val : {ρ // μ ρ = 0} → R) =
        inj (Subtype.val : {ρ // μ ρ = 0} → R) * (0 : Matrix {ρ // μ ρ = 0} {ρ // μ ρ = 0} ℂ) := by
      rw [Matrix.zero_mul, Matrix.mul_zero]
    have := intertwine_restrict (f := f) (G := X₀) (Hr := 0) (by rw [kronecker_zero, add_zero]; exact h) h0
    rwa [kronecker_zero, add_zero] at this
  rw [Nat.card_eq_fintype_card]
  exact card_resonant_le hH hs hcard ho hE hψ (f := fun q : A × {ρ // μ ρ = 0} => f (q.1, q.2.1))
    (hf.comp (Function.injective_id.prodMap Subtype.val_injective)) (fun q => hfp _ q.2.2) (hHr.submatrix _)
    (intertwine_restrict hint (mul_inj_val hμ)) hφ1 hφ (hX' hX) (hX' hY) hc

namespace WordFamily

variable (F : WordFamily)

/-- A resonant vector for the two-word matrix `G`: a unit eigenvector of `opG` with `|Cov(J ⊗ 1, 1 ⊗ J)| ≥ 1/2`. On the event
(2.17), (4.6), and under (4.14), it exists by lines 1426-1443. -/
def Resonant {m : ℕ} (G : Matrix (SignVec m × SignVec m) (SignVec m × SignVec m) ℂ) : Prop :=
  ∃ (φ : SignVec m × SignVec m → ℂ) (E : ℝ), braket φ φ = 1 ∧ G *ᵥ φ = (E : ℂ) • φ ∧
    1 / 2 ≤ ‖cov φ (signJ m ⊗ₖ 1) (1 ⊗ₖ signJ m)‖

variable {F} {j n a r : ℕ} {γ : ℝ} {ω : Disorder n}

/-- Lines 1445-1455 in the chain, lines 1445-1449, for every word family. If the matrix `G` of the two words has a resonant vector
(supplied by lines 1426-1443) and the spectrum of `H_n` is simple, then in every orthonormal eigenbasis at least `dim 𝓕_T` vectors have
`|Cov(J_x, J_{x+r})| ≥ 1/2`; in every eigenbasis of the neutral sector at least as many as there are neutral configurations of
the rest in `𝓕_T`. -/
theorem card_resonant (hj : F.j₀ ≤ j) (hr : r ∈ F.dist j) (hF : a + (wordLen (F.size j) + r) ≤ n)
    (hH : (hamiltonian F.toW γ ω).IsHermitian) (hs : HasSimpleSpectrum (hamiltonian F.toW γ ω))
    (hres : Resonant (opG (effField γ ω (F.size j) a (by omega)) (F.wordT γ ω j a (by omega))
      (effField γ ω (F.size j) (a + r) (by omega)) (F.wordT γ ω j (a + r) (by omega)) (F.bridgeU γ ω j a r hF)))
    (hx : a + 9 + 2 ≤ n) {x' : ℕ} (hx' : x' + 2 ≤ n) (he : x' = a + r + 9) :
    (∀ ψ : Config n → Config n → ℂ, IsEigenbasis (hamiltonian F.toW γ ω) ψ →
      Fintype.card (F.FreeRest n j a (a + r)) ≤ Nat.card {σ // 1 / 2 ≤ ‖cov (ψ σ)
        (opJAt n (a + 9) hx) (opJAt n x' hx')‖}) ∧
    ∀ ψ : NeutralConfig n → Config n → ℂ, IsNeutralEigenbasis (hamiltonian F.toW γ ω) ψ →
      Nat.card {ρ : F.FreeRest n j a (a + r) // restMag ρ.1 = 0} ≤ Nat.card {σ // 1 / 2 ≤ ‖cov (ψ σ)
        (opJAt n (a + 9) hx) (opJAt n x' hx')‖} := by
  subst he
  have hd := F.disjoint_selected (n := n) (a := a) hj hr
  have ha : a + wordLen (F.size j) ≤ n := by omega
  have hb : a + r + wordLen (F.size j) ≤ n := by omega
  obtain ⟨Hr, hHr, hHrM, hint⟩ := F.twoWord_split hj hr hF γ ω
  obtain ⟨φ, E, hφ1, hφ, hc⟩ := hres
  obtain ⟨hX, hY, -, -⟩ := F.opJAt_mul_inj_glueFree hj ha hb hd
  have hinj := F.glueFree_injective ha hb hd
  refine ⟨fun ψ hψ => ?_, fun ψ hψ => ?_⟩
  · exact card_resonant_le hH hs (p := fun _ => True) (Fintype.card_congr (Equiv.Set.univ _)) hψ.orthonormal hψ.eigenvector
      (fun _ _ h => absurd trivial h) hinj (fun _ => trivial) hHr hint hφ1 hφ hX hY hc
  · exact card_resonant_sector_le hH hs (p := fun σ => magnetization σ = 0) rfl hψ.orthonormal hψ.eigenvector hψ.neutral
      hinj (μ := fun ρ : F.FreeRest n j a (a + r) => restMag ρ.1) (fun q hq => (magnetization_glueTwo ha hb hd _).trans hq)
      hHr hHrM hint hφ1 hφ hX hY hc

end WordFamily

/-- A lower bound for the average from the number of large members. -/
theorem avgAbsCov_ge {ι K : Type*} [Fintype ι] [Fintype K] (ψ : K → ι → ℂ) (X Y : Matrix ι ι ℂ) :
    (Fintype.card K : ℝ)⁻¹ * (1 / 2 * Nat.card {k // 1 / 2 ≤ ‖cov (ψ k) X Y‖}) ≤ avgAbsCov ψ X Y := by
  classical
  unfold avgAbsCov
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm, ← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ (fun k => ‖cov (ψ k) X Y‖) _ fun k hk => (Finset.mem_filter.1 hk).2).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _

/-- `2^{-l} binom(l, l/2)` is nonincreasing in even `l` (line 1461): `binom(2(l+d), l+d) ≤ 4^d binom(2l, l)`. -/
theorem centralBinom_add_le (l d : ℕ) : Nat.centralBinom (l + d) ≤ 4 ^ d * Nat.centralBinom l := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.succ_mul_centralBinom_succ (l + d)
    have h2 : Nat.centralBinom (l + d + 1) ≤ 4 * Nat.centralBinom (l + d) := by
      have h3 : (l + d + 1) * Nat.centralBinom (l + d + 1) ≤ (l + d + 1) * (4 * Nat.centralBinom (l + d)) := by
        rw [h]; nlinarith [Nat.zero_le (Nat.centralBinom (l + d))]
      exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos _)
    calc Nat.centralBinom (l + (d + 1)) ≤ 4 * Nat.centralBinom (l + d) := h2
      _ ≤ 4 * (4 ^ d * Nat.centralBinom l) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

theorem choose_half_le {n k : ℕ} (hn : Even n) (hk : 2 * k ≤ n) :
    n.choose (n / 2) ≤ 2 ^ (2 * k) * (n - 2 * k).choose ((n - 2 * k) / 2) := by
  obtain ⟨l, rfl⟩ := hn
  have h := centralBinom_add_le (l - k) k
  rw [Nat.sub_add_cancel (by omega)] at h
  simp only [Nat.centralBinom_eq_two_mul_choose] at h
  have e1 : (l + l) / 2 = l := by omega
  have e2 : (l + l - 2 * k) / 2 = l - k := by omega
  have e3 : l + l - 2 * k = 2 * (l - k) := by omega
  rw [e1, e2, e3, pow_mul, show l + l = 2 * l by ring]
  exact h

namespace WordFamily

variable {F : WordFamily} {j n a r : ℕ} {γ : ℝ} {ω : Disorder n}

/-- Lines 1450-1463, for every word family with `ex j ≤ size j`. On the resonance event (resonant vector
supplied by lines 1426-1443; simple spectrum) the average of `|Cov(J_x, J_{x+r})|` over any eigenbasis is at least `2^{-2k-2}`, and so is, for
even `n`, the average over any eigenbasis of the neutral sector. -/
theorem avg_resonant (hj : F.j₀ ≤ j) (hex : F.ex j ≤ F.size j) (hr : r ∈ F.dist j) (hF : a + (wordLen (F.size j) + r) ≤ n)
    (hH : (hamiltonian F.toW γ ω).IsHermitian) (hs : HasSimpleSpectrum (hamiltonian F.toW γ ω))
    (hres : Resonant (opG (effField γ ω (F.size j) a (by omega)) (F.wordT γ ω j a (by omega))
      (effField γ ω (F.size j) (a + r) (by omega)) (F.wordT γ ω j (a + r) (by omega)) (F.bridgeU γ ω j a r hF)))
    (hx : a + 9 + 2 ≤ n) {x' : ℕ} (hx' : x' + 2 ≤ n) (he : x' = a + r + 9) :
    (∀ ψ : Config n → Config n → ℂ, IsEigenbasis (hamiltonian F.toW γ ω) ψ →
      (2 : ℝ)⁻¹ ^ (2 * wordLen (F.size j) + 2) ≤ avgAbsCov ψ (opJAt n (a + 9) hx)
        (opJAt n x' hx')) ∧
    (Even n → ∀ ψ : NeutralConfig n → Config n → ℂ, IsNeutralEigenbasis (hamiltonian F.toW γ ω) ψ →
      (2 : ℝ)⁻¹ ^ (2 * wordLen (F.size j) + 2) ≤ avgAbsCov ψ (opJAt n (a + 9) hx)
        (opJAt n x' hx')) := by
  obtain ⟨h1, h2⟩ := card_resonant hj hr hF hH hs hres hx hx' he
  have hk2 : 2 * wordLen (F.size j) ≤ n := by have := F.dist_ge hj hr; omega
  have hp : (2 : ℝ)⁻¹ ^ (2 * wordLen (F.size j) + 2) = (2 ^ (2 * wordLen (F.size j)))⁻¹ * (1 / 4) := by
    rw [pow_add, inv_pow]; norm_num
  refine ⟨fun ψ hψ => ?_, fun hn ψ hψ => ?_⟩
  · refine le_trans ?_ (avgAbsCov_ge ψ _ _)
    have h3 := (F.card_freeRest_ge hj hex hr hF).2.trans (Nat.mul_le_mul_left 2 (h1 ψ hψ))
    have h4 : (2 : ℝ) ^ (n - 2 * wordLen (F.size j)) ≤
        2 * ((Nat.card {σ // 1 / 2 ≤ ‖cov (ψ σ) (opJAt n (a + 9) hx) (opJAt n x' hx')‖} : ℕ) : ℝ) := by exact_mod_cast h3
    have h5 : (Fintype.card (Config n) : ℝ) = 2 ^ (2 * wordLen (F.size j)) * 2 ^ (n - 2 * wordLen (F.size j)) := by
      rw [← pow_add, Nat.add_sub_cancel' hk2]; simp [Config]
    rw [h5, hp, mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · refine le_trans ?_ (avgAbsCov_ge ψ _ _)
    have h3 := (F.card_neutral_freeRest_ge hj hex hr hF hn).2.trans (Nat.mul_le_mul_left 2 (h2 ψ hψ))
    have h4 : (((n - 2 * wordLen (F.size j)).choose ((n - 2 * wordLen (F.size j)) / 2) : ℕ) : ℝ) ≤
        2 * ((Nat.card {σ // 1 / 2 ≤ ‖cov (ψ σ) (opJAt n (a + 9) hx) (opJAt n x' hx')‖} : ℕ) : ℝ) := by
      exact_mod_cast h3
    have h5 : (Fintype.card (NeutralConfig n) : ℝ) ≤ 2 ^ (2 * wordLen (F.size j)) *
        ((n - 2 * wordLen (F.size j)).choose ((n - 2 * wordLen (F.size j)) / 2) : ℕ) := by
      rw [card_neutralConfig hn]; exact_mod_cast choose_half_le hn hk2
    have h6 : (0 : ℝ) < Fintype.card (NeutralConfig n) := by
      rw [card_neutralConfig hn]; exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
    rw [hp, inv_mul_eq_div (Fintype.card _ : ℝ), le_div_iff₀ h6, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < 2 ^ (2 * wordLen (F.size j)) by positivity]

end WordFamily

/-- Expectation of a nonnegative function that is almost surely at least `c` on an event of probability at least `p`. -/
theorem ofReal_mul_le_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    {g : Ω → ℝ} {c p : ℝ} (hc : 0 ≤ c) (hp : p ≤ P.real E) (hg : ∀ᵐ ω ∂P, ω ∈ E → c ≤ g ω) :
    ENNReal.ofReal (c * p) ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := by
  calc ENNReal.ofReal (c * p) ≤ ENNReal.ofReal c * P E := by
        rw [ENNReal.ofReal_mul hc]
        exact mul_le_mul_right (ENNReal.ofReal_le_of_le_toReal hp) _
    _ = ∫⁻ ω, E.indicator (fun _ => ENNReal.ofReal c) ω ∂P := (lintegral_indicator_const hE _).symm
    _ ≤ _ := lintegral_mono_ae (hg.mono fun ω h => by
        by_cases hω : ω ∈ E
        · rw [Set.indicator_of_mem hω]; exact ENNReal.ofReal_le_ofReal (h hω)
        · rw [Set.indicator_of_notMem hω]; exact zero_le)

/-- Lines 1464-1468, for every word family and every bound `0 ≤ w ≤ 1/4` on the fields (the paper takes
`w = qT/(4m)`): if every realization in the event has a resonant vector (lines 1426-1443) and the spectrum is almost surely simple,
the expected average is at least `2^{-2k-2} 2^{-6} w^{2m}`, for the full space and for the neutral sector. -/
theorem WordFamily.expected_avg_ge (F : WordFamily) {j n a r : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (hj : F.j₀ ≤ j)
    (hex : F.ex j ≤ F.size j) (hr : r ∈ F.dist j) (hF : a + (wordLen (F.size j) + r) ≤ n) {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 4)
    (hH : ∀ ω : Disorder n, (hamiltonian F.toW γ ω).IsHermitian)
    (hs : ∀ᵐ ω ∂disorderMeasure n, HasSimpleSpectrum (hamiltonian F.toW γ ω))
    (hres : ∀ ω ∈ twoWordEvent γ (F.size j) a r hF w, Resonant (opG (effField γ ω (F.size j) a (by omega)) (F.wordT γ ω j a (by omega))
      (effField γ ω (F.size j) (a + r) (by omega)) (F.wordT γ ω j (a + r) (by omega)) (F.bridgeU γ ω j a r hF)))
    (hx : a + 9 + 2 ≤ n) {x' : ℕ} (hx' : x' + 2 ≤ n) (he : x' = a + r + 9) :
    (∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian F.toW γ ω) (ψ ω)) →
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * wordLen (F.size j) + 2) * ((2 : ℝ)⁻¹ ^ 6 * w ^ (2 * F.size j))) ≤
        ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n (a + 9) hx)
          (opJAt n x' hx')) ∂disorderMeasure n) ∧
    (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ, (∀ ω, IsNeutralEigenbasis (hamiltonian F.toW γ ω) (ψ ω)) →
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * wordLen (F.size j) + 2) * ((2 : ℝ)⁻¹ ^ 6 * w ^ (2 * F.size j))) ≤
        ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n (a + 9) hx)
          (opJAt n x' hx')) ∂disorderMeasure n) := by
  have hkr : wordLen (F.size j) ≤ r := by have := F.dist_ge hj hr; omega
  have hp := (prob_twoWordEvent hγ hγ8 hkr hF hw0 hw).1
  have hm := measurableSet_twoWordEvent γ (F.size j) a r hF w
  refine ⟨fun ψ hψ => ?_, fun hn ψ hψ => ?_⟩
  · refine ofReal_mul_le_lintegral hm (by positivity) hp ?_
    filter_upwards [hs] with ω h1 h2
    exact (WordFamily.avg_resonant hj hex hr hF (hH ω) h1 (hres ω h2) hx hx' he).1 _ (hψ ω)
  · refine ofReal_mul_le_lintegral hm (by positivity) hp ?_
    filter_upwards [hs] with ω h1 h2
    exact (WordFamily.avg_resonant hj hex hr hF (hH ω) h1 (hres ω h2) hx hx' he).2 hn _ (hψ ω)

/-- Lines 285-287: at least `dim 𝓕_T ≥ 2^{N-1}` of the `2^n` vectors are resonant; this is a fraction of at least
`2^{-2k-1} = 2^{-8m-21} ≥ 2^{-21} r^{-8}` for `2^m ≤ r`. (The resonant vector on the event: lines 1426-1443.) -/
theorem WordFamily.fraction_resonant {F : WordFamily} {j n a r : ℕ} {γ : ℝ} {ω : Disorder n} (hj : F.j₀ ≤ j) (hex : F.ex j ≤ F.size j)
    (hr : r ∈ F.dist j) (hF : a + (wordLen (F.size j) + r) ≤ n) (hmr : 2 ^ F.size j ≤ r)
    (hH : (hamiltonian F.toW γ ω).IsHermitian) (hs : HasSimpleSpectrum (hamiltonian F.toW γ ω))
    (hres : Resonant (opG (effField γ ω (F.size j) a (by omega)) (F.wordT γ ω j a (by omega))
      (effField γ ω (F.size j) (a + r) (by omega)) (F.wordT γ ω j (a + r) (by omega)) (F.bridgeU γ ω j a r hF)))
    (hx : a + 9 + 2 ≤ n) {x' : ℕ} (hx' : x' + 2 ≤ n) (he : x' = a + r + 9)
    {ψ : Config n → Config n → ℂ} (hψ : IsEigenbasis (hamiltonian F.toW γ ω) ψ) :
    ((2 : ℝ) ^ 21 * (r : ℝ) ^ 8)⁻¹ * 2 ^ n ≤ (Nat.card {σ // 1 / 2 ≤ ‖cov (ψ σ)
      (opJAt n (a + 9) hx) (opJAt n x' hx')‖} : ℝ) := by
  have h1 := (card_resonant hj hr hF hH hs hres hx hx' he).1 ψ hψ
  have hk2 : 2 * wordLen (F.size j) ≤ n := by have := F.dist_ge hj hr; omega
  have h3 := (F.card_freeRest_ge hj hex hr hF).2.trans (Nat.mul_le_mul_left 2 h1)
  have h4 : (2 : ℝ) ^ (n - 2 * wordLen (F.size j)) ≤
        2 * ((Nat.card {σ // 1 / 2 ≤ ‖cov (ψ σ) (opJAt n (a + 9) hx) (opJAt n x' hx')‖} : ℕ) : ℝ) := by exact_mod_cast h3
  have h5 : (2 : ℝ) ^ n = 2 ^ (2 * wordLen (F.size j)) * 2 ^ (n - 2 * wordLen (F.size j)) := by
    rw [← pow_add, Nat.add_sub_cancel' hk2]
  have h6 : (2 : ℝ) ^ (2 * wordLen (F.size j)) ≤ 2 ^ 20 * (r : ℝ) ^ 8 := by
    have h7 : (2 : ℝ) ^ (F.size j) ≤ r := by exact_mod_cast hmr
    calc (2 : ℝ) ^ (2 * wordLen (F.size j)) = 2 ^ 20 * ((2 : ℝ) ^ (F.size j)) ^ 8 := by
          rw [← pow_mul, ← pow_add]; congr 1; unfold wordLen; ring
      _ ≤ _ := by gcongr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (Nat.two_pow_pos _).trans_le hmr
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity), h5]
  have h8 : (0 : ℝ) ≤ 2 ^ (n - 2 * wordLen (F.size j)) := by positivity
  have h9 := mul_le_mul h6 h4 h8 (by positivity)
  refine h9.trans (le_of_eq ?_)
  ring

end SpinCorrelations

end
