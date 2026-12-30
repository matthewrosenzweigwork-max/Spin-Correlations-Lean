module

public import SpinCorrelations.Lib.Rot.DecayFamily
public import SpinCorrelations.Lib.Rot.Steps
public import SpinCorrelations.Lib.Matrix.ChainRotation
public import SpinCorrelations.Lib.Prob.JointBasis

/-! The statements of Section 3 for the rotations actually used: `U_I` is the rotation of lines 960-975 on every word interval (`wordRotation`), with
the amplitudes of an arbitrary word family, so for `mainW 0` and for `fastW 0`. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory RotationSystem
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} (F : WordFamily) {γ : ℝ}

/-- The rotations of Section 3 for one realization: `U_I = rotAt … (rotU v t_I)` on word intervals, `U_I = 1` on the others. -/
noncomputable abbrev WordFamily.rot (γ : ℝ) (ω : Disorder n) : RotationSystem n := F.rotation wordRotation γ ω

theorem WordFamily.rot_U (γ : ℝ) (ω : Disorder n) (I : Interval n) :
    (∀ h : I.IsWordLength, (F.rot γ ω).U I = rotAt n (I.wordSize h) I.first (I.first_add_wordSize_le h)
      (rotU (effField γ ω (I.wordSize h) I.first (I.first_add_wordSize_le h)) (F.coef γ ω I))) ∧
    (¬I.IsWordLength → (F.rot γ ω).U I = 1) :=
  ⟨fun h => chainRotation_U _ _ _ _ h, fun h => (F.rot γ ω).trivial I h⟩

/-- Lines 1009-1013, for the rotations of the chain: on disjoint intervals they commute; for distinct intersecting intervals
`(U_I - 1)(U_J - 1) = 0` in both orders; and the product over all intervals, taken in any order, is `U`. -/
theorem WordFamily.rot_commute (γ : ℝ) (ω : Disorder n) :
    (∀ I J : Interval n, Disjoint I.sites J.sites → Commute ((F.rot γ ω).U I) ((F.rot γ ω).U J)) ∧
      (∀ I J : Interval n, I ≠ J → ¬Disjoint I.sites J.sites →
        ((F.rot γ ω).U I - 1) * ((F.rot γ ω).U J - 1) = 0 ∧ ((F.rot γ ω).U J - 1) * ((F.rot γ ω).U I - 1) = 0) ∧
      ∀ l : List (Interval n), l.Nodup → (∀ I, I ∈ l) → (l.map (F.rot γ ω).U).prod = (F.rot γ ω).total := by
  classical
  refine ⟨fun I J _ => (F.rot γ ω).commute I J, fun I J h hd => ⟨(F.rot γ ω).overlap I J h hd,
    (F.rot γ ω).overlap J I h.symm fun h' => hd h'.symm⟩, fun l hl hm => ?_⟩
  have h1 : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun I => List.mem_toFinset.2 (hm I)
  have h2 := Finset.noncommProd_toFinset l (F.rot γ ω).U (fun I _ J _ _ => (F.rot γ ω).commute I J) hl
  rw [← h2, RotationSystem.total, RotationSystem.prodOn]
  congr 1

/-- Lines 1126-1127, for the rotations of the chain: `U_I|σ⟩ = |σ⟩` unless `I` is a word interval and `σ` has a word on `I`. -/
theorem WordFamily.rot_mulVec_ket (γ : ℝ) (ω : Disorder n) (I : Interval n) (σ : Config n)
    (h : ∀ hI : I.IsWordLength, ¬HasWord (I.wordSize hI) I.first (I.first_add_wordSize_le hI) σ) :
    (F.rot γ ω).U I *ᵥ ket σ = ket σ :=
  (F.rot γ ω).fix I σ fun ⟨hI, h'⟩ => h hI h'

/-- Lines 1125-1126, for every family without bridges: almost surely every unit eigenvector of `H_n` is a phase times some
`U|σ⟩`. The spectrum is almost surely simple (lines 705-717). -/
theorem WordFamily.ae_eigenvector_eq (hb : ∀ ℓ, F.bridgeWt ℓ = 0) (hγ : 0 ≤ γ) :
    ∀ᵐ ω : Disorder n ∂disorderMeasure n, ∀ v : Config n → ℂ, braket v v = 1 →
      (∃ E : ℝ, hamiltonian F.toW γ ω *ᵥ v = (E : ℂ) • v) →
        ∃ (σ : Config n) (c : ℂ), star c * c = 1 ∧ v = c • ((F.rot γ ω).total *ᵥ ket σ) :=
  F.ae_eigenvectorsRotated wordRotation hb hγ

/-- Lines 1077-1080, for the rotations of the chain: if `I` is good, `‖Δ_I‖ ≤ 2‖U_I - 1‖ ≤ 6 γ^{|I|/3}` (as maps on operators) in
both directions of the conjugation. -/
theorem WordFamily.rot_norm_delta_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (ω : Disorder n) {I : Interval n} (hI : ω ∉ badEvent γ I)
    (h : I.IsWordLength) (O : Op n) :
    (‖(F.rot γ ω).delta I O‖ ≤ 2 * ‖(F.rot γ ω).U I - 1‖ * ‖O‖ ∧
      ‖(F.rot γ ω).adj.delta I O‖ ≤ 2 * ‖(F.rot γ ω).U I - 1‖ * ‖O‖) ∧
      2 * ‖(F.rot γ ω).U I - 1‖ * ‖O‖ ≤ 6 * γ ^ ((I.len : ℝ) / 3) * ‖O‖ :=
  RotationSystem.norm_delta_le_rpow _ (F.rotation_near wordRotation hγ hγ8 ω I hI h) O

open Classical in
/-- Lines 1101-1112, for the rotations of the chain, with `𝓡` the union of the bad intervals: the weighted sum of the larger of the
two norms is at most `2‖O‖ ∏_{I ∈ 𝒢} (1 + 6γ^{|I|/6}) ≤ 2‖O‖ exp(12 ∑_{m ≥ 8} k_m γ^{k_m/6})`. -/
theorem WordFamily.rot_weighted_sum_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (ω : Disorder n) {S : Interval n} {O : Op n}
    (hO : SupportedIn S.sites O) :
    ∑ J : Interval n with S.sites ⊆ J.sites,
        γ ^ (-(1 / 6 * (uncovered (coveredSites (badEvent γ) ω) (J.sites \ S.sites) : ℝ))) *
          max ‖(F.rot γ ω).adj.part S (Finset.univ.filter fun I => ω ∈ badEvent γ I) O J‖
            ‖(F.rot γ ω).part S (Finset.univ.filter fun I => ω ∈ badEvent γ I) O J‖ ≤
        2 * ‖O‖ * ∏ I ∈ outerSet S (Finset.univ.filter fun I => ω ∈ badEvent γ I), (1 + goodFactor γ I) ∧
      2 * ‖O‖ * ∏ I ∈ outerSet S (Finset.univ.filter fun I => ω ∈ badEvent γ I), (1 + goodFactor γ I) ≤ 2 * ‖O‖ *
        Real.exp (12 * ∑' j : ℕ, (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6)) := by
  refine RotationSystem.weighted_sum_max_le _ hγ hγ8 hO (fun I hI x hx => ?_) fun I hI h => ?_
  · rw [coveredSites, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, I, (Finset.mem_filter.1 hI).2, hx⟩
  · exact F.rotation_near wordRotation hγ hγ8 ω I (fun h' => hI (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)) h

/-! ### Eigenvectors of a simple matrix in different bases -/

/-- If the spectrum is simple, a unit eigenvector in the span of an orthonormal family of eigenvectors indexed by the coordinates `p` has the
covariance of one of them. -/
theorem norm_cov_le_maxAbsCov {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hs : HasSimpleSpectrum H) {p : ι → Prop} [DecidablePred p] (hcard : Fintype.card {i // p i} = Fintype.card K)
    {ψ : K → ι → ℂ} (ho : ∀ i j, braket (ψ i) (ψ j) = if i = j then 1 else 0)
    (hE : ∀ k, ∃ E : ℝ, H *ᵥ ψ k = (E : ℂ) • ψ k) (hψ : ∀ k i, ¬p i → ψ k i = 0) {u : ι → ℂ} (h1 : braket u u = 1)
    (hu : ∃ E : ℝ, H *ᵥ u = (E : ℂ) • u) (hu0 : ∀ i, ¬p i → u i = 0) (A B : Matrix ι ι ℂ) :
    ‖cov u A B‖ ≤ maxAbsCov ψ A B := by
  obtain ⟨k, hk⟩ := exists_braket_ne_zero hcard ho hψ hu0 h1
  obtain ⟨E, hE'⟩ := hE k
  obtain ⟨E', hu'⟩ := hu
  obtain ⟨h2, h3⟩ := hs.eq_smul_of_braket_ne_zero hH (by simpa using ho k k) h1 hE' hu' hk
  rw [h2, cov_smul h3]
  exact le_ciSup (f := fun k => ‖cov (ψ k) A B‖) (Set.finite_range _).bddAbove k

/-- Lines 253-254, for every interaction with Hermitian Hamiltonian: almost surely, for all choices of the two bases, the neutral
maximum is at most the full maximum, because neutral eigenvectors are eigenvectors of `H_n`. -/
theorem ae_neutral_maxAbsCov_le {W : Interaction} (hH : ∀ ω : Disorder n, (hamiltonian W γ ω).IsHermitian) :
    ∀ᵐ ω ∂disorderMeasure n, ∀ (ψ : Config n → Config n → ℂ) (ψ₀ : NeutralConfig n → Config n → ℂ),
      IsEigenbasis (hamiltonian W γ ω) ψ → IsNeutralEigenbasis (hamiltonian W γ ω) ψ₀ →
        ∀ A B : Op n, maxAbsCov ψ₀ A B ≤ maxAbsCov ψ A B := by
  filter_upwards [ae_hasSimpleSpectrum_aux W γ n] with ω hs ψ ψ₀ hψ hψ₀ A B
  refine Real.iSup_le (fun i => ?_) (Real.iSup_nonneg fun _ => norm_nonneg _)
  exact norm_cov_le_maxAbsCov (hH ω) hs (p := fun _ => True) (Fintype.card_congr (Equiv.Set.univ _)) hψ.orthonormal hψ.eigenvector
    (fun _ _ h => absurd True.intro h) (hψ₀.unit i).1 (hψ₀.eigenvector i) (fun _ h => absurd True.intro h) A B

end SpinCorrelations
