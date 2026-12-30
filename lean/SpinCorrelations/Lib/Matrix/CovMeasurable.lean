module

public import SpinCorrelations.Lib.Matrix.EigenProj
public import SpinCorrelations.Lib.Matrix.LevelPair
public import SpinCorrelations.Definitions

/-! The maximum and the average of `|Cov_ψ(A,B)|` over an eigenbasis are a.e. measurable if the spectrum is almost surely simple: they depend only on
the eigenprojections. One lemma for the whole space and for the neutral sector. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory

section algebra
variable {ι : Type*} [Fintype ι]

theorem trace_ketbra_mul (φ ψ : ι → ℂ) (M : Matrix ι ι ℂ) : (ketbra φ ψ * M).trace = braket ψ (M *ᵥ φ) := by
  rw [ketbra, vecMulVec_mul, trace_vecMulVec, braket, dotProduct_comm, ← dotProduct_mulVec]

/-- The covariance as a function of the rank-one projection. -/
noncomputable def covProj (P A B : Matrix ι ι ℂ) : ℂ := (P * (A * B)).trace - (P * A).trace * (P * B).trace

theorem cov_eq_covProj (ψ : ι → ℂ) (A B : Matrix ι ι ℂ) : cov ψ A B = covProj (ketbra ψ ψ) A B := by
  simp only [cov, covProj, trace_ketbra_mul]

theorem measurable_covProj {Ω : Type*} [MeasurableSpace Ω] {P : Ω → Matrix ι ι ℂ} (hP : Measurable P) (A B : Matrix ι ι ℂ) :
    Measurable fun ω => covProj (P ω) A B :=
  (measurable_trace (measurable_matMul hP measurable_const)).sub
    ((measurable_trace (measurable_matMul hP measurable_const)).mul (measurable_trace (measurable_matMul hP measurable_const)))

theorem isStarProjection_ketbra {ψ : ι → ℂ} (h : braket ψ ψ = 1) : IsStarProjection (ketbra ψ ψ) :=
  ⟨by change _ * _ = _; rw [ketbra_mul_ketbra, h, one_smul], ketbra_conjTranspose ψ ψ⟩

theorem trace_ketbra_self (ψ : ι → ℂ) : (ketbra ψ ψ).trace = braket ψ ψ := by
  rw [ketbra, trace_vecMulVec, braket, dotProduct_comm]

open scoped ComplexOrder in
/-- `P ≥ |ψ⟩⟨ψ|` with equal traces gives equality. -/
theorem eq_ketbra_of_trace_eq_one {P : Matrix ι ι ℂ} (hP : IsStarProjection P) {ψ : ι → ℂ} (h1 : braket ψ ψ = 1) (h2 : P *ᵥ ψ = ψ)
    (h3 : P.trace = 1) : P = ketbra ψ ψ := by
  have hK := isStarProjection_ketbra h1
  have hPh : Pᴴ = P := hP.isSelfAdjoint
  have hKh : (ketbra ψ ψ)ᴴ = ketbra ψ ψ := ketbra_conjTranspose ψ ψ
  have h4 : P * ketbra ψ ψ = ketbra ψ ψ := by
    unfold ketbra; rw [mul_vecMulVec, h2]
  have h5 : ketbra ψ ψ * P = ketbra ψ ψ := by
    have := congrArg conjTranspose h4
    rwa [conjTranspose_mul, hPh, hKh] at this
  have h6 : (P - ketbra ψ ψ)ᴴ * (P - ketbra ψ ψ) = P - ketbra ψ ψ := by
    rw [conjTranspose_sub, hPh, hKh, sub_mul, mul_sub, mul_sub, h4, h5, hP.isIdempotentElem, hK.isIdempotentElem]; abel
  have h7 : ((P - ketbra ψ ψ)ᴴ * (P - ketbra ψ ψ)).trace = 0 := by
    rw [h6, trace_sub, h3, trace_ketbra_self, h1, sub_self]
  exact sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 h7)

open scoped ComplexOrder in
theorem trace_mul_nonneg {P Q : Matrix ι ι ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) : 0 ≤ (Q * P).trace := by
  have hPh : Pᴴ = P := hP.isSelfAdjoint
  have hQh : Qᴴ = Q := hQ.isSelfAdjoint
  have hPi : P * P = P := hP.isIdempotentElem
  have hQi : Q * Q = Q := hQ.isIdempotentElem
  have h : (Q * P).trace = ((Q * P)ᴴ * (Q * P)).trace := by
    rw [conjTranspose_mul, hPh, hQh, Matrix.mul_assoc, ← Matrix.mul_assoc Q Q P, hQi, Matrix.trace_mul_comm P, Matrix.mul_assoc, hPi]
  rw [h]
  exact (posSemidef_conjTranspose_mul_self _).trace_nonneg

end algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem HasSimpleSpectrum.injective_eigenvalues₀ {A : Matrix ι ι ℂ} (hs : HasSimpleSpectrum A) (hA : A.IsHermitian) :
    Function.Injective hA.eigenvalues₀ := by
  unfold HasSimpleSpectrum at hs
  rw [hA.roots_charpoly_eq_eigenvalues₀] at hs
  intro i j hij
  exact Multiset.inj_on_of_nodup_map hs i (Finset.mem_univ i) j (Finset.mem_univ j) (by simp only [Function.comp_apply, hij])

/-- For a simple spectrum the product formula gives the rank-one projections onto the unit eigenvectors. -/
theorem levelProj_eq_ketbra {A : Matrix ι ι ℂ} (hs : HasSimpleSpectrum A) (hA : A.IsHermitian) {ψ : ι → ℂ} (h1 : braket ψ ψ = 1)
    {k : Fin (Fintype.card ι)} (hψ : A *ᵥ ψ = ((hA.eigenvalues₀ k : ℝ) : ℂ) • ψ) : levelProj hA k = ketbra ψ ψ := by
  have hP := isSpectralProjection_levelProj hA k
  refine eq_ketbra_of_trace_eq_one (hP.isStarProjection hA) h1 ((hP _ _ hψ).1 rfl) ?_
  rw [trace_levelProj]
  have h : (Finset.univ.filter fun j => hA.eigenvalues₀ j = hA.eigenvalues₀ k).card = 1 :=
    Finset.card_eq_one.2 ⟨k, by ext j; simp [(hs.injective_eigenvalues₀ hA).eq_iff]⟩
  rw [h, Nat.cast_one]

theorem sum_levelProj {A : Matrix ι ι ℂ} (hs : HasSimpleSpectrum A) (hA : A.IsHermitian) : ∑ k, levelProj hA k = 1 := by
  refine ext_eigenvectorBasis hA fun i => ?_
  rw [Matrix.sum_mulVec, one_mulVec]
  obtain ⟨k, hk⟩ : ∃ k, hA.eigenvalues₀ k = hA.eigenvalues i := ⟨_, rfl⟩
  have h := fun j => isSpectralProjection_levelProj hA j _ _ (mulVec_eigenvectorBasis_ofReal hA i)
  rw [Finset.sum_eq_single k]
  · exact (h k).1 hk.symm
  · intro j _ hj
    exact (h j).2 fun e => hj (hs.injective_eigenvalues₀ hA (e.symm.trans hk.symm))
  · exact fun h => (h (Finset.mem_univ _)).elim

open scoped ComplexOrder in
/-- The eigenprojections of a family `ψ` of orthonormal eigenvectors that spans the range of a projection `Q` (`card κ = tr Q`, `Q ψ_i = ψ_i`) are,
once each, the projections `P_k` of the ordered levels with `tr(Q P_k) ≠ 0`. -/
theorem exists_level_embedding {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} (hs : HasSimpleSpectrum A) (hA : A.IsHermitian)
    {Q : Matrix ι ι ℂ} (hQ : IsStarProjection Q) (hQt : Q.trace = Fintype.card κ) {ψ : κ → ι → ℂ}
    (ho : ∀ i j, braket (ψ i) (ψ j) = if i = j then 1 else 0)
    (he : ∀ i, ∃ E : ℝ, A *ᵥ ψ i = (E : ℂ) • ψ i) (hQψ : ∀ i, Q *ᵥ ψ i = ψ i) :
    ∃ τ : κ ↪ Fin (Fintype.card ι), (∀ i, levelProj hA (τ i) = ketbra (ψ i) (ψ i)) ∧
      ∀ k, (Q * levelProj hA k).trace ≠ 0 ↔ k ∈ Finset.univ.map τ := by
  have h1 : ∀ i, braket (ψ i) (ψ i) = 1 := fun i => (ho i i).trans (by simp)
  have h0 : ∀ i, ψ i ≠ 0 := fun i h => by have := h1 i; rw [h] at this; simp [braket] at this
  have h2 : ∀ i, ∃ k, levelProj hA k = ketbra (ψ i) (ψ i) := fun i => by
    obtain ⟨E, hE⟩ := he i
    obtain ⟨k, rfl⟩ := exists_eigenvalues₀_eq hA (h0 i) hE
    exact ⟨k, levelProj_eq_ketbra hs hA (h1 i) hE⟩
  choose τ hτ using h2
  have hinj : Function.Injective τ := fun i j hij => by
    by_contra hne
    have h3 : ketbra (ψ i) (ψ i) *ᵥ ψ i = ketbra (ψ j) (ψ j) *ᵥ ψ i := by rw [← hτ, ← hτ, hij]
    rw [ketbra_mulVec, ketbra_mulVec, h1, ho j i, ite_eq_right (Ne.symm hne), one_smul, zero_smul] at h3
    exact h0 i h3
  have h4 : ∀ i, (Q * levelProj hA (τ i)).trace = 1 := fun i => by
    rw [hτ, Matrix.trace_mul_comm, trace_ketbra_mul, hQψ, h1]
  refine ⟨⟨τ, hinj⟩, hτ, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · by_contra hnot
    refine hk ?_
    have h5 : ∑ k ∈ (Finset.univ.map ⟨τ, hinj⟩)ᶜ, (Q * levelProj hA k).trace = 0 := by
      have h6 := Finset.sum_add_sum_compl (Finset.univ.map ⟨τ, hinj⟩) fun k => (Q * levelProj hA k).trace
      have h7 : ∑ k, (Q * levelProj hA k).trace = Fintype.card κ := by
        rw [← Matrix.trace_sum, ← Finset.mul_sum, sum_levelProj hs hA, Matrix.mul_one, hQt]
      rw [h7, Finset.sum_map] at h6
      simp only [Function.Embedding.coeFn_mk, h4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h6
      exact add_eq_left.1 h6
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => trace_mul_nonneg ((isSpectralProjection_levelProj hA k).isStarProjection hA) hQ).1 h5 k
      (Finset.mem_compl.2 hnot)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hk
    change (Q * levelProj hA (τ i)).trace ≠ 0
    rw [h4]; exact one_ne_zero

open Classical in
/-- `|Cov|` in the `k`-th ordered level if this level belongs to the range of `Q`, and `0` otherwise. -/
noncomputable def levelCov {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (Q X Y : Matrix ι ι ℂ) (k : Fin (Fintype.card ι)) : ℝ :=
  if (Q * levelProj hA k).trace ≠ 0 then ‖covProj (levelProj hA k) X Y‖ else 0

theorem levelCov_nonneg {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (Q X Y : Matrix ι ι ℂ) (k : Fin (Fintype.card ι)) : 0 ≤ levelCov hA Q X Y k := by
  unfold levelCov; split_ifs <;> simp

theorem measurable_levelCov {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Matrix ι ι ℂ} (hA : Measurable A) (hH : ∀ ω, (A ω).IsHermitian)
    (Q X Y : Matrix ι ι ℂ) (k : Fin (Fintype.card ι)) : Measurable fun ω => levelCov (hH ω) Q X Y k := by
  classical
  unfold levelCov
  have h := measurable_levelProj hA hH k
  exact Measurable.ite ((measurable_trace (measurable_matMul measurable_const h)) (measurableSet_singleton 0).compl)
    (measurable_covProj h X Y).norm measurable_const

theorem max_avg_eq_levelCov {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} (hs : HasSimpleSpectrum A) (hA : A.IsHermitian)
    {Q : Matrix ι ι ℂ} (hQ : IsStarProjection Q) (hQt : Q.trace = Fintype.card κ) {ψ : κ → ι → ℂ}
    (ho : ∀ i j, braket (ψ i) (ψ j) = if i = j then 1 else 0)
    (he : ∀ i, ∃ E : ℝ, A *ᵥ ψ i = (E : ℂ) • ψ i) (hQψ : ∀ i, Q *ᵥ ψ i = ψ i) (X Y : Matrix ι ι ℂ) :
    maxAbsCov ψ X Y = ⨆ k, levelCov hA Q X Y k ∧ avgAbsCov ψ X Y = (Fintype.card κ : ℝ)⁻¹ * ∑ k, levelCov hA Q X Y k := by
  obtain ⟨τ, h1, h2⟩ := exists_level_embedding hs hA hQ hQt ho he hQψ
  have h3 : ∀ i, levelCov hA Q X Y (τ i) = ‖cov (ψ i) X Y‖ := fun i => by
    rw [levelCov, ite_eq_left ((h2 _).2 (Finset.mem_map_of_mem τ (Finset.mem_univ i))), h1, cov_eq_covProj]
  have h4 : ∀ k, k ∉ Finset.univ.map τ → levelCov hA Q X Y k = 0 := fun k hk => by
    rw [levelCov, ite_eq_right (fun h => hk ((h2 k).1 h))]
  constructor
  · unfold maxAbsCov
    refine le_antisymm (Real.iSup_le (fun i => ?_) (Real.iSup_nonneg fun k => levelCov_nonneg hA Q X Y k))
      (Real.iSup_le (fun k => ?_) (Real.iSup_nonneg fun i => norm_nonneg _))
    · rw [← h3 i]; exact le_ciSup (f := fun k => levelCov hA Q X Y k) (Set.finite_range _).bddAbove (τ i)
    · by_cases hk : k ∈ Finset.univ.map τ
      · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hk
        rw [h3 i]; exact le_ciSup (f := fun i => ‖cov (ψ i) X Y‖) (Set.finite_range _).bddAbove i
      · rw [h4 k hk]; exact Real.iSup_nonneg fun i => norm_nonneg _
  · unfold avgAbsCov
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map τ)) fun k _ hk => h4 k hk, Finset.sum_map]
    simp only [h3]

/-- For a measurable Hermitian family with almost surely simple spectrum, and any (not necessarily measurable) choice of orthonormal eigenvectors
spanning the range of a fixed projection `Q`, the maximum and the average of `|Cov(X,Y)|` are a.e. measurable. -/
theorem aemeasurable_max_avg {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {H : Ω → Matrix ι ι ℂ}
    (hm : Measurable H) (hH : ∀ ω, (H ω).IsHermitian) (hs : ∀ᵐ ω ∂μ, HasSimpleSpectrum (H ω)) {Q : Matrix ι ι ℂ} (hQ : IsStarProjection Q)
    (hQt : Q.trace = Fintype.card κ) {ψ : Ω → κ → ι → ℂ} (ho : ∀ ω i j, braket (ψ ω i) (ψ ω j) = if i = j then 1 else 0)
    (he : ∀ ω i, ∃ E : ℝ, H ω *ᵥ ψ ω i = (E : ℂ) • ψ ω i) (hQψ : ∀ ω i, Q *ᵥ ψ ω i = ψ ω i) (X Y : Matrix ι ι ℂ) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) X Y) μ ∧ AEMeasurable (fun ω => avgAbsCov (ψ ω) X Y) μ := by
  have h := measurable_levelCov hm hH Q X Y
  constructor
  · refine ⟨fun ω => ⨆ k, levelCov (hH ω) Q X Y k, Measurable.iSup h, ?_⟩
    filter_upwards [hs] with ω hω
    exact (max_avg_eq_levelCov hω (hH ω) hQ hQt (ho ω) (he ω) (hQψ ω) X Y).1
  · refine ⟨fun ω => (Fintype.card κ : ℝ)⁻¹ * ∑ k, levelCov (hH ω) Q X Y k, (Finset.measurable_fun_sum _ fun k _ => h k).const_mul _, ?_⟩
    filter_upwards [hs] with ω hω
    exact (max_avg_eq_levelCov hω (hH ω) hQ hQt (ho ω) (he ω) (hQψ ω) X Y).2

/-- Not in the paper, whole space: for every choice of orthonormal eigenbases of a measurable Hermitian family `H` with almost surely simple
spectrum, the maximum and the average of `|Cov_ψ(X,Y)|` over the basis are a.e. measurable. -/
theorem aemeasurable_cov_eigenbasis {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {H : Ω → Matrix ι ι ℂ}
    (hm : Measurable H) (hH : ∀ ω, (H ω).IsHermitian) (hs : ∀ᵐ ω ∂μ, HasSimpleSpectrum (H ω)) {ψ : Ω → ι → ι → ℂ}
    (hψ : ∀ ω, IsEigenbasis (H ω) (ψ ω)) (X Y : Matrix ι ι ℂ) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) X Y) μ ∧ AEMeasurable (fun ω => avgAbsCov (ψ ω) X Y) μ :=
  aemeasurable_max_avg hm hH hs (Q := 1) (IsStarProjection.one _) Matrix.trace_one (fun ω => (hψ ω).orthonormal) (fun ω => (hψ ω).eigenvector)
    (fun _ _ => one_mulVec _) X Y

/-- Not in the paper, neutral sector: the same for every choice of neutral eigenbases. -/
theorem aemeasurable_cov_neutralEigenbasis {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {H : Ω → Op n}
    (hm : Measurable H) (hH : ∀ ω, (H ω).IsHermitian) (hs : ∀ᵐ ω ∂μ, HasSimpleSpectrum (H ω)) {ψ : Ω → NeutralConfig n → Config n → ℂ}
    (hψ : ∀ ω, IsNeutralEigenbasis (H ω) (ψ ω)) (X Y : Op n) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) X Y) μ ∧ AEMeasurable (fun ω => avgAbsCov (ψ ω) X Y) μ := by
  have hd : ∀ σ : Config n, (if magnetization σ = 0 then (1 : ℂ) else 0) * (if magnetization σ = 0 then 1 else 0) =
      if magnetization σ = 0 then 1 else 0 := fun σ => by split_ifs <;> simp
  refine aemeasurable_max_avg hm hH hs (Q := diagonal fun σ => if magnetization σ = 0 then 1 else 0) ⟨?_, ?_⟩ ?_
    (fun ω => (hψ ω).orthonormal) (fun ω => (hψ ω).eigenvector) (fun ω i => ?_) X Y
  · change _ * _ = _
    rw [diagonal_mul_diagonal]; exact congrArg _ (funext hd)
  · change (_)ᴴ = _
    rw [diagonal_conjTranspose]; congr 1; funext σ; simp only [Pi.star_apply]; split_ifs <;> simp
  · rw [trace_diagonal, Finset.sum_boole, Fintype.card_subtype]
  · funext σ
    rw [mulVec_diagonal]
    split_ifs with h
    · rw [one_mul]
    · rw [zero_mul, (hψ ω).neutral i σ h]

end SpinCorrelations

end
