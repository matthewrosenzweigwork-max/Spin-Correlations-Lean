module

public import SpinCorrelations.Lib.Prob.SpectrumPair
public import SpinCorrelations.Lib.Matrix.LevelPair
public import SpinCorrelations.Lib.Rot.CovBasic
public import SpinCorrelations.Lib.Chain.OneWord
public import SpinCorrelations.Definitions

/-! # Eigenvectors that occur in every eigenbasis when the spectrum is simple -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Kronecker

variable {ι K R : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]

/-- Orthonormal eigenvectors of a self-adjoint matrix with simple spectrum have different eigenvalues. -/
theorem HasSimpleSpectrum.ne_of_orthonormal {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hs : HasSimpleSpectrum H)
    {φ ψ : ι → ℂ} {E E' : ℝ} (h1 : braket φ φ = 1) (h2 : braket ψ ψ = 1) (h3 : braket φ ψ = 0)
    (hφ : H *ᵥ φ = (E : ℂ) • φ) (hψ : H *ᵥ ψ = (E' : ℂ) • ψ) : E ≠ E' := by
  rintro rfl
  have h := Multiset.nodup_of_le (pair_le_roots_of_orthonormal hH h1 h2 h3 hφ hψ) hs
  simp at h

/-- For a simple spectrum two unit eigenvectors that are not orthogonal agree up to a phase (lines 1448-1449). -/
theorem HasSimpleSpectrum.eq_smul_of_braket_ne_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hs : HasSimpleSpectrum H)
    {ψ u : ι → ℂ} {E E' : ℝ} (h1 : braket ψ ψ = 1) (h2 : braket u u = 1) (hψ : H *ᵥ ψ = (E : ℂ) • ψ)
    (hu : H *ᵥ u = (E' : ℂ) • u) (h0 : braket ψ u ≠ 0) :
    u = braket ψ u • ψ ∧ star (braket ψ u) * braket ψ u = 1 := by
  set c := braket ψ u with hc
  have hEE : E = E' := by
    have h : braket ψ (H *ᵥ u) = (E : ℂ) * c := by
      have e : braket ψ (H *ᵥ u) = braket (H *ᵥ ψ) u := by
        unfold braket; rw [star_mulVec, hH.eq, dotProduct_mulVec]
      rw [e, hψ, braket_smul_left, Complex.star_def, Complex.conj_ofReal]
    rw [hu, braket_smul_right] at h
    exact_mod_cast (mul_right_cancel₀ h0 h).symm
  subst hEE
  set w := u - c • ψ with hw
  have hw1 : braket ψ w = 0 := by
    have : braket ψ w = braket ψ u - c * braket ψ ψ := by
      simp only [hw, braket, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [this, h1, mul_one, ← hc, sub_self]
  have hw2 : braket w w = 1 - star c * c := by
    have h3 : braket u ψ = star c := by rw [hc, star_braket]
    have : braket w w = braket u u - c * braket u ψ - star c * (braket ψ u - c * braket ψ ψ) := by
      simp only [hw, braket, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [this, h1, h2, h3, ← hc]; ring
  have hwE : H *ᵥ w = (E : ℂ) • w := by
    rw [hw, mulVec_sub, mulVec_smul, hu, hψ, smul_sub, smul_comm c]
  have hw0 : w = 0 := by
    by_contra hne
    have hsum : braket w w = ((∑ i, Complex.normSq (w i) : ℝ) : ℂ) := by
      unfold braket dotProduct
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    have hsum0 : 0 ≤ ∑ i, Complex.normSq (w i) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have hn : braket w w ≠ 0 := fun h => hne (funext fun i => by
      rw [hsum, Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _] at h
      exact Complex.normSq_eq_zero.1 (h i (Finset.mem_univ i)))
    set N : ℝ := 1 - ‖c‖ ^ 2 with hN
    have hNc : braket w w = (N : ℂ) := by
      rw [hw2, hN, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; ring
    have hNpos : 0 < N := by
      refine lt_of_le_of_ne ?_ fun h => hn (by rw [hNc, ← h]; simp)
      rw [hsum] at hNc
      rw [← Complex.ofReal_injective hNc]; exact hsum0
    set s : ℂ := (((√N)⁻¹ : ℝ) : ℂ) with hsdef
    refine hs.ne_of_orthonormal hH h1 (ψ := s • w) (E' := E) ?_ ?_ hψ ?_ rfl
    · rw [braket_smul_left, braket_smul_right, hNc, hsdef, Complex.star_def, Complex.conj_ofReal]
      norm_cast
      have := Real.mul_self_sqrt hNpos.le
      have h6 : √N ≠ 0 := (Real.sqrt_pos.2 hNpos).ne'
      field_simp
      nlinarith
    · rw [braket_smul_right, hw1, mul_zero]
    · rw [mulVec_smul, hwE, smul_comm]
  refine ⟨sub_eq_zero.1 hw0, ?_⟩
  have : braket w w = 0 := by rw [hw0]; simp [braket]
  rw [hw2] at this
  exact (sub_eq_zero.1 this).symm

/-- As many orthonormal vectors as the dimension, all supported on `p`: a unit vector supported on `p` is not orthogonal to all of them. -/
theorem exists_braket_ne_zero {p : ι → Prop} [DecidablePred p] (hcard : Fintype.card {i // p i} = Fintype.card K)
    {ψ : K → ι → ℂ} (ho : ∀ i j, braket (ψ i) (ψ j) = if i = j then 1 else 0) (hψ : ∀ k i, ¬p i → ψ k i = 0)
    {u : ι → ℂ} (hu : ∀ i, ¬p i → u i = 0) (h1 : braket u u = 1) : ∃ k, braket (ψ k) u ≠ 0 := by
  by_contra h
  push Not at h
  set V : Matrix {i // p i} K ℂ := fun x k => ψ k x with hV
  have hb : ∀ k (w : ι → ℂ), (∀ i, ¬p i → w i = 0) → (Vᴴ *ᵥ fun x : {i // p i} => w x) k = braket (ψ k) w := fun k w hw =>
    sum_subtype_of_support (p := p) (f := fun i => star (ψ k i) * w i) fun i hi => by rw [hw i hi, mul_zero]
  have hVV : Vᴴ * V = 1 := by
    ext i j
    have := hb i (ψ j) (hψ j)
    rw [ho] at this
    exact (show (Vᴴ * V) i j = _ from this).trans Matrix.one_apply.symm
  have hVV' : V * Vᴴ = 1 := (mul_eq_one_comm_of_card_eq _ _ _ hcard.symm).1 hVV
  have h2 : (fun x : {i // p i} => u x) = 0 := by
    have h3 : Vᴴ *ᵥ (fun x : {i // p i} => u x) = 0 := funext fun k => by rw [hb k u hu, h k]; rfl
    rw [← one_mulVec (fun x : {i // p i} => u x), ← hVV', ← mulVec_mulVec, h3, mulVec_zero]
  have h4 : u = 0 := funext fun i => by
    by_cases hi : p i
    · exact congrFun h2 ⟨i, hi⟩
    · exact hu i hi
  rw [h4] at h1
  simp [braket] at h1

/-- Let the spectrum of `H` be simple and let `ψ_k` be an eigenbasis of the part of `H` on the coordinates in `p`. An orthonormal
family of eigenvectors `u_ρ` supported on `p` consists, up to phases, of members of the basis; so if `|Cov_{u_ρ}(X,Y)| ≥ c` for
all `ρ`, the same holds for at least as many `ψ_k` (lines 1448-1449). -/
theorem card_le_of_simple {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hs : HasSimpleSpectrum H) {p : ι → Prop} [DecidablePred p]
    (hcard : Fintype.card {i // p i} = Fintype.card K) {ψ : K → ι → ℂ}
    (ho : ∀ i j, braket (ψ i) (ψ j) = if i = j then 1 else 0) (hE : ∀ k, ∃ E : ℝ, H *ᵥ ψ k = (E : ℂ) • ψ k)
    (hψ : ∀ k i, ¬p i → ψ k i = 0) {u : R → ι → ℂ} (huo : ∀ i j, braket (u i) (u j) = if i = j then 1 else 0)
    (huE : ∀ ρ, ∃ E : ℝ, H *ᵥ u ρ = (E : ℂ) • u ρ) (hu : ∀ ρ i, ¬p i → u ρ i = 0) {X Y : Matrix ι ι ℂ} {c : ℝ}
    (hc : ∀ ρ, c ≤ ‖cov (u ρ) X Y‖) : Fintype.card R ≤ Nat.card {k // c ≤ ‖cov (ψ k) X Y‖} := by
  have h1 : ∀ ρ, ∃ k, u ρ = braket (ψ k) (u ρ) • ψ k ∧ star (braket (ψ k) (u ρ)) * braket (ψ k) (u ρ) = 1 := fun ρ => by
    obtain ⟨k, hk⟩ := exists_braket_ne_zero hcard ho hψ (hu ρ) (by rw [huo]; simp)
    obtain ⟨E, hE⟩ := hE k
    obtain ⟨E', hE'⟩ := huE ρ
    exact ⟨k, hs.eq_smul_of_braket_ne_zero hH (by rw [ho]; simp) (by rw [huo]; simp) hE hE' hk⟩
  choose k hk hk1 using h1
  have hcov : ∀ ρ, c ≤ ‖cov (ψ (k ρ)) X Y‖ := fun ρ => by
    have := hc ρ
    rwa [hk ρ, cov_smul (hk1 ρ)] at this
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun ρ => (⟨k ρ, hcov ρ⟩ : {k // c ≤ ‖cov (ψ k) X Y‖})) fun ρ ρ' h => ?_
  have h' : k ρ = k ρ' := congrArg Subtype.val h
  by_contra hne
  have h0 := huo ρ ρ'
  rw [ite_eq_right hne, hk ρ, hk ρ', ← h', braket_smul_left, braket_smul_right, ho, ite_eq_left rfl, mul_one] at h0
  have ha : braket (ψ (k ρ)) (u ρ) ≠ 0 := fun h => by have := hk1 ρ; rw [h] at this; simp at this
  have hb : braket (ψ (k ρ)) (u ρ') ≠ 0 := fun h' => by
    have := hk1 ρ'
    rw [← ‹k ρ = k ρ'›, h'] at this; simp at this
  exact mul_ne_zero (star_ne_zero.2 ha) hb h0

variable {A : Type*} [Fintype A] [DecidableEq A]

omit [DecidableEq ι] in
/-- The covariance of `J(φ ⊗ χ)` for operators that act through the first factor is that of `φ` (line 1447: "the second factor
does not change it"). -/
theorem cov_isometry_tensorVec {J : Matrix ι (A × R) ℂ} (hJ : Jᴴ * J = 1) {X Y : Matrix ι ι ℂ} {X₀ Y₀ : Matrix A A ℂ}
    (hX : X * J = J * (X₀ ⊗ₖ 1)) (hY : Y * J = J * (Y₀ ⊗ₖ 1)) (φ : A → ℂ) {χ : R → ℂ} (hχ : braket χ χ = 1) :
    cov (J *ᵥ tensorVec φ χ) X Y = cov φ X₀ Y₀ := by
  have key : ∀ (Z : Matrix ι ι ℂ) (Z₀ : Matrix A A ℂ), Z * J = J * (Z₀ ⊗ₖ 1) →
      braket (J *ᵥ tensorVec φ χ) (Z *ᵥ (J *ᵥ tensorVec φ χ)) = braket φ (Z₀ *ᵥ φ) := fun Z Z₀ hZ => by
    rw [mulVec_mulVec, hZ, ← mulVec_mulVec, braket_isometry hJ, kronecker_mulVec_tensorVec, one_mulVec, braket_tensorVec,
      hχ, mul_one]
  have hXY : X * Y * J = J * ((X₀ * Y₀) ⊗ₖ 1) := by
    rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, hX, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  simp only [cov, key _ _ hX, key _ _ hY, key _ _ hXY]

/-- Lines 1445-1449, for free matrices. Let `J` be the isometry `|s⟩ ⊗ |ρ⟩ ↦ |f(s,ρ)⟩` with `HJ = J(G ⊗ 1 + 1 ⊗ H_r)`,
and `φ` a unit eigenvector of `G` with `|Cov_φ(X₀,Y₀)| ≥ c`. For an orthonormal eigenbasis `e_ρ` of `H_r` the vectors
`J(φ ⊗ e_ρ)` are `card R` orthonormal eigenvectors of `H` with the covariance of `φ`. If the spectrum of `H` is simple, they belong,
up to phases, to every eigenbasis `ψ`; so at least `card R` members of `ψ` have `|Cov(X,Y)| ≥ c`. The predicate `p` restricts to a
sector: `p = True` for the full space, `p σ ↔` the magnetization of `σ` is zero for the neutral sector. -/
theorem card_resonant_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hs : HasSimpleSpectrum H) {p : ι → Prop} [DecidablePred p]
    (hcard : Fintype.card {i // p i} = Fintype.card K) {ψ : K → ι → ℂ}
    (ho : ∀ i j, braket (ψ i) (ψ j) = if i = j then 1 else 0) (hE : ∀ k, ∃ E : ℝ, H *ᵥ ψ k = (E : ℂ) • ψ k)
    (hψ : ∀ k i, ¬p i → ψ k i = 0) {f : A × R → ι} (hf : Function.Injective f) (hfp : ∀ q, p (f q))
    {G : Matrix A A ℂ} {Hr : Matrix R R ℂ} (hHr : Hr.IsHermitian) (hint : H * inj f = inj f * (G ⊗ₖ 1 + 1 ⊗ₖ Hr))
    {φ : A → ℂ} (hφ1 : braket φ φ = 1) {E : ℝ} (hφ : G *ᵥ φ = (E : ℂ) • φ) {X Y : Matrix ι ι ℂ} {X₀ Y₀ : Matrix A A ℂ}
    (hX : X * inj f = inj f * (X₀ ⊗ₖ 1)) (hY : Y * inj f = inj f * (Y₀ ⊗ₖ 1)) {c : ℝ} (hc : c ≤ ‖cov φ X₀ Y₀‖) :
    Fintype.card R ≤ Nat.card {k // c ≤ ‖cov (ψ k) X Y‖} := by
  have hJ := inj_conjTranspose_mul hf
  have he : ∀ i j, braket ⇑(hHr.eigenvectorBasis i) ⇑(hHr.eigenvectorBasis j) = if i = j then 1 else 0 :=
    fun i j => braket_eigenvectorBasis hHr i j
  refine card_le_of_simple hH hs hcard ho hE hψ (u := fun ρ => inj f *ᵥ tensorVec φ ⇑(hHr.eigenvectorBasis ρ))
    (fun i j => ?_) (fun ρ => ⟨hHr.eigenvalues ρ + E, ?_⟩) (fun ρ i hi => ?_) fun ρ => ?_
  · rw [braket_isometry hJ, braket_tensorVec, hφ1, one_mul, he]
  · rw [mulVec_mulVec, hint, ← mulVec_mulVec, kronecker_sum_mulVec hφ (mulVec_eigenvectorBasis_ofReal hHr ρ), mulVec_smul]
    push_cast; rfl
  · refine Finset.sum_eq_zero fun q _ => ?_
    have : inj f i q = 0 := by
      have hne : i ≠ f q := fun h => hi (h ▸ hfp q)
      simp [inj, hne]
    exact mul_eq_zero_of_left this _
  · rw [cov_isometry_tensorVec hJ hX hY φ (by rw [he]; simp)]; exact hc

end SpinCorrelations

end
