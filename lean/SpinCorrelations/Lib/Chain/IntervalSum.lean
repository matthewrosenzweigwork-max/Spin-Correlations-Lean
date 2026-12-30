module

public import SpinCorrelations.Lib.Chain.Terms

/-!
# Sums over the intervals of one length; the energy of a configuration (lines 131-142, 662)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix

theorem Interval.ofStartLen_self {n : ℕ} (I : Interval n) :
    Interval.ofStartLen I.first I.len (by unfold Interval.len; omega) I.first_add_len_le = I := by
  obtain ⟨⟨f, hf⟩, ⟨l, hl⟩, hle⟩ := I
  have : f ≤ l := hle
  simp only [Interval.ofStartLen, Interval.len, Interval.mk.injEq, Fin.mk.injEq, true_and]
  omega

theorem Interval.len_ofStartLen {n a ℓ : ℕ} (hℓ : 0 < ℓ) (h : a + ℓ ≤ n) :
    (Interval.ofStartLen a ℓ hℓ h).len = ℓ := by
  simp only [Interval.ofStartLen, Interval.len]; omega

theorem Interval.eq_ofStartLen {n ℓ : ℕ} {I : Interval n} (hℓ : 0 < ℓ) (hI : I.len = ℓ) :
    I = Interval.ofStartLen I.first ℓ hℓ (hI ▸ I.first_add_len_le) := by
  subst hI; exact I.ofStartLen_self.symm

/-- A sum over intervals of length `ℓ` is a sum over the number of sites to the left. -/
theorem sum_interval_len {M : Type*} [AddCommMonoid M] {n ℓ : ℕ} (hℓ : 0 < ℓ) (g : Interval n → M) :
    ∑ I : Interval n with I.len = ℓ, g I =
      ∑ a ∈ Finset.range n, if h : a + ℓ ≤ n then g (Interval.ofStartLen a ℓ hℓ h) else 0 := by
  refine Finset.sum_of_injOn (fun I => (I.first : ℕ)) ?_ ?_ ?_ ?_
  · intro I hI J hJ hIJ
    have hI' := (Finset.mem_filter.1 (Finset.mem_coe.1 hI)).2
    have hJ' := (Finset.mem_filter.1 (Finset.mem_coe.1 hJ)).2
    rw [Interval.eq_ofStartLen hℓ hI', Interval.eq_ofStartLen hℓ hJ']
    simp only at hIJ
    simp only [hIJ]
  · intro I _
    exact Finset.mem_coe.2 (Finset.mem_range.2 I.first.2)
  · intro a _ ha
    split_ifs with h
    · refine absurd ⟨Interval.ofStartLen a ℓ hℓ h, ?_, rfl⟩ ha
      simp [Interval.len_ofStartLen]
    · rfl
  · intro I hI
    have hI' := (Finset.mem_filter.1 hI).2
    have h := I.first_add_len_le
    rw [dite_eq_left (by omega), ← Interval.eq_ofStartLen hℓ hI']

theorem placeAt_family_congr (W : ∀ ℓ, Op ℓ) {n a a' ℓ ℓ' : ℕ} (ha : a = a') (hℓ : ℓ = ℓ') (h : a + ℓ ≤ n)
    (h' : a' + ℓ' ≤ n) : placeAt n a h (W ℓ) = placeAt n a' h' (W ℓ') := by
  subst ha hℓ; rfl

theorem place_ofStartLen (W : ∀ ℓ, Op ℓ) {n a ℓ : ℕ} (hℓ : 0 < ℓ) (h : a + ℓ ≤ n) :
    (Interval.ofStartLen a ℓ hℓ h).place (W (Interval.ofStartLen a ℓ hℓ h).len) = placeAt n a h (W ℓ) :=
  placeAt_family_congr W rfl (Interval.len_ofStartLen hℓ h) _ _

/-- The spin at the site with value `x`, and zero outside the chain. -/
def spinN {n : ℕ} (σ : Config n) (x : ℕ) : ℝ := if h : x < n then (spin (σ ⟨x, h⟩) : ℝ) else 0

/-- `f_x`, and zero outside the chain. -/
noncomputable def siteFieldN {n : ℕ} (γ : ℝ) (ω : Disorder n) (x : ℕ) : ℝ :=
  if h : x + 1 ≤ n then siteField γ ω x h else 0

/-- `b_x`, and zero if the bond is not in the chain. -/
noncomputable def bondN {n : ℕ} (γ : ℝ) (ω : Disorder n) (x : ℕ) : ℝ :=
  if h : x + 2 ≤ n then bondCoupling γ ω x h else 0

/-- The energy `∑_x f_x σ_x + ∑_x b_x σ_x σ_{x+1}` of the field and Ising terms. -/
noncomputable def clEnergy {n : ℕ} (γ : ℝ) (ω : Disorder n) (σ : Config n) : ℝ :=
  ∑ x ∈ Finset.range n, (siteFieldN γ ω x * spinN σ x + bondN γ ω x * (spinN σ x * spinN σ (x + 1)))

/-- The field and Ising part of the Hamiltonian is diagonal, with the entries `clEnergy`. -/
theorem clOp_eq_diagonal (γ : ℝ) {n : ℕ} (ω : Disorder n) :
    clOp γ ω = diagonal fun σ => (clEnergy γ ω σ : ℂ) := by
  have h1 : ∀ I : Interval n, I.len ≠ 1 → I.len ≠ 2 →
      ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (clW I.len) = 0 := by
    intro I h1 h2
    have : clW I.len = 0 := by
      generalize I.len = ℓ at h1 h2
      match ℓ with
      | 0 => rfl
      | 1 => exact absurd rfl h1
      | 2 => exact absurd rfl h2
      | ℓ + 3 => rfl
    rw [this, Interval.place, placeAt_zero, smul_zero]
  have h2 : ∑ I : Interval n, ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (clW I.len) =
      ∑ I : Interval n with I.len = 1, ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (clW I.len) +
        ∑ I : Interval n with I.len = 2, ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (clW I.len) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : I.len = 1
    · simp [h]
    · by_cases h' : I.len = 2
      · simp [h']
      · rw [h1 I h h', ite_eq_right h, ite_eq_right h', add_zero]
  have h3 : ∑ x : Fin n, (field ω x : ℂ) • pauliZ x =
      ∑ x ∈ Finset.range n, if h : x < n then (field ω ⟨x, h⟩ : ℂ) • pauliZ ⟨x, h⟩ else 0 := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun x _ => by simp
  unfold clOp hamiltonian
  rw [h2, h3, sum_interval_len one_pos, sum_interval_len two_pos, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have h4 : ∀ x ∈ Finset.range n,
      ((if h : x < n then (field ω ⟨x, h⟩ : ℂ) • pauliZ ⟨x, h⟩ else 0) +
        ((if h : x + 1 ≤ n then ((γ ^ (Interval.ofStartLen x 1 one_pos h).len *
            amplitude ω (Interval.ofStartLen x 1 one_pos h) : ℝ) : ℂ) •
              (Interval.ofStartLen x 1 one_pos h).place (clW (Interval.ofStartLen x 1 one_pos h).len) else 0) +
          (if h : x + 2 ≤ n then ((γ ^ (Interval.ofStartLen x 2 two_pos h).len *
            amplitude ω (Interval.ofStartLen x 2 two_pos h) : ℝ) : ℂ) •
              (Interval.ofStartLen x 2 two_pos h).place (clW (Interval.ofStartLen x 2 two_pos h).len) else 0))) =
        diagonal fun σ : Config n =>
          ((siteFieldN γ ω x * spinN σ x + bondN γ ω x * (spinN σ x * spinN σ (x + 1)) : ℝ) : ℂ) := by
    intro x hx
    have hx := Finset.mem_range.1 hx
    have hx' : x + 1 ≤ n := hx
    rw [dite_eq_left hx, dite_eq_left hx', place_ofStartLen, Interval.len_ofStartLen]
    have e1 : placeAt n x hx' (clW 1) = pauliZ ⟨x, hx⟩ := by
      simp only [clW, pauliZ, placeAt_diagonal, window]; rfl
    rw [e1]
    by_cases h : x + 2 ≤ n
    · have e2 : placeAt n x h (clW 2) = diagonal fun σ : Config n =>
          ((spin (σ ⟨x, hx⟩) : ℤ) : ℂ) * ((spin (σ ⟨x + 1, h⟩) : ℤ) : ℂ) := by
        simp only [clW, pauliZ, diagonal_mul_diagonal, placeAt_diagonal, window]; rfl
      rw [dite_eq_left h, place_ofStartLen, Interval.len_ofStartLen, e2]
      ext σ τ
      by_cases hs : σ = τ
      · subst hs
        have h' : x + 1 < n := h
        simp [pauliZ, siteFieldN, bondN, siteField, bondCoupling, spinN, hx, hx', h, h']
        ring
      · simp [pauliZ, hs]
    · rw [dite_eq_right h]
      ext σ τ
      by_cases hs : σ = τ
      · subst hs
        simp [pauliZ, siteFieldN, bondN, siteField, spinN, hx, hx', h]
        ring
      · simp [pauliZ, hs]
  rw [Finset.sum_congr rfl h4]
  ext σ τ
  by_cases hs : σ = τ
  · subst hs; simp [Matrix.sum_apply, clEnergy]
  · simp [Matrix.sum_apply, hs]

end SpinCorrelations

end
