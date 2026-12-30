module

public import SpinCorrelations.Lib.Prob.SpectrumPair
public import SpinCorrelations.Lib.Chain.Magnet
public import SpinCorrelations.Definitions

/-!
# The gap as a minimum; eigenbases in the full space and in the neutral sector (lines 144-145, 209-210, 219-220)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- Two members of a multiset `f(univ)` are the values at two different indices. -/
theorem pair_le_map_univ_iff {β : Type*} {f : ι → β} {a b : β} :
    ({a, b} : Multiset β) ≤ Finset.univ.val.map f ↔ ∃ i j, i ≠ j ∧ f i = a ∧ f j = b := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le h (Multiset.mem_cons_self a {b}))
    have h1 : Finset.univ.val.map f = f i ::ₘ (Finset.univ.erase i).val.map f := by
      rw [← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase hi]
    rw [h1, Multiset.insert_eq_cons, Multiset.cons_le_cons_iff, Multiset.singleton_le] at h
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 h
    exact ⟨i, j, (Finset.ne_of_mem_erase (Finset.mem_val ▸ hj)).symm, rfl, rfl⟩
  · rintro ⟨i, j, hij, rfl, rfl⟩
    have h6 : ({i, j} : Finset ι).val ≤ Finset.univ.val := Finset.val_le_iff.2 (Finset.subset_univ _)
    have h7 := Multiset.map_le_map (f := f) h6
    rw [Finset.insert_val_of_notMem (by simpa using hij), Multiset.map_cons, Finset.singleton_val,
      Multiset.map_singleton] at h7
    exact h7

theorem gap_eq_iInf_aux (hA : A.IsHermitian) :
    gap A = ⨅ p : {p : ι × ι // p.1 ≠ p.2}, |hA.eigenvalues p.1.1 - hA.eigenvalues p.1.2| := by
  unfold gap iInf
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_range, hA.roots_charpoly_eq_eigenvalues, pair_le_map_univ_iff]
  constructor
  · rintro ⟨a, b, ⟨i, j, hij, rfl, rfl⟩, rfl⟩
    refine ⟨⟨(i, j), hij⟩, ?_⟩
    simp only [Function.comp, RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  · rintro ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    refine ⟨_, _, ⟨i, j, hij, rfl, rfl⟩, ?_⟩
    simp only [Function.comp, RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem exists_isEigenbasis_aux (hA : A.IsHermitian) : ∃ ψ, IsEigenbasis A ψ :=
  ⟨fun i => ⇑(hA.eigenvectorBasis i), fun i j => braket_eigenvectorBasis hA i j,
    fun i => ⟨hA.eigenvalues i, mulVec_eigenvectorBasis_ofReal hA i⟩⟩

end

/-- A vector on the neutral configurations, extended by zero. -/
def extendNeutral {n : ℕ} (u : NeutralConfig n → ℂ) : Config n → ℂ :=
  fun σ => if h : magnetization σ = 0 then u ⟨σ, h⟩ else 0

theorem extendNeutral_coe {n : ℕ} (u : NeutralConfig n → ℂ) (σ : NeutralConfig n) : extendNeutral u σ = u σ :=
  dite_eq_left σ.2

theorem extendNeutral_of_ne {n : ℕ} (u : NeutralConfig n → ℂ) {σ : Config n} (h : magnetization σ ≠ 0) :
    extendNeutral u σ = 0 := dite_eq_right h

theorem braket_extendNeutral {n : ℕ} (u v : NeutralConfig n → ℂ) :
    braket (extendNeutral u) (extendNeutral v) = braket u v := by
  unfold braket dotProduct
  rw [← sum_subtype_of_support (p := fun σ : Config n => magnetization σ = 0) fun σ hσ => by
    rw [extendNeutral_of_ne v hσ, mul_zero]]
  exact Finset.sum_congr rfl fun σ _ => by simp only [Pi.star_apply, extendNeutral_coe]

/-- An operator that preserves the magnetization acts on neutral vectors by its neutral block. -/
theorem mulVec_extendNeutral {n : ℕ} {A : Op n} (hM : PreservesMagnetization A) (u : NeutralConfig n → ℂ) :
    A *ᵥ extendNeutral u = extendNeutral (neutralPart A *ᵥ u) := by
  funext σ
  have h1 : (A *ᵥ extendNeutral u) σ = ∑ τ : NeutralConfig n, A σ τ * u τ := by
    unfold mulVec dotProduct
    rw [← sum_subtype_of_support (p := fun σ : Config n => magnetization σ = 0) fun σ hσ => by
      rw [extendNeutral_of_ne u hσ, mul_zero]]
    exact Finset.sum_congr rfl fun τ _ => by rw [extendNeutral_coe]
  rw [h1]
  by_cases h : magnetization σ = 0
  · rw [extendNeutral, dite_eq_left h]; rfl
  · rw [extendNeutral_of_ne _ h]
    refine Finset.sum_eq_zero fun τ _ => ?_
    have : A σ τ = 0 := by
      by_contra hc
      exact h ((preservesMagnetization_iff.1 hM _ _ hc).trans τ.2)
    rw [this, zero_mul]

theorem exists_isNeutralEigenbasis_aux {n : ℕ} {A : Op n} (hA : A.IsHermitian) (hM : PreservesMagnetization A) :
    ∃ ψ, IsNeutralEigenbasis A ψ := by
  have hB : (neutralPart A).IsHermitian := hA.submatrix _
  refine ⟨fun i => extendNeutral ⇑(hB.eigenvectorBasis i), fun i j => ?_, fun i => ⟨hB.eigenvalues i, ?_⟩,
    fun i σ hσ => extendNeutral_of_ne _ hσ⟩
  · rw [braket_extendNeutral]; exact braket_eigenvectorBasis hB i j
  · rw [mulVec_extendNeutral hM, mulVec_eigenvectorBasis_ofReal]
    funext σ
    by_cases h : magnetization σ = 0
    · simp [extendNeutral, h]
    · simp [extendNeutral, h]

end SpinCorrelations

end
