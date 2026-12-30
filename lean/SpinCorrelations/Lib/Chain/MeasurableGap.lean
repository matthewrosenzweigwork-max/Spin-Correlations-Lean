module

public import SpinCorrelations.Lib.Chain.EigenBasics
public import SpinCorrelations.Lib.Matrix.EigenProj
public import SpinCorrelations.Definitions
public import Mathlib.MeasureTheory.Order.Group.Lattice

/-! # Spectral quantities of a measurable family of matrices are measurable (lines 144-148, 253-264, 802-806) -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Ω → Matrix ι ι ℂ}

/-- The eigenvalues, labelled as in Mathlib, of a measurable family. -/
theorem measurable_eigenvalues (hA : Measurable A) (hH : ∀ ω, (A ω).IsHermitian) (i : ι) :
    Measurable fun ω => (hH ω).eigenvalues i := by
  unfold Matrix.IsHermitian.eigenvalues
  exact measurable_eigenvalues₀ hA hH _

theorem measurable_gap (hA : Measurable A) (hH : ∀ ω, (A ω).IsHermitian) : Measurable fun ω => gap (A ω) := by
  have h : (fun ω => gap (A ω)) =
      fun ω => ⨅ p : {p : ι × ι // p.1 ≠ p.2}, |(hH ω).eigenvalues p.1.1 - (hH ω).eigenvalues p.1.2| :=
    funext fun ω => gap_eq_iInf_aux (hH ω)
  rw [h]
  exact Measurable.iInf fun p =>
    ((measurable_eigenvalues hA hH p.1.1).sub (measurable_eigenvalues hA hH p.1.2)).abs

theorem hasCloseLevels_iff {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {δ : ℝ} :
    HasCloseLevels B δ ↔ ∃ i j, i ≠ j ∧ |hB.eigenvalues i - hB.eigenvalues j| < δ := by
  unfold HasCloseLevels
  simp only [hB.roots_charpoly_eq_eigenvalues, pair_le_map_univ_iff]
  constructor
  · rintro ⟨a, b, ⟨i, j, hij, rfl, rfl⟩, h⟩
    refine ⟨i, j, hij, ?_⟩
    simp only [Function.comp, RCLike.ofReal_eq_complex_ofReal] at h
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  · rintro ⟨i, j, hij, h⟩
    refine ⟨_, _, ⟨i, j, hij, rfl, rfl⟩, ?_⟩
    simp only [Function.comp, RCLike.ofReal_eq_complex_ofReal]
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem measurableSet_closeLevels (hA : Measurable A) (hH : ∀ ω, (A ω).IsHermitian) (δ : ℝ) :
    MeasurableSet {ω | HasCloseLevels (A ω) δ} := by
  have h : {ω | HasCloseLevels (A ω) δ} = ⋃ p : {p : ι × ι // p.1 ≠ p.2},
      {ω | |(hH ω).eigenvalues p.1.1 - (hH ω).eigenvalues p.1.2| < δ} := by
    ext ω
    rw [Set.mem_iUnion]
    refine (hasCloseLevels_iff (hH ω)).trans ⟨?_, ?_⟩
    · rintro ⟨i, j, hij, h⟩; exact ⟨⟨(i, j), hij⟩, h⟩
    · rintro ⟨⟨⟨i, j⟩, hij⟩, h⟩; exact ⟨i, j, hij, h⟩
  rw [h]
  exact MeasurableSet.iUnion fun p => measurableSet_lt
    ((measurable_eigenvalues hA hH p.1.1).sub (measurable_eigenvalues hA hH p.1.2)).abs measurable_const

/-- The least singular value of a measurable family. -/
theorem measurable_sMin (hA : Measurable A) : Measurable fun ω => sMin (A ω) := by
  unfold sMin
  have h1 : Measurable fun ω => (A ω)ᴴ * A ω := by
    refine measurable_matMul (Measurable.of_eval_matrix _ fun i j => ?_) hA
    simp only [conjTranspose_apply]
    exact Complex.continuous_conj.measurable.comp hA.eval_matrix
  exact Measurable.iInf fun i =>
    (measurable_eigenvalues h1 (fun ω => isHermitian_conjTranspose_mul_self (A ω)) i).sqrt

end SpinCorrelations

end
