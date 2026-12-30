module

public import SpinCorrelations.Lib.Chain.IntervalSum
public import SpinCorrelations.Lib.Prob.DiagonalChain
public import SpinCorrelations.Lib.Rot.Count
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Probability.IdentDistrib
public import SpinCorrelations.Definitions

/-! # The restriction of the Hamiltonian to a subinterval (lines 152-155) -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix

theorem placeAt_pauliZ {n a ℓ : ℕ} (h : a + ℓ ≤ n) (x : Fin ℓ) :
    placeAt n a h (pauliZ x) = pauliZ ⟨a + x, by omega⟩ := by
  rw [pauliZ, placeAt_diagonal]; rfl

theorem Interval.len_shift {n : ℕ} (J : Interval n) (I : Interval J.len) : (J.shift I).len = I.len := by
  have : (I.first : ℕ) ≤ I.last := I.le
  simp only [Interval.shift, Interval.len]
  omega

theorem place_hamiltonianOn_aux (W : Interaction) (γ : ℝ) {n : ℕ} (J : Interval n) (ω : Disorder n) :
    J.place (hamiltonianOn W γ J ω) =
      ∑ x ∈ J.sites, (field ω x : ℂ) • pauliZ x +
        ∑ I : Interval n with I.sites ⊆ J.sites,
          ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (W I.len) := by
  have hJ := J.first_add_len_le
  have hlast := J.last_eq
  unfold hamiltonianOn hamiltonian Interval.place
  rw [placeAt_add, placeAt_sum, placeAt_sum]
  congr 1
  · refine Finset.sum_bij (fun x _ => (⟨J.first + x, by omega⟩ : Fin n)) (fun x _ => ?_) (fun x _ y _ hxy => ?_)
      (fun x hx => ?_) fun x _ => ?_
    · rw [Interval.mem_sites]; simp only; omega
    · have := congrArg Fin.val hxy
      exact Fin.ext (by simp only at this; omega)
    · rw [Interval.mem_sites] at hx
      exact ⟨⟨x - J.first, by omega⟩, Finset.mem_univ _, Fin.ext (by simp only; omega)⟩
    · rw [placeAt_smul, placeAt_pauliZ]; rfl
  · refine Finset.sum_bij (fun I _ => J.shift I) (fun I _ => ?_) (fun I _ I' _ h => ?_) (fun I hI => ?_) fun I _ => ?_
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Interval.sites_subset.2 ?_⟩
      have h1 : (I.first : ℕ) ≤ I.last := I.le
      have h2 := I.last.2
      simp only [Interval.shift]
      omega
    · have h1 := congrArg (fun K : Interval n => (K.first : ℕ)) h
      have h2 := congrArg Interval.len h
      rw [Interval.len_shift, Interval.len_shift] at h2
      exact Interval.ext_first_len (by simp only [Interval.shift] at h1; omega) h2
    · have h1 := Interval.sites_subset.1 (Finset.mem_filter.1 hI).2
      have h2 : (I.first : ℕ) ≤ I.last := I.le
      refine ⟨⟨⟨I.first - J.first, by omega⟩, ⟨I.last - J.first, by omega⟩, ?_⟩, Finset.mem_univ _, ?_⟩
      · simp only [Fin.mk_le_mk]; omega
      · refine Interval.ext_first_len ?_ ?_
        · simp only [Interval.shift]; omega
        · simp only [Interval.shift, Interval.len]; omega
    · rw [placeAt_smul, placeAt_placeAt]
      refine congrArg₂ (fun (c : ℂ) (A : Op n) => c • A) ?_
        (placeAt_family_congr W rfl (Interval.len_shift J I).symm _ _)
      rw [Interval.len_shift]
      rfl

theorem measurable_hamiltonian_aux (W : Interaction) (γ : ℝ) (n : ℕ) :
    Measurable fun ω : Disorder n => hamiltonian W γ ω :=
  Measurable.of_eval_matrix _ fun σ τ => measurable_hamiltonian_apply W γ σ τ

theorem map_hamiltonianOn_aux (W : Interaction) (γ : ℝ) {n : ℕ} (J : Interval n) :
    (disorderMeasure n).map (hamiltonianOn W γ J) = (disorderMeasure J.len).map (hamiltonian W γ) := by
  have h := measurePreserving_restrictDisorder J
  rw [← h.map_eq, Measure.map_map (measurable_hamiltonian_aux W γ J.len) h.measurable]
  rfl

theorem measurable_hamiltonianOn (W : Interaction) (γ : ℝ) {n : ℕ} (J : Interval n) :
    Measurable (hamiltonianOn W γ J) :=
  (measurable_hamiltonian_aux W γ J.len).comp (measurePreserving_restrictDisorder J).measurable

/-- The coefficients of the characteristic polynomial are measurable functions of the matrix. -/
theorem measurable_charpoly_coeff (k : ℕ) :
    Measurable fun (A : Op k) (i : ℕ) => A.charpoly.coeff i := by
  refine measurable_pi_iff.2 fun i => Continuous.measurable ?_
  have h : (fun A : Op k => A.charpoly.coeff i) =
      fun A : Op k => MvPolynomial.eval (fun p : Config k × Config k => A p.1 p.2)
        ((Matrix.charpoly.univ ℂ (Config k)).coeff i) := by
    funext A
    exact (Matrix.charpoly.univ_coeff_eval₂Hom (Config k) (RingHom.id ℂ) (fun p : Config k × Config k => A p.1 p.2) i).symm
  rw [h]
  exact (MvPolynomial.continuous_eval _).comp (by fun_prop)

theorem identDistrib_spectrum_aux (W : Interaction) (γ : ℝ) {n n' : ℕ} (J : Interval n) (J' : Interval n')
    (h : J.len = J'.len) :
    ProbabilityTheory.IdentDistrib
      (fun ω (i : ℕ) => (hamiltonianOn W γ J ω).charpoly.coeff i)
      (fun ω (i : ℕ) => (hamiltonianOn W γ J' ω).charpoly.coeff i)
      (disorderMeasure n) (disorderMeasure n') := by
  have h1 : ∀ {n : ℕ} (J : Interval n), (disorderMeasure n).map
      (fun ω (i : ℕ) => (hamiltonianOn W γ J ω).charpoly.coeff i) =
        (disorderMeasure J.len).map fun ω (i : ℕ) => (hamiltonian W γ ω).charpoly.coeff i := by
    intro n J
    have e := congrArg (Measure.map fun (A : Op J.len) (i : ℕ) => A.charpoly.coeff i) (map_hamiltonianOn_aux W γ J)
    rwa [Measure.map_map (measurable_charpoly_coeff _) (measurable_hamiltonianOn W γ J),
      Measure.map_map (measurable_charpoly_coeff _) (measurable_hamiltonian_aux W γ _)] at e
  refine ⟨((measurable_charpoly_coeff _).comp (measurable_hamiltonianOn W γ J)).aemeasurable,
    ((measurable_charpoly_coeff _).comp (measurable_hamiltonianOn W γ J')).aemeasurable, ?_⟩
  rw [h1 J, h1 J', h]

/-- A property of the matrix is for the restriction to `J` at most as probable as for the chain of `|J|` sites; the event need not be
measurable. -/
theorem prob_hamiltonianOn_le (W : Interaction) (γ : ℝ) {n : ℕ} (J : Interval n) (S : Set (Op J.len)) :
    (disorderMeasure n).real {ω | hamiltonianOn W γ J ω ∈ S} ≤
      (disorderMeasure J.len).real {ω | hamiltonian W γ ω ∈ S} := by
  have h := measurePreserving_restrictDisorder J
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have h1 := Measure.le_map_apply (μ := disorderMeasure n) h.measurable.aemeasurable
    {ω : Disorder J.len | hamiltonian W γ ω ∈ S}
  rw [h.map_eq] at h1
  exact h1

/-- The clause on subintervals in full limited level attraction follows from the bound for the whole chain (lines 152-155). -/
theorem lla_iff_aux (W : Interaction) (γ : ℝ) :
    LLA W γ ↔ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian W γ ω) < ε} ≤ C₀ ^ n * ε ^ ν := by
  constructor
  · rintro ⟨C₀, ν, hν, h, -⟩
    exact ⟨C₀, ν, hν, h⟩
  · rintro ⟨C₀, ν, hν, h⟩
    exact ⟨C₀, ν, hν, h, fun n J ε hε =>
      (prob_hamiltonianOn_le W γ J {A | gap A < ε}).trans (h J.len J.len_pos ε hε)⟩

end SpinCorrelations

end
