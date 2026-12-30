module

public import SpinCorrelations.Lib.Rot.SureCover
public import SpinCorrelations.Lib.Matrix.MatchedBasis
public import SpinCorrelations.Lib.Chain.CurrentJ
public import SpinCorrelations.Lib.Prob.DiagonalChain
public import SpinCorrelations.Lib.Chain.IntervalSum
public import SpinCorrelations.Frozen.A1.Interval_card_sites
public import SpinCorrelations.Frozen.A1.Hamiltonian_isHermitian
public import SpinCorrelations.Definitions

/-! The hypotheses of the obstruction proposition can be met: a measurable diagonalization of any Hermitian Hamiltonian, no events, and only
the full interval in (1.9). -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator ENNReal

variable {n : ℕ} {γ c : ℝ}

theorem norm_opJAt (n x : ℕ) (h : x + 2 ≤ n) : ‖opJAt n x h‖ = 1 := (norm_placeAt h opJ).trans norm_opJ

theorem supportedIn_opJAt {x : ℕ} (h : x + 2 ≤ n) : SupportedIn (Interval.ofStartLen x 2 two_pos h).sites (opJAt n x h) := by
  refine (supportedIn_placeAt h opJ).mono fun y hy => ?_
  rw [mem_block] at hy
  rw [Interval.mem_sites]
  simp only [Interval.ofStartLen]
  omega

/-- Not in the paper: a measurable unitary, defined for every realization, that diagonalizes `H_n`. The construction (ordered eigenvalues, Gram–Schmidt in
each eigenspace) needs no simplicity of the spectrum. -/
theorem exists_isMeasurableDiagonalization {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) (n : ℕ) :
    ∃ U : Disorder n → Op n, IsMeasurableDiagonalization W γ U := by
  have hm : Measurable fun ω : Disorder n => hamiltonian W γ ω :=
    measurable_pi_iff.2 fun σ => measurable_pi_iff.2 fun τ => measurable_hamiltonian_apply W γ σ τ
  have hH := fun ω : Disorder n => hamiltonian_isHermitian hW γ ω
  refine ⟨fun ω => matchedU (hH ω) (fun _ => 0) (Fintype.equivFin _),
    measurable_matchedU hm hH (d := fun _ _ => 0) (fun _ => measurable_const) _, fun ω => matchedU_mem_unitaryGroup _ _ _,
    Filter.Eventually.of_forall fun ω => ?_⟩
  have h := matchedU_mem_unitaryGroup (hH ω) (fun _ => 0) (Fintype.equivFin _)
  rw [mul_assoc, mul_matchedU, ← mul_assoc]
  have h1 := mem_unitaryGroup_iff'.1 h
  rw [star_eq_conjTranspose] at h1
  rw [h1, one_mul]
  exact isDiag_diagonal _

/-- Not in the paper: with all `B_I` empty and only the full interval in (1.9), the hypotheses hold with `C_n = γ^{-c(n-2)}`, a finite constant
(for `n < 2` there is nothing to check). -/
theorem emptyCover_locality (hγ : 0 < γ) (α : ℝ) {U : Disorder n → Op n}
    (hU : ∀ ω, U ω ∈ unitaryGroup (Config n) ℂ) :
    CoverCondition γ α c (fun _ : Interval n => (∅ : Set (Disorder n))) ∧
      ∃ A : ℕ → Interval n → Disorder n → Op n, TranslateLocality γ c (fun _ => ∅) U A
        fun _ => ENNReal.ofReal (γ ^ (-(c * ((n - 2 : ℕ) : ℝ)))) := by
  refine ⟨⟨fun I => @MeasurableSet.empty _ (disorderSigma I.sites), fun I => ?_⟩, ?_⟩
  · rw [measureReal_empty]; positivity
  by_cases hn : 0 < n
  swap
  · exact ⟨fun _ _ _ => 0, Filter.Eventually.of_forall fun ω x h => by omega⟩
  refine ⟨fun x I ω => if h : x + 2 ≤ n then
      (if I = fullInterval hn then (U ω)ᴴ * opJAt n x h * U ω else 0) else 0, Filter.Eventually.of_forall fun ω x h => ?_⟩
  simp only [h, dite_true]
  refine ⟨fun I _ => ?_, ?_, ?_⟩
  · split_ifs with h'
    · rw [h', fullInterval_sites]; exact supportedIn_univ _
    · exact SupportedIn.zero
  · rw [sum_only_full hn _ _ fun I h => by simp [h]]; simp
  · rw [sum_only_full hn _ _ fun I h => by simp [h]]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : uncovered (coveredSites (fun _ : Interval n => (∅ : Set (Disorder n))) ω)
        ((fullInterval hn).sites \ (Interval.ofStartLen x 2 two_pos h).sites) = n - 2 := by
      have h1 : coveredSites (fun _ : Interval n => (∅ : Set (Disorder n))) ω = ∅ := by
        ext y; simp [coveredSites]
      rw [uncovered, h1, Finset.sdiff_empty, fullInterval_sites, ← Finset.compl_eq_univ_sdiff, Finset.card_compl,
        Fintype.card_fin, Interval.card_sites, Interval.len_ofStartLen]
    simp only [if_true, e, (norm_unitary_conj (hU ω) _).1]
    exact mul_le_of_le_one_right (by positivity) (norm_opJAt n x h).le

end SpinCorrelations
