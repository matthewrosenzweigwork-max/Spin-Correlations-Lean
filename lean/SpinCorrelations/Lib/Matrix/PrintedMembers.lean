module

public import SpinCorrelations.Lib.Matrix.WordRotation
public import SpinCorrelations.Lib.Prob.AffineUniform
public import SpinCorrelations.Definitions

/-! The display of lines 979-983 with all printed members. -/

@[expose] public section

namespace SpinCorrelations

open Matrix

/-- Lines 978-983, the whole display: on `B_I^c`, for a word interval `I` of length `k = k_m`, the `v` of (2.16), `D_I^0 = diag_s(s·v)`,
every `t ≥ 0` and every `s`,
`min_{s' ≠ s} |s'·v - μ_s| ≥ min_{s' ≠ s} |(s'-s)·v| - |s·v - μ_s| ≥ γ^{k/2} - t`.
The minima are over the finite nonempty set of the `s' ≠ s`, and `(s'-s)·v = ∑_i (s'_i - s_i) v_i`. -/
theorem min_abs_sub_rotMu_members {n m : ℕ} {γ t : ℝ} (hm : 8 ≤ m) (ht : 0 ≤ t) {I : Interval n} (hI : I.len = wordLen m) {ω : Disorder n}
    (hω : ω ∉ badEvent γ I) (s : SignVec m) :
    let v := effField γ ω m I.first (hI ▸ I.first_add_len_le)
    (⨅ s' : {s' : SignVec m // s' ≠ s}, |∑ i, ((spin (s'.1 i) : ℝ) - (spin (s i) : ℝ)) * v i|) - |signDot s v - rotMu v t s| ≤
        ⨅ s' : {s' : SignVec m // s' ≠ s}, |signDot s' v - rotMu v t s| ∧
      γ ^ ((wordLen m : ℝ) / 2) - t ≤
        (⨅ s' : {s' : SignVec m // s' ≠ s}, |∑ i, ((spin (s'.1 i) : ℝ) - (spin (s i) : ℝ)) * v i|) - |signDot s v - rotMu v t s| := by
  intro v
  have hsub : ∀ s' : SignVec m, ∑ i, ((spin (s' i) : ℝ) - (spin (s i) : ℝ)) * v i = signDot s' v - signDot s v := fun s' => by
    unfold signDot
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
  simp only [hsub]
  have hne : Nonempty {s' : SignVec m // s' ≠ s} :=
    ⟨⟨fun i => !s i, fun h => Bool.not_ne_self _ (congrFun h ⟨0, by omega⟩)⟩⟩
  constructor
  · refine le_ciInf fun s' => ?_
    have h1 : (⨅ s' : {s' : SignVec m // s' ≠ s}, |signDot s' v - signDot s v|) ≤ |signDot s' v - signDot s v| :=
      ciInf_le (Set.finite_range _).bddBelow s'
    have h2 := abs_sub_le (signDot s' v) (rotMu v t s) (signDot s v)
    rw [abs_sub_comm (rotMu v t s)] at h2
    linarith
  · have h1 : γ ^ ((wordLen m : ℝ) / 2) ≤ ⨅ s' : {s' : SignVec m // s' ≠ s}, |signDot s' v - signDot s v| := by
      refine le_ciInf fun s' => ?_
      have h2 : γ ^ ((wordLen m : ℝ) / 2) ≤ gap (diagonal fun s : SignVec m => (signDot s v : ℂ)) :=
        not_lt.1 fun h => hω ⟨m, hI, hm, h⟩
      refine h2.trans ((gap_diagonal_le _ s'.2).trans (le_of_eq ?_))
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h3 := abs_rotMu_sub_le (by omega) v ht s
    rw [abs_sub_comm] at h3
    linarith

end SpinCorrelations

end
