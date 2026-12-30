module

public import SpinCorrelations.Lib.Prob.AffineUniform
public import SpinCorrelations.Lib.Chain.Placement
public import SpinCorrelations.Definitions
public import Mathlib.Probability.Independence.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! # Interactions that are diagonal in the spin basis: limited level attraction with `C₀ = 4`, `ν = 1` -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix ProbabilityTheory

/-- If all `W_ℓ` are diagonal, so is `H_n`, with the energies `H_n(σ,σ)`. -/
theorem hamiltonian_eq_diagonal {W : Interaction} (hdiag : ∀ ℓ, (W ℓ).IsDiag) (γ : ℝ) {n : ℕ}
    (ω : Disorder n) : hamiltonian W γ ω = diagonal fun σ => hamiltonian W γ ω σ σ := by
  have h : (hamiltonian W γ ω).IsDiag := by
    unfold hamiltonian
    have hs : ∀ {ι : Type} (s : Finset ι) (f : ι → Op n), (∀ i, (f i).IsDiag) → (∑ i ∈ s, f i).IsDiag := by
      intro ι s f hf σ τ hst
      rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun i _ => hf i hst
    refine IsDiag.add (hs _ _ fun x => (isDiag_diagonal _).smul _) (hs _ _ fun I => IsDiag.smul _ ?_)
    rw [Interval.place, ← (hdiag I.len).diagonal_diag, placeAt_diagonal]
    exact isDiag_diagonal _
  ext σ τ
  by_cases hst : σ = τ
  · subst hst; simp
  · rw [diagonal_apply_ne _ hst, h hst]

theorem diagEnergy_update {W : Interaction} (γ : ℝ) {n : ℕ} (σ : Config n) (x : Fin n) (ω : Disorder n)
    (u : unitInterval) :
    hamiltonian W γ (Function.update ω (Sum.inl x) u : Disorder n) σ σ =
      hamiltonian W γ (Function.update ω (Sum.inl x) 0 : Disorder n) σ σ + ((u : ℝ) * spin (σ x) : ℝ) := by
  simp only [hamiltonian, field, amplitude, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, pauliZ,
    diagonal_apply_eq, Function.update_of_ne (Sum.inr_ne_inl), smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase (f := fun y => ((Function.update ω (Sum.inl x) 0 (Sum.inl y) : unitInterval) : ℂ) *
      ((spin (σ y) : ℤ) : ℂ)) _ (Finset.mem_univ x)]
  have e : ∀ v : unitInterval, ∑ y ∈ Finset.univ.erase x,
      (((Function.update ω (Sum.inl x) v (Sum.inl y) : unitInterval) : ℝ) : ℂ) * ((spin (σ y) : ℤ) : ℂ) =
      ∑ y ∈ Finset.univ.erase x, (((ω (Sum.inl y) : unitInterval) : ℝ) : ℂ) * ((spin (σ y) : ℤ) : ℂ) :=
    fun v => Finset.sum_congr rfl fun y hy => by
      rw [Function.update_of_ne fun h => (Finset.ne_of_mem_erase hy) (Sum.inl_injective h)]
  simp only [e, Function.update_self]
  push_cast
  simp
  ring

theorem measurable_hamiltonian_apply (W : Interaction) (γ : ℝ) {n : ℕ} (σ τ : Config n) :
    Measurable fun ω : Disorder n => hamiltonian W γ ω σ τ := by
  simp only [hamiltonian, field, amplitude, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

/-- Lines 169-174. Given all the disorder except `h_x`, where `σ_x ≠ τ_x`, the difference of two energies of
a diagonal `H_n` is affine in `h_x` with slope `±2`. Hence it is less than `ε` with probability at most `ε`. (The
statement about the diagonal entries needs no hypothesis on `W`.) -/
theorem prob_close_energies_le (W : Interaction) (γ : ℝ) {n : ℕ} {σ τ : Config n} (hne : σ ≠ τ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    disorderMeasure n {ω | ‖hamiltonian W γ ω σ σ - hamiltonian W γ ω τ τ‖ < ε} ≤ ENNReal.ofReal ε := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  have hc : 2 ≤ |((spin (σ x) : ℝ) - spin (τ x))| := by
    cases h1 : σ x <;> cases h2 : τ x <;> simp_all [spin] <;> norm_num
  refine le_trans (measure_mono fun ω hω => ?_) (prob_affine_lt_le (Sum.inl x)
    (f := fun ω : Disorder n => (hamiltonian W γ ω σ σ - hamiltonian W γ ω τ τ).re) ?_ hc ?_ hε)
  · exact (Complex.abs_re_le_norm _).trans_lt hω
  · exact Complex.measurable_re.comp
      ((measurable_hamiltonian_apply W γ σ σ).sub (measurable_hamiltonian_apply W γ τ τ))
  · intro ω u
    rw [diagEnergy_update, diagEnergy_update (σ := τ)]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    ring

/-- Lines 167-176, second part, lines 173-174: summation over fewer than `4^n` pairs. The bound for the union of the
events, in the form that is transferred to subintervals. -/
theorem prob_some_close_le (W : Interaction) (γ : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    disorderMeasure n (⋃ p : {p : Config n × Config n // p.1 ≠ p.2},
      {ω | ‖hamiltonian W γ ω p.1.1 p.1.1 - hamiltonian W γ ω p.1.2 p.1.2‖ < ε}) ≤
      ENNReal.ofReal (4 ^ n * ε) := by
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun p _ => prob_close_energies_le W γ p.2 hε).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [ENNReal.ofReal_pow (by norm_num), show ENNReal.ofReal 4 = ((4 : ℕ) : ENNReal) by norm_num]
  rw [← Nat.cast_pow]
  refine Nat.cast_le.2 ((Finset.card_le_univ _).trans ((Fintype.card_subtype_le _).trans_eq ?_))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← mul_pow]
  norm_num

theorem gap_lt_subset {W : Interaction} (hdiag : ∀ ℓ, (W ℓ).IsDiag) (γ : ℝ) {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    {ω : Disorder n | gap (hamiltonian W γ ω) < ε} ⊆ ⋃ p : {p : Config n × Config n // p.1 ≠ p.2},
      {ω | ‖hamiltonian W γ ω p.1.1 p.1.1 - hamiltonian W γ ω p.1.2 p.1.2‖ < ε} := by
  intro ω hω
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Set.mem_ofPred_eq, hamiltonian_eq_diagonal hdiag] at hω
  obtain ⟨σ, τ, h, hlt⟩ := exists_close_of_gap_diagonal_lt hω
  exact Set.mem_iUnion.2 ⟨⟨(σ, τ), h⟩, hlt⟩

/-- The disorder inside `J` has the law of the disorder of a chain of length `|J|`. -/
theorem measurePreserving_restrictDisorder {n : ℕ} (J : Interval n) :
    MeasurePreserving (restrictDisorder J) (disorderMeasure n) (disorderMeasure J.len) := by
  have hlen := J.first_add_len_le
  set e : Fin J.len ⊕ Interval J.len → Fin n ⊕ Interval n :=
    Sum.map (fun x => ⟨J.first + x, by omega⟩) J.shift with he
  have hinj : Function.Injective e := by
    refine Sum.map_injective.2 ⟨fun x y h => Fin.ext (by simpa using h), fun I I' h => ?_⟩
    have h1 := congrArg (fun K : Interval n => (K.first : ℕ)) h
    have h2 := congrArg (fun K : Interval n => (K.last : ℕ)) h
    simp only [Interval.shift, Nat.add_left_cancel_iff] at h1 h2
    exact Interval.ext (Fin.ext h1) (Fin.ext h2)
  have hX : iIndepFun (fun i (ω : Disorder n) => ω i) (disorderMeasure n) :=
    iIndepFun_pi (X := fun _ (u : unitInterval) => u) fun _ => aemeasurable_id
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun k => (measurable_pi_apply (e k)).aemeasurable).1
    (hX.precomp hinj)
  have h2 : ∀ k, (disorderMeasure n).map (fun ω => ω (e k)) = volume := fun k =>
    (measurePreserving_eval (fun _ : Fin n ⊕ Interval n => (volume : Measure unitInterval)) (e k)).map_eq
  simp only [h2] at h1
  have h3 : restrictDisorder J = fun ω k => ω (e k) := by
    funext ω k; rcases k with x | I <;> rfl
  rw [h3]
  exact ⟨by fun_prop, h1⟩

theorem prob_gap_lt_le {W : Interaction} (hdiag : ∀ ℓ, (W ℓ).IsDiag) (γ : ℝ) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) : (disorderMeasure n).real {ω | gap (hamiltonian W γ ω) < ε} ≤ 4 ^ n * ε :=
  ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((measure_mono (gap_lt_subset hdiag γ hn ε)).trans (prob_some_close_le W γ n hε.le))

theorem prob_gapOn_lt_le {W : Interaction} (hdiag : ∀ ℓ, (W ℓ).IsDiag) (γ : ℝ) {n : ℕ} (J : Interval n)
    {ε : ℝ} (hε : 0 < ε) :
    (disorderMeasure n).real {ω | gap (hamiltonianOn W γ J ω) < ε} ≤ 4 ^ J.len * ε := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ (prob_some_close_le W γ J.len hε.le))
  have hJ : 1 ≤ J.len := by have := J.le; unfold Interval.len; omega
  have hm : MeasurableSet (⋃ p : {p : Config J.len × Config J.len // p.1 ≠ p.2},
      {ω | ‖hamiltonian W γ ω p.1.1 p.1.1 - hamiltonian W γ ω p.1.2 p.1.2‖ < ε}) :=
    MeasurableSet.iUnion fun p => measurableSet_lt (measurable_norm.comp
      ((measurable_hamiltonian_apply W γ p.1.1 p.1.1).sub (measurable_hamiltonian_apply W γ p.1.2 p.1.2)))
      measurable_const
  refine le_trans (measure_mono fun ω hω => ?_)
    ((measurePreserving_restrictDisorder J).measure_preimage hm.nullMeasurableSet).le
  exact gap_lt_subset hdiag γ hJ ε hω

theorem diagonal_lla_aux {W : Interaction} (hdiag : ∀ ℓ, (W ℓ).IsDiag) (γ : ℝ) : LLA W γ := by
  refine ⟨4, 1, one_pos, fun n hn ε hε => ?_, fun n J ε hε => ?_⟩ <;> rw [Real.rpow_one]
  · exact prob_gap_lt_le hdiag γ hn hε
  · exact prob_gapOn_lt_le hdiag γ J hε

end SpinCorrelations

end
