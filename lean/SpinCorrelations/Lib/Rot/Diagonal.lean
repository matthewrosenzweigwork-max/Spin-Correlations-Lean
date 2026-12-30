module

public import SpinCorrelations.Lib.Rot.Energy
public import SpinCorrelations.Definitions
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! Conclusion (iii) of the theorem of De Roeck, Hannani and Huveneers from the diagonal form of `H_n`. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {γ : ℝ}

theorem norm_pauliZ_rot_le (x : Fin n) : ‖(pauliZ x : Op n)‖ ≤ 1 := by
  rw [pauliZ, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro σ
  unfold spin
  split_ifs <;> simp

theorem field_mem (ω : Disorder n) (x : Fin n) : 0 ≤ field ω x ∧ field ω x ≤ 1 := (ω (Sum.inl x)).2

theorem amplitude_mem (ω : Disorder n) (I : Interval n) : 0 ≤ amplitude ω I ∧ amplitude ω I ≤ 1 :=
  (ω (Sum.inr I)).2

theorem measurable_field (x : Fin n) : Measurable fun ω : Disorder n => field ω x :=
  measurable_subtypeVal.comp (measurable_pi_apply _)

theorem measurable_amplitude (I : Interval n) : Measurable fun ω : Disorder n => amplitude ω I :=
  measurable_subtypeVal.comp (measurable_pi_apply _)

theorem isDiag_pauliZ (x : Fin n) : (pauliZ x : Op n).IsDiag := isDiag_diagonal _

theorem isHermitian_pauliZ (x : Fin n) : (pauliZ x : Op n).IsHermitian := by
  rw [pauliZ, isHermitian_diagonal_iff]
  intro σ
  simp [IsSelfAdjoint]

theorem isHermitian_ofReal_smul {A : Op n} (h : A.IsHermitian) (c : ℝ) : ((c : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, h]; simp

theorem isHermitian_sum {ι : Type*} {s : Finset ι} {f : ι → Op n} (h : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi

theorem isDiag_sum {ι : Type*} {s : Finset ι} {f : ι → Op n} (h : ∀ i ∈ s, (f i).IsDiag) :
    (∑ i ∈ s, f i).IsDiag := by
  intro a b hab
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi hab

/-- Finite double sum of lines 1043-1047: `|B| + ∑_{I ⊆ B} γ^{|I|} ≤ |B| / (1 - γ)`. -/
theorem sum_subset_pow_le (hγ : 0 < γ) (hγ1 : γ < 1) (B : Interval n) :
    (B.len : ℝ) + ∑ I : Interval n with I.sites ⊆ B.sites, γ ^ I.len ≤ (1 - γ)⁻¹ * B.len := by
  have h1 : ∑ I : Interval n with I.sites ⊆ B.sites, γ ^ I.len ≤
      ∑ j ∈ Finset.Icc 1 B.len, (B.len : ℝ) * γ ^ j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Interval.len) (t := Finset.Icc 1 B.len)]
    · refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [Finset.sum_congr rfl (g := fun _ => γ ^ j) (by simp +contextual), Finset.sum_const,
        nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := card_intervals_subset B hj.1 hj.2
      rw [Finset.filter_filter]
      simp only [and_comm (b := Interval.len _ = j)]
      rw [this]
      exact_mod_cast (by omega : B.len - j + 1 ≤ B.len)
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Interval.sites_subset] at hI
      have := I.last_eq; have := B.last_eq; have := I.len_pos
      rw [Finset.mem_Icc]; omega
  have h2 : ∑ j ∈ Finset.range (B.len + 1), γ ^ j ≤ (1 - γ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hγ.le hγ1]
    exact (summable_geometric_of_lt_one hγ.le hγ1).sum_le_tsum _ fun _ _ => by positivity
  have h3 : ∑ j ∈ Finset.range (B.len + 1), γ ^ j = ∑ j ∈ Finset.Icc 1 B.len, γ ^ j + 1 := by
    have : Finset.range (B.len + 1) = insert 0 (Finset.Icc 1 B.len) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [this, Finset.sum_insert (by simp), pow_zero, add_comm]
  rw [← Finset.mul_sum] at h1
  have hB : (0 : ℝ) ≤ B.len := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 hB]

open Classical in
/-- Lines 1040-1054: if almost surely `U† H_n U = ∑_x h_x Z_x + ∑_I F_I` with measurable, diagonal,
self-adjoint `F_I` supported in `I` and `‖F_I‖ ≤ γ^{|I|}` (lines 1026-1038 and 1015-1024), then the decomposition over any random set of sites
has the bounds `‖D_B‖ ≤ |B|/(1-γ)` and `∑_{I ∋ x, I ⊄ 𝓡} γ^{-c|I|} ‖D_I‖ ≤ ∑_j j γ^{(1-c)j}` for every `0 < c < 1`. The operators
`D_B = ∑_{x ∈ B} h_x Z_x + ∑_{I ⊆ B} F_I` and `D_I = F_I` depend neither on `𝓡` nor on `c`, and are measurable. -/
theorem diagonalStructureOn_of_diagonal_form {W : Interaction} (hγ : 0 < γ) (hγ1 : γ < 1)
    (B : Interval n → Set (Disorder n)) {U : Disorder n → Op n} {F : Interval n → Disorder n → Op n}
    (hF : ∀ I, Measurable (F I)) (hd : ∀ I ω, (F I ω).IsDiag) (hh : ∀ I ω, (F I ω).IsHermitian)
    (hs : ∀ I ω, SupportedIn I.sites (F I ω)) (hn : ∀ I ω, ‖F I ω‖ ≤ γ ^ I.len)
    (hU : ∀ᵐ ω ∂disorderMeasure n, (U ω)ᴴ * hamiltonian W γ ω * U ω =
      ∑ x, (field ω x : ℂ) • pauliZ x + ∑ I, F I ω) :
    DiagonalStructureOn W γ (Set.Ioo 0 1) (1 - γ)⁻¹
      (fun c => ∑' j : ℕ, (j : ℝ) * γ ^ ((1 - c) * (j : ℝ))) B U := by
  have hm1 (x : Fin n) : Measurable fun ω : Disorder n => (field ω x : ℂ) • (pauliZ x : Op n) := by
    refine Matrix.measurable_iff.2 fun i j => ?_
    exact (Complex.measurable_ofReal.comp (measurable_field x)).mul_const _
  have hsum {ι : Type} (s : Finset ι) {f : ι → Disorder n → Op n} (hf : ∀ i ∈ s, Measurable (f i)) :
      Measurable fun ω => ∑ i ∈ s, f i ω := by
    refine Matrix.measurable_iff.2 fun i j => ?_
    simp only [Matrix.sum_apply]
    exact Finset.measurable_fun_sum _ fun k hk => (hf k hk).eval_matrix
  have hadd {f g : Disorder n → Op n} (hf : Measurable f) (hg : Measurable g) :
      Measurable fun ω => f ω + g ω :=
    Matrix.measurable_iff.2 fun i j => hf.eval_matrix.add hg.eval_matrix
  refine ⟨fun J ω => ∑ x ∈ J.sites, (field ω x : ℂ) • pauliZ x +
    ∑ I : Interval n with I.sites ⊆ J.sites, F I ω, F, ?_, hF, ?_⟩
  · exact fun J => hadd (hsum _ fun x _ => hm1 x) (hsum _ fun I _ => hF I)
  filter_upwards [hU] with ω hω
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hω, sum_split_components (coveredSites B ω)]
  · intro J _
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (isDiag_sum fun x _ => (isDiag_pauliZ x).smul _).add (isDiag_sum fun I _ => hd I ω)
    · exact (isHermitian_sum fun x _ => isHermitian_ofReal_smul (isHermitian_pauliZ x) _).add
        (isHermitian_sum fun I _ => hh I ω)
    · refine (SupportedIn.sum fun x hx => (supportedIn_pauliZ hx).smul _).add
        (SupportedIn.sum fun I hI => (hs I ω).mono (Finset.mem_filter.1 hI).2)
    · refine le_trans ?_ (sum_subset_pow_le hγ hγ1 J)
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun I _ => hn I ω)))
      refine (norm_sum_le_of_le _ (n := fun _ => 1) fun x _ => ?_).trans_eq ?_
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (field_mem ω x).1]
        exact mul_le_one₀ (field_mem ω x).2 (norm_nonneg _) (norm_pauliZ_rot_le x)
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have h : (J.first : ℕ) ≤ J.last := J.le
        simp only [Interval.sites, Fin.card_Icc, Interval.len]
        congr 1; omega
  · exact fun I _ => ⟨hd I ω, hh I ω, hs I ω⟩
  · intro c hc x
    have key (I : Interval n) : γ ^ (-(c * (I.len : ℝ))) * ‖F I ω‖ ≤ γ ^ ((1 - c) * (I.len : ℝ)) := by
      calc _ ≤ γ ^ (-(c * (I.len : ℝ))) * γ ^ I.len :=
            mul_le_mul_of_nonneg_left (hn I ω) (by positivity)
        _ = _ := by
            rw [← Real.rpow_natCast γ I.len, ← Real.rpow_add hγ]
            congr 1; ring
    refine (Finset.sum_le_sum fun I _ => key I).trans ?_
    refine sum_intervals_mem_le_tsum x _ (f := fun j => γ ^ ((1 - c) * (j : ℝ)))
      (fun _ => by positivity) ?_
    have hy : γ ^ (1 - c) < 1 := Real.rpow_lt_one hγ.le hγ1 (by linarith [hc.2])
    have := (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := γ ^ (1 - c))
      (by rwa [Real.norm_of_nonneg (by positivity)])).summable
    refine this.congr fun j => ?_
    rw [Real.rpow_mul hγ.le, Real.rpow_natCast]

end SpinCorrelations
