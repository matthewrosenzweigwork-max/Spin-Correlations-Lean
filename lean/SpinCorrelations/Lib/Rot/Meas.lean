module

public import SpinCorrelations.Lib.Rot.LocalBound
public import SpinCorrelations.Lib.Rot.Diagonal
public import SpinCorrelations.Definitions

/-! Measurability in the disorder of the rotations' products and of the terms `O_J`, and conclusion (ii). -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

section Matrix

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] {f g : Ω → Matrix ι ι ℂ}

theorem measurable_matrix_mul (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => f ω * g ω := by
  refine Matrix.measurable_iff.2 fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ => hf.eval_matrix.mul hg.eval_matrix

omit [Fintype ι] in
theorem measurable_matrix_conjTranspose (hf : Measurable f) : Measurable fun ω => (f ω)ᴴ :=
  Matrix.measurable_iff.2 fun _ _ => (Complex.continuous_conj.measurable).comp hf.eval_matrix

omit [Fintype ι] in
theorem measurable_matrix_sum (s : Finset κ) {f : κ → Ω → Matrix ι ι ℂ}
    (hf : ∀ i ∈ s, Measurable (f i)) : Measurable fun ω => ∑ i ∈ s, f i ω := by
  refine Matrix.measurable_iff.2 fun i j => ?_
  simp only [Matrix.sum_apply]
  exact Finset.measurable_fun_sum _ fun k hk => (hf k hk).eval_matrix

omit [Fintype ι] in
theorem measurable_matrix_sub (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => f ω - g ω :=
  Matrix.measurable_iff.2 fun _ _ => hf.eval_matrix.sub hg.eval_matrix

omit [Fintype ι] in
theorem measurable_matrix_add (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => f ω + g ω :=
  Matrix.measurable_iff.2 fun _ _ => hf.eval_matrix.add hg.eval_matrix

omit [Fintype ι] in
/-- A function that depends on the point also through a random set with finitely many values. -/
theorem measurable_finset_index [Fintype κ] {b : Ω → Finset κ}
    (hb : ∀ k, MeasurableSet {ω | k ∈ b ω}) {G : Finset κ → Ω → Matrix ι ι ℂ}
    (hG : ∀ s, Measurable (G s)) : Measurable fun ω => G (b ω) ω := by
  classical
  have hs (s : Finset κ) : MeasurableSet {ω | b ω = s} := by
    have : {ω | b ω = s} = ⋂ k : κ, {ω | k ∈ b ω ↔ k ∈ s} := by
      ext ω; simp [Finset.ext_iff]
    rw [this]
    refine MeasurableSet.iInter fun k => ?_
    by_cases hk : k ∈ s
    · simpa [hk] using hb k
    · convert (hb k).compl using 1
      ext ω; simp [hk]
  refine Matrix.measurable_iff.2 fun i j => ?_
  have e : (fun ω => G (b ω) ω i j) = fun ω => ∑ s : Finset κ, if b ω = s then G s ω i j else 0 := by
    funext ω; simp
  rw [e]
  exact Finset.measurable_fun_sum _ fun s _ => Measurable.ite (hs s) (hG s).eval_matrix
    measurable_const

end Matrix

namespace RotationSystem

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {R : Ω → RotationSystem n}

theorem measurable_adj (hR : ∀ I, Measurable fun ω => (R ω).U I) (I : Interval n) :
    Measurable fun ω => (R ω).adj.U I := measurable_matrix_conjTranspose (hR I)

/-- The product of the rotations is a measurable function of the disorder. -/
theorem measurable_prodOn (hR : ∀ I, Measurable fun ω => (R ω).U I) (s : Finset (Interval n)) :
    Measurable fun ω => (R ω).prodOn s := by
  induction s using Finset.induction_on with
  | empty => simpa only [prodOn_empty] using measurable_const
  | insert I s hI ih =>
    simp only [(R _).prodOn_insert hI]
    exact measurable_matrix_mul (hR I) ih

theorem measurable_deltaOn (hR : ∀ I, Measurable fun ω => (R ω).U I) {f : Ω → Op n}
    (hf : Measurable f) (s : Finset (Interval n)) :
    Measurable fun ω => (R ω).deltaOn s (f ω) := by
  induction s using Finset.induction_on with
  | empty => simpa only [deltaOn_empty, one_apply_eq_self] using hf
  | insert I s hI ih =>
    simp only [(R _).deltaOn_insert hI, mul_apply_eq_comp, delta_apply]
    exact measurable_matrix_sub (measurable_matrix_mul (measurable_matrix_mul
      (measurable_matrix_conjTranspose (hR I)) ih) (hR I)) ih

/-- Line 1113: for fixed `S`, `O` and `J` the operator `O_J` is a measurable function of the disorder. -/
theorem measurable_part (hR : ∀ I, Measurable fun ω => (R ω).U I) {bad : Ω → Finset (Interval n)}
    (hbad : ∀ I, MeasurableSet {ω | I ∈ bad ω}) (S : Interval n) (O : Op n) (J : Interval n) :
    Measurable fun ω => (R ω).part S (bad ω) O J := by
  refine measurable_finset_index hbad (G := fun s ω => (R ω).part S s O J) fun s => ?_
  refine measurable_matrix_sum _ fun A _ => ?_
  exact measurable_deltaOn hR (measurable_matrix_mul (measurable_matrix_mul
    (measurable_matrix_conjTranspose (measurable_prodOn hR _)) measurable_const)
    (measurable_prodOn hR _)) A

variable {R : Disorder n → RotationSystem n} {γ : ℝ}

/-- Conclusion (ii) of the theorem of De Roeck, Hannani and Huveneers with `c = 1/6`, `C = 2.001`, lines 1057-1120, from
(3.8) (lines 1001-1005) on good word intervals and the measurability of the rotations (lines 960-975) and of the events (lines 945-958). -/
theorem conjugationLocality (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {B : Interval n → Set (Disorder n)}
    (hgood : ∀ ω I, ω ∉ B I → I.IsWordLength → ‖(R ω).U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3)) :
    ConjugationLocality γ (1 / 6) 2.001 B fun ω => (R ω).total := by
  classical
  refine Filter.Eventually.of_forall fun ω S O hO => ?_
  refine ⟨_, _, (R ω).isLocalDecomposition hγ hγ8 hO
    (bad := Finset.univ.filter fun I => ω ∈ B I) ?_ ?_⟩
  · intro I hI x hx
    simp only [coveredSites, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
    exact ⟨I, hI, hx⟩
  · intro I hI
    exact hgood ω I (by simpa using hI)

theorem conjugationLocalityMeasurable (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    {B : Interval n → Set (Disorder n)} (hB : ∀ I, MeasurableSet (B I))
    (hR : ∀ I, Measurable fun ω => (R ω).U I)
    (hgood : ∀ ω I, ω ∉ B I → I.IsWordLength → ‖(R ω).U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3)) :
    ConjugationLocalityMeasurable γ (1 / 6) 2.001 B fun ω => (R ω).total := by
  classical
  intro S O hO
  have hbad (I : Interval n) :
      MeasurableSet {ω | I ∈ Finset.univ.filter fun I => ω ∈ B I} := by simpa using hB I
  refine ⟨fun J ω => (R ω).adj.part S (Finset.univ.filter fun I => ω ∈ B I) O J,
    fun J ω => (R ω).part S (Finset.univ.filter fun I => ω ∈ B I) O J,
    measurable_part (measurable_adj hR) hbad S O, measurable_part hR hbad S O,
    Filter.Eventually.of_forall fun ω => ?_⟩
  refine (R ω).isLocalDecomposition hγ hγ8 hO ?_ ?_
  · intro I hI x hx
    simp only [coveredSites, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
    exact ⟨I, hI, hx⟩
  · intro I hI
    exact hgood ω I (by simpa using hI)

end RotationSystem

end SpinCorrelations
