module

public import SpinCorrelations.Lib.Rot.Data
public import SpinCorrelations.Definitions

/-! The estimates (1.9) and conclusion (ii) of DHH for the sure cover, and the bound one for covariances. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix WithLp
open scoped Matrix.Norms.L2Operator ENNReal

variable {n : ℕ}

theorem measurable_conj_const {Ω : Type*} [MeasurableSpace Ω] {U : Ω → Op n} (hU : Measurable U) (O : Op n) :
    Measurable (fun ω => U ω * O * (U ω)ᴴ) ∧ Measurable fun ω => (U ω)ᴴ * O * U ω := by
  have h1 (i j) : Measurable fun ω => U ω i j := measurable_pi_iff.1 (measurable_pi_iff.1 hU i) j
  have h2 (i j) : Measurable fun ω => star (U ω i j) := continuous_star.measurable.comp (h1 i j)
  constructor <;> refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_ <;>
    simp only [Matrix.mul_apply, conjTranspose_apply]
  · exact Finset.measurable_fun_sum _ fun k _ => (Finset.measurable_fun_sum _ fun l _ => (h1 i l).mul_const _).mul (h2 j k)
  · exact Finset.measurable_fun_sum _ fun k _ => (Finset.measurable_fun_sum _ fun l _ => (h2 l i).mul_const _).mul (h1 k j)

theorem locality_of_univ {γ c : ℝ} (hn : 0 < n) {B : Interval n → Set (Disorder n)}
    (hB : ∀ ω, coveredSites B ω = Finset.univ) (U : Disorder n → Op n) (hU : ∀ ω, U ω ∈ unitaryGroup (Config n) ℂ) :
    (∃ A : ℕ → Interval n → Disorder n → Op n, (∀ x I ω, I.len ≠ n → A x I ω = 0) ∧
      TranslateLocality γ c B U A fun _ => 1) ∧
    ConjugationLocality γ c 1 B U ∧ (Measurable U → ConjugationLocalityMeasurable γ c 1 B U) := by
  refine ⟨⟨_, fun x I ω hI => ?_, translateLocality_full hn hB hU fun x h => (norm_opJAt n x h).le⟩,
    Filter.Eventually.of_forall fun ω S O _ => ⟨_, _, by rw [hB]; exact isLocalDecomposition_full hn (hU ω) S O⟩,
    fun hm S O _ => ⟨fun J ω => if J = fullInterval hn then U ω * O * (U ω)ᴴ else 0,
      fun J ω => if J = fullInterval hn then (U ω)ᴴ * O * U ω else 0, fun J => ?_, fun J => ?_,
      Filter.Eventually.of_forall fun ω => by rw [hB]; exact isLocalDecomposition_full hn (hU ω) S O⟩⟩
  · have h : I ≠ fullInterval hn := fun h => hI (h ▸ fullInterval_len hn)
    simp [h]
  · by_cases h : J = fullInterval hn
    · simpa only [h, ite_true] using (measurable_conj_const hm O).1
    · simpa only [h, ite_false] using measurable_const
  · by_cases h : J = fullInterval hn
    · simpa only [h, ite_true] using (measurable_conj_const hm O).2
    · simpa only [h, ite_false] using measurable_const

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `‖(C - ⟨ψ, Cψ⟩)ψ‖ ≤ ‖C‖` in a unit vector. -/
theorem norm_centred_le {ψ : ι → ℂ} (h : braket ψ ψ = 1) (C : Matrix ι ι ℂ) :
    ‖(toLp 2 ((C - (braket ψ (C *ᵥ ψ)) • 1) *ᵥ ψ) : EuclideanSpace ℂ ι)‖ ≤ ‖C‖ := by
  set x : EuclideanSpace ℂ ι := toLp 2 ψ with hx
  set y : EuclideanSpace ℂ ι := toLp 2 (C *ᵥ ψ) with hy
  have hx1 : ‖x‖ = 1 := norm_toLp_of_unit h
  have e : (toLp 2 ((C - (braket ψ (C *ᵥ ψ)) • 1) *ᵥ ψ) : EuclideanSpace ℂ ι) = y - (inner ℂ x y) • x := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, braket_eq_inner]; rfl
  have h1 : ‖y - (inner ℂ x y) • x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have h2 : inner ℂ (y - (inner ℂ x y) • x) ((inner ℂ x y) • x) = 0 := by
      rw [inner_sub_left, inner_smul_right, inner_smul_right, inner_smul_left, inner_self_eq_norm_sq_to_K, hx1,
        ← inner_conj_symm y x]
      simp [mul_comm]
    have h3 := norm_add_sq (𝕜 := ℂ) (y - (inner ℂ x y) • x) ((inner ℂ x y) • x)
    rw [sub_add_cancel, h2] at h3
    simp only [map_zero, mul_zero, add_zero] at h3
    rw [h3]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [e]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1 |>.trans ?_
  have h4 := Matrix.l2_opNorm_mulVec C x
  rw [hx1, mul_one] at h4
  exact h4

/-- Line 1261: `|Cov_ψ(A,B)| ≤ 1` for contractions `A`, `B` and a unit vector `ψ`, by Cauchy–Schwarz for the centred vectors. -/
theorem norm_cov_le_one {ψ : ι → ℂ} (h : braket ψ ψ = 1) {A B : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖cov ψ A B‖ ≤ 1 := by
  rw [cov_eq_centred h, braket_eq_inner]
  have h1 := norm_centred_le h B
  have h2 := norm_centred_le h Aᴴ
  have e : braket ψ (Aᴴ *ᵥ ψ) = star (braket ψ (A *ᵥ ψ)) := by
    have h3 : braket (A *ᵥ ψ) ψ = braket ψ (Aᴴ *ᵥ ψ) := by simp [braket, star_mulVec, dotProduct_mulVec]
    rw [← h3, braket_eq_inner, braket_eq_inner]
    exact (inner_conj_symm _ _).symm
  rw [e, l2_opNorm_conjTranspose] at h2
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul h2 h1 (norm_nonneg _) (norm_nonneg _)).trans
    (mul_le_one₀ hA (norm_nonneg _) hB))

end SpinCorrelations
