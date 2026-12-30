module

public import SpinCorrelations.Lib.Matrix.MatchedBasis

/-! The rotation of one word space `𝓚_m` and its distance from the identity (lines 960-1005). -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

/-- The sign vectors in lexicographic order, `-1 < 1`, first coordinate most significant. -/
noncomputable def lexEnum (m : ℕ) : SignVec m ≃ Fin (Fintype.card (SignVec m)) :=
  toLex.trans (monoEquivOfFin (Lex (SignVec m)) (k := Fintype.card (SignVec m)) (Fintype.card_congr ofLex)).symm.toEquiv

theorem lexEnum_lt {s s' : SignVec m} : lexEnum m s < lexEnum m s' ↔ toLex s < toLex s' :=
  (monoEquivOfFin (Lex (SignVec m)) (k := Fintype.card (SignVec m)) (Fintype.card_congr ofLex)).symm.lt_iff_lt

/-- `μ_s`: the eigenvalue of `K(v,t)` with the index of `s·v`, both in increasing order with multiplicity, ties among the `s·v` broken
lexicographically (lines 960-963, 972). -/
noncomputable def rotMu (v : Fin m → ℝ) (t : ℝ) (s : SignVec m) : ℝ := matchedLevel (opK_isHermitian v t) (fun s => signDot s v) (lexEnum m) s

/-- The unitary `U_I` on `𝓚_m` (lines 962-975), as a function of `v` and `t`. -/
noncomputable def rotU (v : Fin m → ℝ) (t : ℝ) : Matrix (SignVec m) (SignVec m) ℂ :=
  matchedU (opK_isHermitian v t) (fun s => signDot s v) (lexEnum m)

theorem rotU_mem (v : Fin m → ℝ) (t : ℝ) : rotU v t ∈ unitaryGroup (SignVec m) ℂ := matchedU_mem_unitaryGroup _ _ _

theorem opK_mul_rotU (v : Fin m → ℝ) (t : ℝ) : opK v t * rotU v t = rotU v t * diagonal fun s => (rotMu v t s : ℂ) := mul_matchedU _ _ _

theorem rotU_diag_nonneg (v : Fin m → ℝ) (t : ℝ) (s : SignVec m) : ∃ x : ℝ, 0 ≤ x ∧ rotU v t s s = x := matchedU_diag_nonneg _ _ _ s

theorem measurable_opK {Ω : Type*} [MeasurableSpace Ω] {v : Ω → Fin m → ℝ} {t : Ω → ℝ} (hv : Measurable v) (ht : Measurable t) :
    Measurable fun ω => opK (v ω) (t ω) := by
  have hs : ∀ s : SignVec m, Measurable fun ω => signDot s (v ω) := fun s =>
    Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp hv).const_mul _
  unfold opK
  refine measurable_matAdd (Measurable.of_eval_matrix _ fun i j => ?_) (measurable_matSmul (Complex.measurable_ofReal.comp ht) measurable_const)
  simp only [diagonal_apply]
  split_ifs
  · exact Complex.measurable_ofReal.comp (hs i)
  · exact measurable_const

theorem measurable_rotU {Ω : Type*} [MeasurableSpace Ω] {v : Ω → Fin m → ℝ} {t : Ω → ℝ} (hv : Measurable v) (ht : Measurable t) :
    Measurable fun ω => rotU (v ω) (t ω) :=
  measurable_matchedU (measurable_opK hv ht) (fun ω => opK_isHermitian (v ω) (t ω))
    (fun _ => Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp hv).const_mul _) (lexEnum m)

theorem norm_opK_sub_diagonal_le (hm : 1 ≤ m) (v : Fin m → ℝ) (t : ℝ) :
    ‖opK v t - diagonal fun s => (signDot s v : ℂ)‖ ≤ |t| := by
  unfold opK
  rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg t) (norm_opV_le hm)

/-- Line 977: `|μ_s - s·v| ≤ t`. -/
theorem abs_rotMu_sub_le (hm : 1 ≤ m) (v : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) (s : SignVec m) : |rotMu v t s - signDot s v| ≤ t :=
  (abs_matchedLevel_sub_le _ _ _ s).trans ((norm_opK_sub_diagonal_le hm v t).trans (abs_of_nonneg ht).le)

section bounds
variable {v : Fin m → ℝ} {t g : ℝ}

/-- Lines 978-983: if the numbers `s·v` have distance at least `g`, then `|s'·v - μ_s| ≥ g - t` for `s' ≠ s`. Off `B_I` this holds
with `g = γ^{k/2}` (`gap_diagonal_le`). -/
theorem le_abs_signDot_sub_rotMu (hm : 1 ≤ m) (ht : 0 ≤ t) (hg : ∀ s s' : SignVec m, s' ≠ s → g ≤ |signDot s' v - signDot s v|)
    {s s' : SignVec m} (h : s' ≠ s) : g - t ≤ |signDot s' v - rotMu v t s| := by
  have h1 := hg s s' h
  have h2 := abs_rotMu_sub_le hm v ht s
  have h3 := abs_sub_le (signDot s' v) (rotMu v t s) (signDot s v)
  linarith

theorem normSqVec_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (u : ι → ℂ) : normSqVec (A *ᵥ u) ≤ ‖A‖ ^ 2 * normSqVec u := by
  have h := l2_opNorm_mulVec A (WithLp.toLp 2 u)
  have e : ∀ w : ι → ℂ, normSqVec w = ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ ^ 2 := fun w => (EuclideanSpace.norm_sq_eq _).symm
  rw [e, e, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- `(1 - |s⟩⟨s|) u`. -/
noncomputable def offPart {ι : Type*} [DecidableEq ι] (s : ι) (u : ι → ℂ) : ι → ℂ := fun i => if i = s then 0 else u i

theorem offPart_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι) (u : ι → ℂ) : offPart s u = (1 - ketbra (ket s) (ket s)) *ᵥ u := by
  have h : braket (ket s) u = u s := by
    simp only [braket, ket, ← Pi.single_star, star_one, single_dotProduct, one_mul]
  rw [sub_mulVec, one_mulVec, ketbra_mulVec, h]
  funext i
  simp only [offPart, Pi.sub_apply, Pi.smul_apply, ket, Pi.single_apply, smul_eq_mul]
  split_ifs with hi
  · rw [hi]; ring
  · ring

theorem normSqVec_rotU (v : Fin m → ℝ) (t : ℝ) (s : SignVec m) : normSqVec (rotU v t *ᵥ ket s) = 1 := by
  have h := braket_mulVec (rotU v t) (rotU v t *ᵥ ket s) (ket s)
  rw [mulVec_mulVec, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 (rotU_mem v t), one_mulVec, braket_ket, ite_eq_left rfl, braket_self] at h
  exact_mod_cast h

/-- Lines 984-994: `(g - t) ‖(1 - |s⟩⟨s|) U_I|s⟩‖ ≤ t`, and with `t ≤ g²`, `g ≤ 1/2` (off `B_I`: `g = γ^{k/2}`, `t ≤ γ^k`) the norm is
at most `t/(g - t) ≤ 2g`. Here `offPart s u = (1 - |s⟩⟨s|) u` and `normSqVec u = ‖u‖²`. -/
theorem sqrt_offPart_rotU_le (hm : 1 ≤ m) (ht : 0 ≤ t) (hg0 : 0 < g) (hg2 : g ≤ 1 / 2) (htg : t ≤ g ^ 2)
    (hg : ∀ s s' : SignVec m, s' ≠ s → g ≤ |signDot s' v - signDot s v|) (s : SignVec m) :
    (g - t) * √(normSqVec (offPart s (rotU v t *ᵥ ket s))) ≤ t ∧ √(normSqVec (offPart s (rotU v t *ᵥ ket s))) ≤ t / (g - t) ∧
      t / (g - t) ≤ 2 * g := by
  set u := rotU v t *ᵥ ket s with hu
  have hgt : 0 < g - t := by nlinarith
  have hK : opK v t *ᵥ u = ((rotMu v t s : ℝ) : ℂ) • u := by
    rw [hu, mulVec_mulVec, opK_mul_rotU, ← mulVec_mulVec, diagonal_mulVec_ket, mulVec_smul]
  have h1 : ∀ i, ((signDot i v - rotMu v t s : ℝ) : ℂ) * u i = -((t : ℂ) * (opV m *ᵥ u) i) := fun i => by
    have h := congrFun hK i
    unfold opK at h
    rw [add_mulVec, smul_mulVec, Pi.add_apply, mulVec_diagonal, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h
    push_cast
    linear_combination h
  have h2 : ∀ i, (g - t) ^ 2 * ‖offPart s u i‖ ^ 2 ≤ t ^ 2 * ‖(opV m *ᵥ u) i‖ ^ 2 := fun i => by
    unfold offPart
    split_ifs with hi
    · rw [norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
    · have h3 := congrArg norm (h1 i)
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg ht] at h3
      rw [← mul_pow, ← mul_pow, ← h3]
      exact pow_le_pow_left₀ (mul_nonneg hgt.le (norm_nonneg _)) (mul_le_mul_of_nonneg_right (le_abs_signDot_sub_rotMu hm ht hg hi) (norm_nonneg _)) 2
  have h3 : (g - t) ^ 2 * normSqVec (offPart s u) ≤ t ^ 2 := by
    calc (g - t) ^ 2 * normSqVec (offPart s u) ≤ t ^ 2 * normSqVec (opV m *ᵥ u) := by
          unfold normSqVec; rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => h2 i
      _ ≤ t ^ 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ((normSqVec_mulVec_le _ _).trans ?_) (sq_nonneg t)
          rw [normSqVec_rotU, mul_one]
          exact pow_le_one₀ (norm_nonneg _) (norm_opV_le hm)
      _ = _ := mul_one _
  have h4 : (g - t) * √(normSqVec (offPart s u)) ≤ t := by
    refine abs_le_of_sq_le_sq' ?_ ht |>.2
    rw [mul_pow, Real.sq_sqrt (normSqVec_nonneg _)]; exact h3
  refine ⟨h4, (le_div_iff₀' hgt).2 h4, (div_le_iff₀ hgt).2 ?_⟩
  nlinarith

/-- For a unit vector `u` with real overlap `x = u_s`: `‖(1-|s⟩⟨s|)u‖² = 1 - x²` and `‖u - |s⟩‖² = 2(1 - x)`. -/
theorem normSqVec_of_overlap {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → ℂ} {s : ι} {x : ℝ} (hus : u s = x) (h1 : normSqVec u = 1) :
    normSqVec (offPart s u) = 1 - x ^ 2 ∧ normSqVec (u - ket s) = 2 * (1 - x) := by
  have h2 : normSqVec u = x ^ 2 + ∑ i ∈ Finset.univ.erase s, ‖u i‖ ^ 2 := by
    unfold normSqVec
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), hus, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h3 : normSqVec (offPart s u) = ∑ i ∈ Finset.univ.erase s, ‖u i‖ ^ 2 := by
    unfold normSqVec
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), offPart, ite_eq_left rfl, norm_zero, zero_pow two_ne_zero, zero_add]
    exact Finset.sum_congr rfl fun i hi => by rw [offPart, ite_eq_right (Finset.ne_of_mem_erase hi)]
  have h4 : normSqVec (u - ket s) = (1 - x) ^ 2 + ∑ i ∈ Finset.univ.erase s, ‖u i‖ ^ 2 := by
    unfold normSqVec
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), Pi.sub_apply, hus, ket, Pi.single_eq_same, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i hi => by rw [Pi.sub_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), sub_zero]
  constructor
  · rw [h3]; linarith
  · rw [h4]; linarith [show (1 - x) ^ 2 = 1 - 2 * x + x ^ 2 by ring]

/-- Lines 994-1000: `‖(U_I - 1)|s⟩‖² = 2(1 - ⟨s|U_I|s⟩) ≤ 2(1 - ⟨s|U_I|s⟩²) = 2‖(1 - |s⟩⟨s|)U_I|s⟩‖² ≤ 8 g²`, with `0 ≤ ⟨s|U_I|s⟩ ≤ 1`. -/
theorem normSqVec_rotU_sub_le (hm : 1 ≤ m) (ht : 0 ≤ t) (hg0 : 0 < g) (hg2 : g ≤ 1 / 2) (htg : t ≤ g ^ 2)
    (hg : ∀ s s' : SignVec m, s' ≠ s → g ≤ |signDot s' v - signDot s v|) (s : SignVec m) :
    ∃ x : ℝ, rotU v t s s = x ∧ 0 ≤ x ∧ x ≤ 1 ∧ normSqVec ((rotU v t - 1) *ᵥ ket s) = 2 * (1 - x) ∧ 2 * (1 - x) ≤ 2 * (1 - x ^ 2) ∧
      2 * (1 - x ^ 2) = 2 * normSqVec (offPart s (rotU v t *ᵥ ket s)) ∧ 2 * normSqVec (offPart s (rotU v t *ᵥ ket s)) ≤ 8 * g ^ 2 := by
  obtain ⟨x, hx0, hx⟩ := rotU_diag_nonneg v t s
  obtain ⟨-, h5, h6⟩ := sqrt_offPart_rotU_le hm ht hg0 hg2 htg hg s
  have hus : (rotU v t *ᵥ ket s) s = x := by rw [ket, mulVec_single_one, col_apply]; exact hx
  obtain ⟨h1, h2⟩ := normSqVec_of_overlap hus (normSqVec_rotU v t s)
  have h4 := normSqVec_nonneg (offPart s (rotU v t *ᵥ ket s))
  have h7 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h5.trans h6) 2
  rw [Real.sq_sqrt h4] at h7
  have hx1 : x ≤ 1 := by rw [h1] at h4; exact (abs_le_one_iff_mul_self_le_one.2 (by linarith [sq x]) |> abs_le.1).2
  refine ⟨x, hx, hx0, hx1, ?_, ?_, by rw [h1], ?_⟩
  · rw [sub_mulVec, one_mulVec, h2]
  · have := mul_le_of_le_one_left hx0 hx1
    rw [sq]; linarith
  · rw [mul_pow] at h7; linarith

theorem norm_le_sqrt_sum_normSqVec {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ‖A‖ ≤ √(∑ s, normSqVec (A *ᵥ ket s)) := by
  refine (l2_opNorm_le_frobenius_norm A).trans (le_of_eq ?_)
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold normSqVec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ket, mulVec_single_one, Real.rpow_two]; rfl

/-- `‖U_I - 1‖ ≤ (∑_s ‖(U_I - 1)|s⟩‖²)^{1/2} ≤ (2^m · 8 g²)^{1/2}` on `𝓚_m`, lines 1001-1004. -/
theorem norm_rotU_sub_one_le_sqrt (hm : 1 ≤ m) (ht : 0 ≤ t) (hg0 : 0 < g) (hg2 : g ≤ 1 / 2) (htg : t ≤ g ^ 2)
    (hg : ∀ s s' : SignVec m, s' ≠ s → g ≤ |signDot s' v - signDot s v|) : ‖rotU v t - 1‖ ≤ √(2 ^ m * (8 * g ^ 2)) := by
  refine (norm_le_sqrt_sum_normSqVec _).trans (Real.sqrt_le_sqrt ?_)
  refine (Finset.sum_le_card_nsmul _ _ (8 * g ^ 2) fun s _ => ?_).trans (le_of_eq ?_)
  · obtain ⟨x, -, -, -, h1, h2, h3, h4⟩ := normSqVec_rotU_sub_le hm ht hg0 hg2 htg hg s
    rw [h1]; exact h2.trans (h3.le.trans h4)
  · simp

end bounds

end SpinCorrelations

end
