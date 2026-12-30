module

public import SpinCorrelations.Definitions

/-! # Elementary estimates on fields: the hypothesis of the doublet lemma, signed sums of powers of two -/

@[expose] public section

namespace SpinCorrelations

open Finset

/-- `|s·v| ≤ ∑ |v_i|` for a sign vector `s` (line 698). -/
theorem abs_signDot_le_sum {m : ℕ} (s : SignVec m) (v : Fin m → ℝ) :
    |signDot s v| ≤ ∑ i, |v i| := by
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => ?_)
  rw [abs_mul]
  cases s i <;> simp [spin]

/-- Lines 694-701. If `|v_j| ≤ qT/(4m)` for all `j`, then `|s·v| ≤ qT/4` for every sign vector `s`,
in particular for each `s^j`; and this is at most `qt` as soon as `t ≥ T/4`. -/
theorem abs_signDot_le_of_field_event {m : ℕ} {v : Fin m → ℝ} {q T t : ℝ} (hq : 0 ≤ q) (hT : 0 ≤ T)
    (hv : ∀ j, |v j| ≤ q * T / (4 * m)) (ht : T / 4 ≤ t) (s : SignVec m) :
    |signDot s v| ≤ q * T / 4 ∧ q * T / 4 ≤ q * t := by
  constructor
  · refine (abs_signDot_le_sum s v).trans ((sum_le_sum fun i _ => hv i).trans ?_)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp; positivity
    · have : (m : ℝ) ≠ 0 := by positivity
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply le_of_eq; field_simp
  · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ht hq

/-- Lines 705-714. At the fields `h_x = M 2^x`, `x = 1, …, n`, the energies `∑ h_x σ_x` of two different
configurations differ by at least `4M`. (Site `x` of the paper has value `x - 1`.) -/
theorem four_mul_le_abs_energy_sub {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {σ τ : Config n} (h : σ ≠ τ) :
    4 * M ≤ |∑ x : Fin n, M * 2 ^ ((x : ℕ) + 1) * (spin (σ x) : ℝ) -
      ∑ x : Fin n, M * 2 ^ ((x : ℕ) + 1) * (spin (τ x) : ℝ)| := by
  have key : ∀ (n : ℕ) (σ τ : Config n), σ ≠ τ →
      (4 : ℤ) ≤ |∑ x : Fin n, 2 ^ ((x : ℕ) + 1) * (spin (σ x) - spin (τ x))| := by
    intro n
    -- the sum is `4` times an integer combination with coefficients in `{-1,0,1}` of powers of two
    induction n with
    | zero => intro σ τ h; exact absurd (Subsingleton.elim _ _) h
    | succ n ih =>
      intro σ τ h
      rw [Fin.sum_univ_castSucc]
      set A := ∑ x : Fin n, (2 : ℤ) ^ (((Fin.castSucc x : Fin (n + 1)) : ℕ) + 1) *
        (spin (σ x.castSucc) - spin (τ x.castSucc)) with hA
      have hb : |A| ≤ 2 ^ (n + 2) - 4 := by
        have h1 : ∀ (k : ℕ) (a : Fin k → ℤ), (∀ x, |a x| ≤ 2) →
            |∑ x : Fin k, (2 : ℤ) ^ ((x : ℕ) + 1) * a x| ≤ 2 ^ (k + 2) - 4 := by
          intro k
          induction k with
          | zero => intro a _; simp
          | succ k ihk =>
            intro a ha
            rw [Fin.sum_univ_castSucc]
            have h2 := ihk (fun x => a x.castSucc) fun x => ha _
            have h3 := ha (Fin.last k)
            simp only [Fin.val_castSucc, Fin.val_last]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (k + 1))]
            have h4 : (2 : ℤ) ^ (k + 1) * |a (Fin.last k)| ≤ 2 ^ (k + 1) * 2 :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
            have e : (2 : ℤ) ^ (k + 1 + 2) = 2 ^ (k + 2) + 2 ^ (k + 1) * 2 := by ring
            linarith
        exact h1 n _ fun x => by cases σ x.castSucc <;> cases τ x.castSucc <;> simp [spin]
      by_cases hl : σ (Fin.last n) = τ (Fin.last n)
      · have h' : (fun x : Fin n => σ x.castSucc) ≠ fun x => τ x.castSucc := by
          intro he
          apply h
          funext x
          refine Fin.lastCases hl (fun y => congrFun he y) x
        simpa [hl, hA] using ih _ _ h'
      · have hd : |spin (σ (Fin.last n)) - spin (τ (Fin.last n))| = 2 := by
          revert hl
          cases σ (Fin.last n) <;> cases τ (Fin.last n) <;> simp [spin]
        have h5 : |(2 : ℤ) ^ (n + 1) * (spin (σ (Fin.last n)) - spin (τ (Fin.last n)))| = 2 ^ (n + 2) := by
          rw [abs_mul, hd, abs_of_pos (by positivity)]; ring
        have h6 := abs_sub_abs_le_abs_add
          ((2 : ℤ) ^ (n + 1) * (spin (σ (Fin.last n)) - spin (τ (Fin.last n)))) A
        rw [h5, add_comm _ A] at h6
        simp only [Fin.val_last]
        linarith
  have e : ∑ x : Fin n, M * 2 ^ ((x : ℕ) + 1) * (spin (σ x) : ℝ) -
      ∑ x : Fin n, M * 2 ^ ((x : ℕ) + 1) * (spin (τ x) : ℝ) =
      M * ((∑ x : Fin n, 2 ^ ((x : ℕ) + 1) * (spin (σ x) - spin (τ x)) : ℤ) : ℝ) := by
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e, abs_mul, abs_of_nonneg hM, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hM
  rw [← Int.cast_abs]
  exact_mod_cast key n σ τ h

end SpinCorrelations

end
