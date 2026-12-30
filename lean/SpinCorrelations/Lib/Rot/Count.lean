module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

/-! Counting intervals of a given length. -/

@[expose] public section

namespace SpinCorrelations

variable {n : ℕ}

theorem Interval.mem_sites {I : Interval n} {x : Fin n} :
    x ∈ I.sites ↔ (I.first : ℕ) ≤ x ∧ (x : ℕ) ≤ I.last := by
  rw [Interval.sites, Finset.mem_Icc]
  exact Iff.rfl

theorem Interval.first_mem_sites (I : Interval n) : I.first ∈ I.sites :=
  Finset.left_mem_Icc.2 I.le

theorem Interval.last_mem_sites (I : Interval n) : I.last ∈ I.sites :=
  Finset.right_mem_Icc.2 I.le

theorem Interval.last_eq (I : Interval n) : (I.last : ℕ) + 1 = I.first + I.len := by
  have : (I.first : ℕ) ≤ I.last := I.le
  simp only [Interval.len]; omega

theorem Interval.len_pos (I : Interval n) : 0 < I.len := Nat.succ_pos _

theorem Interval.len_le (I : Interval n) : I.len ≤ n := by
  have := I.last_eq; have := I.last.2; omega

theorem Interval.sites_subset {I J : Interval n} :
    I.sites ⊆ J.sites ↔ (J.first : ℕ) ≤ I.first ∧ (I.last : ℕ) ≤ J.last := by
  constructor
  · intro h
    exact ⟨(Interval.mem_sites.1 (h I.first_mem_sites)).1,
      (Interval.mem_sites.1 (h I.last_mem_sites)).2⟩
  · intro h x hx
    rw [Interval.mem_sites] at hx ⊢
    omega

/-- Two intervals with the same first site and the same length are equal. -/
theorem Interval.ext_first_len {I J : Interval n} (h : (I.first : ℕ) = J.first)
    (h' : I.len = J.len) : I = J := by
  have := I.last_eq; have := J.last_eq
  exact Interval.ext (Fin.ext h) (Fin.ext (by omega))

/-- Two intervals with a common site. -/
theorem Interval.not_disjoint_iff {I J : Interval n} :
    ¬Disjoint I.sites J.sites ↔ (I.first : ℕ) ≤ J.last ∧ (J.first : ℕ) ≤ I.last := by
  have hI : (I.first : ℕ) ≤ I.last := I.le
  have hJ : (J.first : ℕ) ≤ J.last := J.le
  rw [Finset.not_disjoint_iff]
  constructor
  · rintro ⟨x, hx, hx'⟩
    rw [Interval.mem_sites] at hx hx'
    omega
  · intro h
    rcases le_total (I.first : ℕ) J.first with h1 | h1
    · exact ⟨J.first, Interval.mem_sites.2 ⟨h1, h.2⟩, J.first_mem_sites⟩
    · exact ⟨I.first, I.first_mem_sites, Interval.mem_sites.2 ⟨h1, h.1⟩⟩

/-- Line 381: at most `j` intervals of length `j` contain a given site. -/
theorem card_intervals_mem_le (x : Fin n) (j : ℕ) :
    (Finset.univ.filter fun I : Interval n => I.len = j ∧ x ∈ I.sites).card ≤ j := by
  calc _ ≤ (Finset.Ioc ((x : ℕ)) (x + j)).card := by
        refine Finset.card_le_card_of_injOn (fun I => (I.first : ℕ) + j) ?_ ?_
        · intro I hI
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
            Interval.mem_sites] at hI
          have := I.last_eq
          simp only [Finset.coe_Ioc, Set.mem_Ioc]
          omega
        · intro I hI J hJ h
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hI hJ
          exact Interval.ext_first_len (by simpa using h) (hI.1.trans hJ.1.symm)
    _ = j := by simp

/-- Line 1043: an interval of `b` sites contains exactly `b - j + 1` intervals of length `j`,
for `1 ≤ j ≤ b`. -/
theorem card_intervals_subset (B : Interval n) {j : ℕ} (hj : 1 ≤ j) (hjB : j ≤ B.len) :
    (Finset.univ.filter fun I : Interval n => I.len = j ∧ I.sites ⊆ B.sites).card =
      B.len - j + 1 := by
  have hB := B.last_eq
  have hn := B.last.2
  have key : (Finset.univ.filter fun I : Interval n => I.len = j ∧ I.sites ⊆ B.sites).card =
      (Finset.Icc (B.first : ℕ) (B.first + (B.len - j))).card := by
    refine Finset.card_bij (fun I _ => (I.first : ℕ)) ?_ ?_ ?_
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Interval.sites_subset] at hI
      have := I.last_eq
      rw [Finset.mem_Icc]
      omega
    · intro I hI J hJ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI hJ
      exact Interval.ext_first_len h (hI.1.trans hJ.1.symm)
    · intro a ha
      rw [Finset.mem_Icc] at ha
      refine ⟨⟨⟨a, by omega⟩, ⟨a + j - 1, by omega⟩, by simp only [Fin.mk_le_mk]; omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Interval.sites_subset, Interval.len]
      omega
  rw [key, Nat.card_Icc]
  omega

/-- The sum of a function of the length over the intervals containing `x`, grouped by length. -/
theorem sum_intervals_mem_le (x : Fin n) (s : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ j ∈ s, 0 ≤ f j) :
    ∑ I : Interval n with x ∈ I.sites ∧ I.len ∈ s, f I.len ≤ ∑ j ∈ s, (j : ℝ) * f j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Interval.len) (t := s) (by simp)]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f j) (by simp +contextual)]
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf j hj)
  refine le_trans ?_ (Nat.cast_le.2 (card_intervals_mem_le x j))
  refine Nat.cast_le.2 (Finset.card_le_card ?_)
  intro I
  simp +contextual

/-- The same with an infinite series as a bound. -/
theorem sum_intervals_mem_le_tsum (x : Fin n) (p : Interval n → Prop) [DecidablePred p] {f : ℕ → ℝ}
    (hf : ∀ j, 0 ≤ f j) (hs : Summable fun j : ℕ => (j : ℝ) * f j) :
    ∑ I : Interval n with x ∈ I.sites ∧ p I, f I.len ≤ ∑' j : ℕ, (j : ℝ) * f j := by
  calc _ ≤ ∑ I : Interval n with x ∈ I.sites ∧ I.len ∈ Finset.range (n + 1), f I.len := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hf _
        intro I hI
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hI ⊢
        exact ⟨hI.1, Nat.lt_succ_of_le I.len_le⟩
    _ ≤ _ := sum_intervals_mem_le x _ fun j _ => hf j
    _ ≤ _ := hs.sum_le_tsum _ fun j _ => mul_nonneg (Nat.cast_nonneg j) (hf j)

end SpinCorrelations
