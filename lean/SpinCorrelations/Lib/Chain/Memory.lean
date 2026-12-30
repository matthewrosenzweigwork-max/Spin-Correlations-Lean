module

public import SpinCorrelations.Lib.Chain.Moves
public import SpinCorrelations.Lib.Chain.MemorySeries
public import SpinCorrelations.Lib.Chain.TimeEvolution
public import SpinCorrelations.Lib.Chain.WordCount

/-! # Spin memory (lines 1692-1712), for every word family -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- `P_x = ∑_{I ∋ x} P_I`, the sum over the word intervals (`m ≥ 8`) containing `x`; an interval is given by `m` and the number `a` of
sites to its left (line 1692). -/
noncomputable def wordProjSum (x : Fin n) : Op n :=
  ∑ p ∈ Finset.range n ×ˢ Finset.range n,
    if h : 8 ≤ p.1 ∧ p.2 + wordLen p.1 ≤ n ∧ x ∈ block n p.2 (wordLen p.1) then wordProjAt n p.1 p.2 h.2.1 else 0

open Classical in
/-- Lines 1692-1694: `P_x` is an orthogonal projection; it is diagonal, with entry one exactly at the configurations with
a word on an interval containing `x`. -/
theorem wordProjSum_eq (x : Fin n) :
    wordProjSum x = diagonal (fun σ => if InWord σ x then (1 : ℂ) else 0) ∧
      (wordProjSum x).IsHermitian ∧ wordProjSum x * wordProjSum x = wordProjSum x := by
  have key : wordProjSum x = diagonal (fun σ => if InWord σ x then (1 : ℂ) else 0) := by
    have h1 : ∀ p : ℕ × ℕ, (if h : 8 ≤ p.1 ∧ p.2 + wordLen p.1 ≤ n ∧ x ∈ block n p.2 (wordLen p.1) then
        wordProjAt n p.1 p.2 h.2.1 else 0) = diagonal fun σ : Config n => if ∃ h : 8 ≤ p.1 ∧ p.2 + wordLen p.1 ≤ n ∧
          x ∈ block n p.2 (wordLen p.1), HasWord p.1 p.2 h.2.1 σ then (1 : ℂ) else 0 := by
      intro p
      by_cases h : 8 ≤ p.1 ∧ p.2 + wordLen p.1 ≤ n ∧ x ∈ block n p.2 (wordLen p.1)
      · rw [dite_eq_left h, wordProjAt_eq_diagonal.1]
        congr 1
        funext σ
        by_cases hw : HasWord p.1 p.2 h.2.1 σ
        · rw [ite_eq_left hw, ite_eq_left ⟨h, hw⟩]
        · rw [ite_eq_right hw, ite_eq_right fun ⟨_, hw'⟩ => hw hw']
      · rw [dite_eq_right h]
        ext σ τ
        rw [diagonal_apply]
        split_ifs with h1 h2
        · exact absurd h2.1 h
        · rfl
        · rfl
    unfold wordProjSum
    simp only [h1]
    ext σ τ
    rw [Matrix.sum_apply]
    by_cases hst : σ = τ
    · subst hst
      simp only [diagonal_apply_eq]
      by_cases hw : InWord σ x
      · rw [ite_eq_left hw]
        obtain ⟨m, a, h, hm, hw, hx⟩ := hw
        have hmem : (m, a) ∈ Finset.range n ×ˢ Finset.range n := by
          have : wordLen m = 4 * m + 10 := rfl
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          simp only
          omega
        rw [Finset.sum_eq_single_of_mem (m, a) hmem]
        · exact ite_eq_left ⟨⟨hm, h, hx⟩, hw⟩
        · rintro ⟨m', a'⟩ - hne
          refine ite_eq_right fun ⟨h', hw'⟩ => hne ?_
          have := hw'.unique hw (Finset.not_disjoint_iff.2 ⟨x, h'.2.2, hx⟩)
          exact Prod.ext this.1 this.2
      · rw [ite_eq_right hw]
        exact Finset.sum_eq_zero fun p _ => ite_eq_right fun ⟨h, hw'⟩ => hw ⟨p.1, p.2, h.2.1, h.1, hw', h.2.2⟩
    · simp [hst]
  refine ⟨key, ?_, ?_⟩
  · rw [key, Matrix.IsHermitian, diagonal_conjTranspose]
    congr 1
    funext σ
    simp only [Pi.star_apply]
    split_ifs <;> simp
  · rw [key, diagonal_mul_diagonal]
    congr 1
    funext σ
    split_ifs <;> simp

/-- Line 1694, for every word family: `P_x` commutes with `Z_x` and with `H_n`. -/
theorem commute_wordProjSum (F : WordFamily) (γ : ℝ) (ω : Disorder n) (x : Fin n) :
    Commute (wordProjSum x) (pauliZ x) ∧ Commute (wordProjSum x) (hamiltonian F.toW γ ω) := by
  refine ⟨?_, ?_⟩
  · rw [(wordProjSum_eq x).1]; exact commute_diagonal _ _
  · refine Commute.sum_left _ _ _ fun p _ => ?_
    split_ifs with h
    · exact commute_wordProjAt_hamiltonian F γ ω
    · exact Commute.zero_left _

/-- Lines 1695-1696, for every word family: on the range of `1 - P_x` every term that could change the spin at `x` vanishes, so
`Z_x (1 - P_x)` commutes with `H_n`. -/
theorem commute_pauliZ_mul (F : WordFamily) (γ : ℝ) (ω : Disorder n) (x : Fin n) :
    Commute (pauliZ x * (1 - wordProjSum x)) (hamiltonian F.toW γ ω) := by
  classical
  have h1 : pauliZ x * (1 - wordProjSum x) =
      diagonal fun σ : Config n => if InWord σ x then (0 : ℂ) else ((spin (σ x) : ℤ) : ℂ) := by
    rw [(wordProjSum_eq x).1, ← diagonal_one, diagonal_sub, pauliZ, diagonal_mul_diagonal]
    congr 1
    funext σ
    split_ifs <;> simp
  rw [h1]
  refine commute_diagonal_of_mem (F.hamiltonian_mem_invariant (fun m a h σ τ hm hw => ?_) γ ω)
  by_cases h2 : InWord σ x
  · rw [ite_eq_left h2, ite_eq_left ((hw.inWord_iff x).1 h2)]
  · rw [ite_eq_right h2, ite_eq_right fun h => h2 ((hw.inWord_iff x).2 h), hw.apply_eq hm h2]

theorem pauliZ_mul_self (x : Fin n) : pauliZ x * pauliZ x = 1 := by
  rw [pauliZ, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext σ
  cases σ x <;> simp [spin]

theorem pauliZ_isHermitian (x : Fin n) : (pauliZ x).IsHermitian := by
  rw [pauliZ, Matrix.IsHermitian, diagonal_conjTranspose]
  congr 1
  funext σ
  simp

/-- Lines 1696-1705, for every word family: `tr(τ_t(Z_x) Z_x) = tr(1 - P_x) + tr(P_x τ_t(Z_x) Z_x P_x) ≥ 2^n - 2 tr P_x`, and the
trace is real. -/
theorem trace_heisenberg_pauliZ (F : WordFamily) (γ : ℝ) (ω : Disorder n) (t : ℝ) (x : Fin n) :
    trace (heisenberg (hamiltonian F.toW γ ω) t (pauliZ x) * pauliZ x) = trace (1 - wordProjSum x) +
        trace (wordProjSum x * (heisenberg (hamiltonian F.toW γ ω) t (pauliZ x) * pauliZ x) * wordProjSum x) ∧
      (trace (heisenberg (hamiltonian F.toW γ ω) t (pauliZ x) * pauliZ x)).im = 0 ∧
        (2 : ℝ) ^ n - 2 * (trace (wordProjSum x)).re ≤
          (trace (heisenberg (hamiltonian F.toW γ ω) t (pauliZ x) * pauliZ x)).re := by
  classical
  set H := hamiltonian F.toW γ ω with hHdef
  have hH : H.IsHermitian := (F.hamiltonian_isRealSymm γ ω).isHermitian
  set Z := pauliZ x with hZ
  set P := wordProjSum x with hP
  set T := heisenberg H t Z with hT
  obtain ⟨hPd, hPh, hPP⟩ := wordProjSum_eq x
  obtain ⟨hPZ, hPH⟩ := commute_wordProjSum F γ ω x
  rw [← hP] at hPd hPh hPP hPZ hPH
  rw [← hZ] at hPZ
  have h1 : T = Z * (1 - P) + T * P := by
    have e : Z = Z * (1 - P) + Z * P := by noncomm_ring
    have e2 : heisenberg H t (Z * (1 - P)) = Z * (1 - P) := heisenberg_of_commute (commute_pauliZ_mul F γ ω x) t
    conv_lhs => rw [hT, e, heisenberg_add, e2, heisenberg_mul_of_commute hPH]
  have h2 : trace (T * Z) = trace (1 - P) + trace (P * (T * Z) * P) := by
    conv_lhs => rw [h1, Matrix.add_mul, trace_add]
    congr 1
    · rw [trace_mul_comm, ← Matrix.mul_assoc, pauliZ_mul_self, Matrix.one_mul]
    · rw [trace_mul_comm (P * (T * Z)) P, ← Matrix.mul_assoc, hPP, trace_mul_comm P, Matrix.mul_assoc T P Z,
        hPZ.eq, Matrix.mul_assoc]
  have hTn : ‖T * Z‖ ≤ 1 := by
    calc ‖T * Z‖ ≤ ‖T‖ * ‖Z‖ := l2_opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul ((norm_heisenberg_le hH t Z).trans (norm_pauliZ_le x)) (norm_pauliZ_le x)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hreal : (trace (T * Z)).im = 0 := by
    refine Complex.conj_eq_iff_im.1 ?_
    change star (trace (T * Z)) = _
    rw [← trace_conjTranspose, conjTranspose_mul, hT, conjTranspose_heisenberg hH, (pauliZ_isHermitian x).eq,
      trace_mul_comm]
  refine ⟨h2, hreal, ?_⟩
  -- the second trace is bounded by the trace of `P`
  have h3 : trace (P * (T * Z) * P) = ∑ σ, (T * Z) σ σ * (if InWord σ x then (1 : ℂ) else 0) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hPP, trace_mul_comm, hPd]
    unfold Matrix.trace
    exact Finset.sum_congr rfl fun σ _ => by rw [Matrix.diag_apply, mul_diagonal]
  have h4 : trace P = ∑ σ : Config n, (if InWord σ x then (1 : ℂ) else 0) := by
    rw [hPd, trace_diagonal]
  have h5 : ‖trace (P * (T * Z) * P)‖ ≤ (trace P).re := by
    rw [h3, h4, Complex.re_sum]
    refine norm_sum_le_of_le _ fun σ _ => ?_
    split_ifs
    · rw [mul_one, Complex.one_re]; exact (norm_apply_le_l2 _ _ _).trans hTn
    · simp
  have h6 : (trace (1 - P)).re = (2 : ℝ) ^ n - (trace P).re := by
    rw [trace_sub, trace_one, Complex.sub_re]
    congr 1
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Complex.natCast_re]
    push_cast
    rfl
  rw [h2, Complex.add_re, h6]
  have := (abs_le.1 (Complex.abs_re_le_norm (trace (P * (T * Z) * P)))).1
  linarith

/-- The sites of a block as an embedding. -/
def blockEmb {m a : ℕ} (h : a + wordLen m ≤ n) : Fin (wordLen m) ↪ Fin n where
  toFun i := ⟨a + i, by omega⟩
  inj' i j hij := Fin.ext (by have := congrArg Fin.val hij; simp only at this; omega)

/-- Lines 1705-1710: `2^{-n} tr P_I = 2^{m-k_m}`. -/
theorem trace_wordProjAt {m a : ℕ} (h : a + wordLen m ≤ n) :
    ((2 : ℝ) ^ n)⁻¹ * (trace (wordProjAt n m a h)).re = (2 : ℝ) ^ ((m : ℤ) - (wordLen m : ℤ)) := by
  classical
  have h1 : trace (wordProjAt n m a h) = ((2 ^ m * 2 ^ (n - wordLen m) : ℕ) : ℂ) := by
    rw [wordProjAt_eq_diagonal.1, trace_diagonal, Finset.sum_boole]
    congr 1
    have h2 := card_word_config (blockEmb h)
    rw [Fintype.card_fin] at h2
    rw [← h2, ← Nat.card_eq_fintype_card, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rfl
  rw [h1, Complex.natCast_re, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  have h3 : (2 : ℝ) ^ n = 2 ^ (n - wordLen m) * 2 ^ wordLen m := by
    rw [← pow_add]; congr 1; omega
  rw [h3]
  push_cast
  field_simp

/-- Lines 1705-1712: `2^{-n} tr P_x ≤ ∑_{m ≥ 8} k_m 2^{m-k_m}`, since `2^{-n} tr P_I = 2^{m-k_m}` and at most `k_m` intervals of
length `k_m` contain `x`. -/
theorem trace_wordProjSum_le (x : Fin n) : ((2 : ℝ) ^ n)⁻¹ * (trace (wordProjSum x)).re ≤
    ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ)) := by
  classical
  let f : ℕ → ℝ := fun m => (wordLen m : ℝ) * (2 : ℝ) ^ ((m : ℤ) - (wordLen m : ℤ))
  have h1 : ((2 : ℝ) ^ n)⁻¹ * (trace (wordProjSum x)).re =
      ∑ m ∈ Finset.range n, ∑ a ∈ Finset.range n,
        if 8 ≤ m ∧ a + wordLen m ≤ n ∧ x ∈ block n a (wordLen m) then (2 : ℝ) ^ ((m : ℤ) - (wordLen m : ℤ)) else 0 := by
    rw [wordProjSum, trace_sum, Complex.re_sum, Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases h : 8 ≤ m ∧ a + wordLen m ≤ n ∧ x ∈ block n a (wordLen m)
    · rw [dite_eq_left h, ite_eq_left h, trace_wordProjAt]
    · rw [dite_eq_right h, ite_eq_right h, trace_zero, Complex.zero_re, mul_zero]
  have h2 : ∀ m, (∑ a ∈ Finset.range n,
      if 8 ≤ m ∧ a + wordLen m ≤ n ∧ x ∈ block n a (wordLen m) then (2 : ℝ) ^ ((m : ℤ) - (wordLen m : ℤ)) else 0) ≤
        if 8 ≤ m then f m else 0 := by
    intro m
    by_cases hm : 8 ≤ m
    · rw [ite_eq_left hm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hsub : (Finset.range n).filter (fun a => 8 ≤ m ∧ a + wordLen m ≤ n ∧ x ∈ block n a (wordLen m)) ⊆
          Finset.Ico (x + 1 - wordLen m) (x + 1) := by
        intro a ha
        have := (Finset.mem_filter.1 ha).2.2.2
        rw [mem_block] at this
        rw [Finset.mem_Ico]
        omega
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hc
      exact_mod_cast hc.trans (by omega)
    · rw [ite_eq_right hm]
      exact (Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hm h.1).le
  rw [h1]
  refine (Finset.sum_le_sum fun m _ => h2 m).trans ?_
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  exact hasSum_memory.1.summable.sum_le_tsum _ fun m _ => memory_term_nonneg m

/-- (5.1) for every word family. -/
theorem memory_family (F : WordFamily) (γ : ℝ) (ω : Disorder n) (t : ℝ) (x : Fin n) :
    (trace (heisenberg (hamiltonian F.toW γ ω) t (pauliZ x) * pauliZ x)).im = 0 ∧
      1 - 2 * ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ)) ≤
        ((2 : ℝ) ^ n)⁻¹ * (trace (heisenberg (hamiltonian F.toW γ ω) t (pauliZ x) * pauliZ x)).re := by
  obtain ⟨-, h1, h2⟩ := trace_heisenberg_pauliZ F γ ω t x
  refine ⟨h1, ?_⟩
  have h3 := trace_wordProjSum_le x
  have h4 : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  have h5 := mul_le_mul_of_nonneg_left h2 h4.le
  have h6 : ((2 : ℝ) ^ n)⁻¹ * 2 ^ n = 1 := inv_mul_cancel₀ (by positivity)
  calc _ ≤ 1 - 2 * (((2 : ℝ) ^ n)⁻¹ * (trace (wordProjSum x)).re) := by linarith
    _ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n - 2 * (trace (wordProjSum x)).re) := by rw [mul_sub, h6]; ring
    _ ≤ _ := h5

end SpinCorrelations

end
