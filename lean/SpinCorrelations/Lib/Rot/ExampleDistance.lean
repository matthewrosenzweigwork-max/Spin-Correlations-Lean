module

public import SpinCorrelations.Lib.Rot.ExampleLimit
public import SpinCorrelations.Lib.Chain.EigenBasics
public import SpinCorrelations.Definitions

/-! No bound by a function of the distance of the supports that tends to zero (lines 1197-1201). -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

/-- For `m ≥ d + 8` and at least two intervals the supports of `A_n`, `B_n` have distance exactly `d + 13`. -/
theorem siteDist_example {n m d : ℕ} (hd : 1 ≤ d) (hm : d + 8 ≤ m) (hn : 2 ≤ exampleCount n m d) :
    siteDist (Finset.univ.image (exampleX n m d)) (Finset.univ.image (exampleY n m d)) = d + 13 := by
  obtain ⟨-, -, -, h4, -⟩ := example_intervals (n := n) (m := m) hd (by omega) (by omega)
  have hx : ∀ i, (exampleX n m d i : ℕ) = i * (wordLen m + d) + 5 := fun _ => rfl
  have hy : ∀ i, (exampleY n m d i : ℕ) = i * (wordLen m + d) + (4 * m + 2) := fun _ => rfl
  have hk : wordLen m = 4 * m + 10 := rfl
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ?_ ?_)
  · have h := h4 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨1, by omega⟩), _, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩), by rw [h]; omega⟩
  · exact ⟨_, _, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩), _, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩), rfl⟩
  · rintro δ ⟨x, hx', y, hy', rfl⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy'
    rw [hx, hy]
    rcases le_or_gt (i : ℕ) j with h | h
    · have := Nat.mul_le_mul_right (wordLen m + d) h
      omega
    · have := Nat.mul_le_mul_right (wordLen m + d) (show (j : ℕ) + 1 ≤ i from h)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega

/-- Lines 1197-1201: if `E max_ψ |Cov_ψ(A,B)| ≤ f(dist(S,T))` for all `n`, all disjoint nonempty supports and all contractions, then `f(δ) ≥ 1` for all
`δ ≥ 14`: take the example with `d = δ - 13`. For every bridge weight `b`, so for every `λ`. -/
theorem one_le_of_distance_bound (b : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → ∀ S T : Finset (Fin n), S.Nonempty → T.Nonempty → Disjoint S T → ∀ A B : Op n, SupportedIn S A → SupportedIn T B →
      ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian (allWords b).toW γ ω) (ψ ω)) →
        ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤ ENNReal.ofReal (f (siteDist S T))) {δ : ℕ} (hδ : 14 ≤ δ) : 1 ≤ f δ := by
  obtain ⟨d, rfl⟩ : ∃ d, δ = d + 13 := ⟨δ - 13, by omega⟩
  have hd : 1 ≤ d := by omega
  have hm : 8 ≤ d + 8 := by omega
  have hmd : d ≤ 4 * (d + 8) - 4 := by omega
  choose ψ hψ using fun (n : ℕ) (ω : Disorder n) => exists_isEigenbasis_aux ((allWords b).hamiltonian_isRealSymm γ ω).isHermitian
  have h1 := (tendsto_example b hγ hγ8 hd hm hmd).1 ψ hψ
  have hM : Tendsto (fun n => exampleCount n (d + 8) d) atTop atTop := Nat.tendsto_div_const_atTop (by unfold wordLen; omega)
  have h2 : (1 : ENNReal) ≤ ENNReal.ofReal (f (d + 13)) := by
    refine le_of_tendsto h1 ?_
    filter_upwards [hM.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hn hn1
    have h3 := siteDist_example hd le_rfl hn
    obtain ⟨-, -, -, -, h5⟩ := example_intervals (n := n) hd hm hmd
    have hne : (Finset.univ : Finset (Fin (exampleCount n (d + 8) d))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [← h3]
    refine hf n hn1 _ _ (hne.image _) (hne.image _) (Finset.disjoint_left.2 fun x hx hy => ?_) _ _ (prod_pauliZ _).1 (prod_pauliZ _).1
      (prod_pauliZ _).2 (prod_pauliZ _).2 (ψ n) (hψ n)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hy
    have := h5 i j
    rw [hj, sub_self] at this
    simp at this
  exact ENNReal.one_le_ofReal.1 h2

/-- So there is no such `f` with `f(δ) → 0`. -/
theorem not_exists_distance_bound (b : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ¬ ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ S T : Finset (Fin n), S.Nonempty → T.Nonempty → Disjoint S T → ∀ A B : Op n, SupportedIn S A → SupportedIn T B →
        ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian (allWords b).toW γ ω) (ψ ω)) →
          ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤ ENNReal.ofReal (f (siteDist S T)) := by
  rintro ⟨f, h0, hf⟩
  exact absurd (ge_of_tendsto h0 ((eventually_ge_atTop 14).mono fun δ hδ => one_le_of_distance_bound b hγ hγ8 hf hδ)) (by norm_num)

end SpinCorrelations

end
