module

public import SpinCorrelations.Lib.Rot.Instance

/-! Section 3 for word families without bridges: what `mainW 0` and `fastW 0` need, with the same constants (lines 1836-1838). -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} (F : WordFamily) {γ : ℝ}

/-- Lines 1837-1838, for every word family without bridges: `0 ≤ t_I = γ^{|I|} w_{|I|} ξ_I ≤ γ^{|I|}`; the events `B_I = badEvent γ I`
do not involve the `t_I` and have the printed probability; off them `‖U_I - 1‖ ≤ 3γ^{|I|/3}`; `U† H_n U` is diagonal; and all conclusions of DHH
Theorem 1 and the bounds printed in Section 3 hold with the constants of the main family. -/
theorem WordFamily.section_three (hb : ∀ ℓ, F.bridgeWt ℓ = 0) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (n : ℕ) :
    (∀ (ω : Disorder n) (I : Interval n), 0 ≤ F.coef γ ω I ∧ F.coef γ ω I ≤ γ ^ I.len) ∧
      (∀ I : Interval n, (disorderMeasure n).real (badEvent γ I) ≤ γ ^ ((I.len : ℝ) / 3)) ∧
      (∀ (ω : Disorder n) (I : Interval n), ω ∉ badEvent γ I → I.IsWordLength →
        ‖(F.rot γ ω).U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3)) ∧
      (∀ α : ℝ, α < 1 → DHHConclusionsFor F.toW γ α (1 / 6) 2.001 (badEvent γ) fun ω : Disorder n => (F.rot γ ω).total) ∧
      DiagonalStructureOn F.toW γ (Set.Ioo 0 1) (1 - γ)⁻¹ (fun c => ∑' j : ℕ, (j : ℝ) * γ ^ ((1 - c) * (j : ℝ)))
        (badEvent γ) fun ω : Disorder n => (F.rot γ ω).total :=
  ⟨fun ω I => F.coef_mem hγ.le ω I, fun I => prob_badEvent_le_third hγ hγ8 I, fun ω I => F.rotation_near wordRotation hγ hγ8 ω I,
    fun _ hα => F.dhhConclusionsFor wordRotation hb hγ hγ8 hα, F.diagonalStructureOn wordRotation hb hγ (by linarith)⟩

/-- Line 1837: a sum of nonnegative terms over the word sizes of a family has fewer terms than the sum over all `m ≥ 8`, so the
bounds of Section 3 hold with the same constants. -/
theorem WordFamily.tsum_size_le {f : ℕ → ℝ} (h0 : ∀ m, 0 ≤ f m) (hf : Summable fun m : {m : ℕ // 8 ≤ m} => f m) :
    Summable (fun j : {j : ℕ // F.j₀ ≤ j} => f (F.size j)) ∧
      ∑' j : {j : ℕ // F.j₀ ≤ j}, f (F.size j) ≤ ∑' m : {m : ℕ // 8 ≤ m}, f m := by
  set i : {j : ℕ // F.j₀ ≤ j} → {m : ℕ // 8 ≤ m} := fun j => ⟨F.size j, F.size_ge j j.2⟩ with hi
  have hinj : Function.Injective i := fun j j' h => Subtype.ext (F.size_inj _ _ j.2 j'.2 (congrArg Subtype.val h))
  have h1 : Summable (fun j : {j : ℕ // F.j₀ ≤ j} => f (F.size j)) := hf.comp_injective hinj
  exact ⟨h1, h1.tsum_le_tsum_of_inj i hinj (fun m _ => h0 m) (fun _ => le_rfl) hf⟩

/-- (1.5) for a family without bridges, for every choice of eigenbasis. -/
theorem WordFamily.cov_decay (hb : ∀ ℓ, F.bridgeWt ℓ = 0) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hH : ∀ ω : Disorder n, (hamiltonian F.toW γ ω).IsHermitian)
    {K : Interval n} {S T : Finset (Fin n)} (hST : OppositeSides K S T) {A B : Op n} (hA : SupportedIn S A)
    (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) (ψ : Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ ω, IsEigenbasis (hamiltonian F.toW γ ω) (ψ ω)) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
      ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤ ENNReal.ofReal (γ ^ ((K.len : ℝ) / 6)) :=
  ⟨aemeasurable_maxAbsCov hH hψ A B,
    F.lintegral_maxAbsCov_le wordRotation hb hγ hγ8 hST hA hB hA1 hB1 ψ fun ω i => (hψ ω).unit i⟩

/-- (3.26) for a family without bridges, for every choice of eigenbasis. -/
theorem WordFamily.interleaved_upper (hb : ∀ ℓ, F.bridgeWt ℓ = 0) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hH : ∀ ω : Disorder n, (hamiltonian F.toW γ ω).IsHermitian)
    {S T : Finset (Fin n)} (hST : Disjoint S T) {A B : Op n} (hA : SupportedIn S A)
    (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) (ψ : Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ ω, IsEigenbasis (hamiltonian F.toW γ ω) (ψ ω)) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
      ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
        ENNReal.ofReal (∑ p ∈ consecutivePairs S T, γ ^ ((((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) / 6)) :=
  ⟨aemeasurable_maxAbsCov hH hψ A B,
    F.lintegral_maxAbsCov_le_pairs wordRotation hb hγ hγ8 hST hA hB hA1 hB1 ψ fun ω i => (hψ ω).unit i⟩

end SpinCorrelations
