module

public import SpinCorrelations.Lib.Chain.AltWord
public import SpinCorrelations.Lib.Rot.Support
public import SpinCorrelations.Definitions

/-! # The example without a bound by the distance of the supports (lines 1202-1210, 1253) -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

section Geometry

variable {n m d : ℕ}

/-- Lines 1202-1210: the intervals `I_i` lie in the chain and are pairwise disjoint, `y_i - x_i = 4m - 3`,
`x_{i+1} - y_i = d + 13`, and the supports have distance at least `d + 1`. -/
theorem example_intervals (hd : 1 ≤ d) (hm : 8 ≤ m) (hmd : d ≤ 4 * m - 4) :
    (∀ i : Fin (exampleCount n m d), i * (wordLen m + d) + wordLen m ≤ n) ∧
      (∀ i j : Fin (exampleCount n m d), i ≠ j →
        Disjoint (block n (i * (wordLen m + d)) (wordLen m)) (block n (j * (wordLen m + d)) (wordLen m))) ∧
      (∀ i, (exampleY n m d i : ℕ) = exampleX n m d i + (4 * m - 3)) ∧
      (∀ i j : Fin (exampleCount n m d), (j : ℕ) = i + 1 →
        (exampleX n m d j : ℕ) = exampleY n m d i + (d + 13)) ∧
      ∀ i j, d + 1 ≤ (((exampleX n m d i : ℕ) : ℤ) - ((exampleY n m d j : ℕ) : ℤ)).natAbs := by
  have hk : wordLen m = 4 * m + 10 := rfl
  -- the left ends of two different intervals differ by at least `k + d`
  have hstep : ∀ i j : ℕ, i < j → i * (wordLen m + d) + (wordLen m + d) ≤ j * (wordLen m + d) := by
    intro i j hij
    have := Nat.mul_le_mul_right (wordLen m + d) (show i + 1 ≤ j from hij)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hx : ∀ i, (exampleX n m d i : ℕ) = i * (wordLen m + d) + 5 := fun _ => rfl
  have hy : ∀ i, (exampleY n m d i : ℕ) = i * (wordLen m + d) + (4 * m + 2) := fun _ => rfl
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · have := exampleSite_lt (n := n) i (o := wordLen m - 1) (by omega)
    omega
  · rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with h | h
    · exact block_disjoint_of_le (by have := hstep _ _ h; omega)
    · exact (block_disjoint_of_le (by have := hstep _ _ h; omega)).symm
  · rw [hx, hy]; omega
  · rw [hx, hy, hij, Nat.add_mul, Nat.one_mul]; omega
  · rw [hx, hy]
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · have := hstep _ _ h; omega
    · rw [h]; omega
    · have := hstep _ _ h; omega

theorem supportedIn_listProd {S : Finset (Fin n)} (L : List (Op n)) (h : ∀ A ∈ L, SupportedIn S A) :
    SupportedIn S L.prod := by
  induction L with
  | nil => exact SupportedIn.one
  | cons A L ih =>
    rw [List.prod_cons]
    exact (h A List.mem_cons_self).mul (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

theorem norm_listProd_le (L : List (Op n)) (h : ∀ A ∈ L, ‖A‖ ≤ 1) : ‖L.prod‖ ≤ 1 := by
  induction L with
  | nil =>
    rw [List.prod_nil, ← diagonal_one, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    simp
  | cons A L ih =>
    rw [List.prod_cons]
    calc _ ≤ ‖A‖ * ‖L.prod‖ := l2_opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (h A List.mem_cons_self) (ih fun B hB => h B (List.mem_cons_of_mem _ hB))
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- A product of the matrices `Z` at the sites `x_1, …, x_M` is supported at these sites and is a contraction. -/
theorem prod_pauliZ {M : ℕ} (x : Fin M → Fin n) :
    SupportedIn (Finset.univ.image x) (List.ofFn fun i => pauliZ (x i)).prod ∧
      ‖(List.ofFn fun i => pauliZ (x i)).prod‖ ≤ 1 := by
  refine ⟨supportedIn_listProd _ fun A hA => ?_, norm_listProd_le _ fun A hA => ?_⟩
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
    exact supportedIn_pauliZ (Finset.mem_image_of_mem x (Finset.mem_univ i))
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
    exact norm_pauliZ_le _

end Geometry

/-! ### The covariance in a word with alternating exterior -/

/-- The letter with offset `o` of the word `w_m(s)`, as a diagonal operator on sign vectors: `s_1` for `o = 5`, and `-s_m` for
`o = 4m + 2`, see `letterZ_five`, `letterZ_last`. -/
noncomputable def letterZ (m o : ℕ) : Matrix (SignVec m) (SignVec m) ℂ :=
  diagonal fun s => ((spin (letter m (signFun s) o) : ℤ) : ℂ)

theorem letterZ_five {m : ℕ} (hm : 1 ≤ m) :
    letterZ m 5 = diagonal fun s : SignVec m => ((spin (s ⟨0, hm⟩) : ℤ) : ℂ) := by
  unfold letterZ
  congr 1
  funext s
  rw [← word_eq_letter s ⟨5, by unfold wordLen; omega⟩]
  have := ((magnetization_word s).2 ⟨0, hm⟩).1
  exact congrArg (fun b => ((spin b : ℤ) : ℂ)) this

theorem letterZ_last {m : ℕ} (hm : 1 ≤ m) :
    letterZ m (4 * m + 2) = -diagonal fun s : SignVec m => ((spin (s ⟨m - 1, by omega⟩) : ℤ) : ℂ) := by
  unfold letterZ
  rw [diagonal_neg]
  congr 1
  funext s
  rw [← word_eq_letter s ⟨4 * m + 2, by unfold wordLen; omega⟩]
  have h1 := ((magnetization_word s).2 ⟨m - 1, by omega⟩).2
  have h2 : (⟨6 + 4 * (m - 1), by unfold wordLen; omega⟩ : Fin (wordLen m)) = ⟨4 * m + 2, by unfold wordLen; omega⟩ :=
    Fin.ext (by simp only; omega)
  simp only [h2] at h1
  rw [h1]
  cases s ⟨m - 1, by omega⟩ <;> simp [spin]

section Cov

variable {n m a : ℕ}

theorem braket_inj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (φ ψ : ι → ℂ) : braket (inj f *ᵥ φ) (inj f *ᵥ ψ) = braket φ ψ := by
  unfold braket
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, inj_conjTranspose_mul hf, one_mulVec]

/-- The covariance of operators that leave the range of `inj f` invariant. -/
theorem cov_inj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) {A B : Matrix κ κ ℂ} {A' B' : Matrix ι ι ℂ} (hA : A * inj f = inj f * A')
    (hB : B * inj f = inj f * B') (φ : ι → ℂ) : cov (inj f *ᵥ φ) A B = cov φ A' B' := by
  have h : ∀ {A : Matrix κ κ ℂ} {A' : Matrix ι ι ℂ}, A * inj f = inj f * A' → ∀ φ, A *ᵥ (inj f *ᵥ φ) = inj f *ᵥ (A' *ᵥ φ) := by
    intro A A' hA φ
    rw [mulVec_mulVec, hA, ← mulVec_mulVec]
  unfold cov
  rw [← mulVec_mulVec, h hB, h hA, h hA, braket_inj hf, braket_inj hf, braket_inj hf, mulVec_mulVec]

theorem cov_smul_smul {ι : Type*} [Fintype ι] (φ : ι → ℂ) (A B : Matrix ι ι ℂ) (c c' : ℂ) :
    cov φ (c • A) (c' • B) = c * c' * cov φ A B := by
  unfold cov
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, braket_smul_right,
    braket_smul_right, braket_smul_right, braket_smul_right]
  ring

/-- On a word with alternating exterior, a product of matrices `Z`, one of them at the letter `o` of the word and the others outside the word,
acts as a sign times this letter. -/
theorem prod_pauliZ_mul_inj {M : ℕ} (x : Fin M → Fin n) (h : a + wordLen m ≤ n) (i : Fin M) {o : ℕ} (ho : o < wordLen m)
    (hi : (x i : ℕ) = a + o) (hx : ∀ j, j ≠ i → x j ∉ block n a (wordLen m)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (List.ofFn fun i => pauliZ (x i)).prod * inj (altWord n m a) =
      inj (altWord n m a) * (c • letterZ m o) := by
  have hspin : ∀ b : Bool, ‖((spin b : ℤ) : ℂ)‖ = 1 := fun b => by cases b <;> simp [spin]
  have h1 : (List.ofFn fun i => pauliZ (x i)).prod =
      diagonal fun σ : Config n => ∏ i, ((spin (σ (x i)) : ℤ) : ℂ) := by
    have h2 : (List.ofFn fun i => pauliZ (x i)) =
        (List.ofFn fun i => fun σ : Config n => ((spin (σ (x i)) : ℤ) : ℂ)).map (diagonalRingHom (Config n) ℂ) := by
      rw [List.map_ofFn]; rfl
    rw [h2, ← map_list_prod, List.prod_ofFn]
    change diagonal _ = _
    congr 1
    funext σ
    exact Finset.prod_apply _ _ _
  refine ⟨∏ j ∈ Finset.univ.erase i, ((spin (decide ((x j : ℕ) % 2 = 1)) : ℤ) : ℂ), ?_, ?_⟩
  · rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => hspin _
  · rw [h1]
    ext σ s
    rw [diagonal_mul, Matrix.mul_smul, Matrix.smul_apply, letterZ, mul_diagonal]
    unfold inj
    split_ifs with hs
    · subst hs
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have h3 : altWord n m a s (x i) = letter m (signFun s) o := by
        have h4 := congrFun (window_glueWord h (s, altRest _)) ⟨o, ho⟩
        rw [word_eq_letter] at h4
        rw [← h4]
        exact congrArg _ (Fin.ext hi)
      rw [h3, Finset.prod_congr rfl fun j hj => by rw [altWord_off s (hx j (Finset.ne_of_mem_erase hj))], smul_eq_mul]
      ring
    · simp

/-- Line 1253: in the vector `φ ⊗` (alternating exterior) on the interval `I_i` the other factors of `A_n`, `B_n` act as signs, so the
modulus of the covariance of `A_n`, `B_n` is the one of `Z_{x_i}`, `Z_{y_i}` in `φ`. The premise `hφ` is the bound of lines
1226-1246 for the two central levels. -/
theorem cov_example {d : ℕ} (hd : 1 ≤ d) (hm : 8 ≤ m) (hmd : d ≤ 4 * m - 4) (i : Fin (exampleCount n m d)) (φ : SignVec m → ℂ) :
    ‖cov (inj (altWord n m (i * (wordLen m + d))) *ᵥ φ) (exampleA n m d) (exampleB n m d)‖ =
        ‖cov φ (letterZ m 5) (letterZ m (4 * m + 2))‖ ∧
      ∀ q : ℝ, (hφ : (cov φ (letterZ m 5) (letterZ m (4 * m + 2))).re ≤ -1 + 24 * q ^ 2) →
        1 - 24 * q ^ 2 ≤ ‖cov (inj (altWord n m (i * (wordLen m + d))) *ᵥ φ) (exampleA n m d) (exampleB n m d)‖ := by
  have hk : wordLen m = 4 * m + 10 := rfl
  obtain ⟨h1, h2, -⟩ := example_intervals (n := n) hd hm hmd
  have hoff : ∀ (o : ℕ) (ho : o < wordLen m) (j : Fin (exampleCount n m d)), j ≠ i →
      (⟨j * (wordLen m + d) + o, exampleSite_lt j ho⟩ : Fin n) ∉ block n (i * (wordLen m + d)) (wordLen m) := by
    intro o ho j hj
    exact Finset.disjoint_left.1 (h2 j i hj) (by rw [mem_block]; simp only; omega)
  obtain ⟨c, hc, hA⟩ := prod_pauliZ_mul_inj (exampleX n m d) (h1 i) i (o := 5) (by omega) rfl
    fun j hj => hoff 5 (by omega) j hj
  obtain ⟨c', hc', hB⟩ := prod_pauliZ_mul_inj (exampleY n m d) (h1 i) i (o := 4 * m + 2) (by omega) rfl
    fun j hj => hoff (4 * m + 2) (by omega) j hj
  have key : ‖cov (inj (altWord n m (i * (wordLen m + d))) *ᵥ φ) (exampleA n m d) (exampleB n m d)‖ =
      ‖cov φ (letterZ m 5) (letterZ m (4 * m + 2))‖ := by
    rw [exampleA, exampleB, cov_inj (altWord_injective (h1 i)) hA hB, cov_smul_smul, norm_mul, norm_mul, hc, hc', one_mul, one_mul]
  refine ⟨key, fun q hφ => ?_⟩
  rw [key]
  have := (abs_le.1 (Complex.abs_re_le_norm (cov φ (letterZ m 5) (letterZ m (4 * m + 2))))).1
  linarith

end Cov

end SpinCorrelations

end
