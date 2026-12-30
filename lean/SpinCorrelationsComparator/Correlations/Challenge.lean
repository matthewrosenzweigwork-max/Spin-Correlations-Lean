module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.PiLex
public import Mathlib.Data.Finset.Sort
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Correlations of eigenstates

Statements from M. Rosenzweig, *Limited level attraction and eigenstate correlations in random spin chains*, Hexagon
2612.11597v1. Exponential decay at `λ = 0`, and the lower bounds that exclude every stretched exponential decay at `λ > 0`.

The definitions come first, with a few small theorems that occur inside them, then the theorems. Theorems that are
mentioned but not contained in this file are listed in `docs/COVERAGE.md`. Every theorem ends with `sorry` on purpose:
this file only fixes the statements. They are proved in the library `SpinCorrelations`, which `Solution.lean` imports.

Conventions. "Lines" are those of the TeX source `paper/tex/Spin_Correlations_20261229_1437_MST.tex`; numbers
such as (1.6) are those of the published PDF. The sites of a chain are `Fin n`, so the site `x ∈ [1,n]` of the paper has
the value `x - 1`. `true` is a spin up, `false` a spin down. Operators are complex matrices in the spin basis, and `‖·‖` is the
operator norm. Expectations of quantities whose measurability is part of the claim are integrals `∫⁻` with values in
`[0,∞]`. DHH is the paper of De Roeck, Hannani and Huveneers (arXiv:2612.37679v1).
-/

@[expose] public section

-- As in `lakefile.toml`; it is repeated here because the Palomar registry compiles this file without that file.
set_option backward.proofsInPublic true

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The value `±1` of a spin: `true` is `+`, `false` is `-` (lines 137, 216-217, 583). -/
def spin (b : Bool) : ℤ := if b then 1 else -1

/-- Spin configurations of a chain of `n` sites: the index set of the spin basis of
`(ℂ²)^{⊗ n}` (lines 135-137). -/
abbrev Config (n : ℕ) : Type := Fin n → Bool

/-- Operators on `(ℂ²)^{⊗ n}`, as matrices in the spin basis (lines 135-139). `‖·‖` is the
operator norm for the Euclidean norm (scope `Matrix.Norms.L2Operator`). -/
abbrev Op (n : ℕ) : Type := Matrix (Config n) (Config n) ℂ

/-- The basis vector `|σ⟩` (lines 211-217, 485). -/
def ket {ι : Type*} [DecidableEq ι] (σ : ι) : ι → ℂ := Pi.single σ 1

/-- The inner product `⟨φ, ψ⟩`, conjugate-linear in `φ` (lines 207-209). -/
def braket {ι : Type*} [Fintype ι] (φ ψ : ι → ℂ) : ℂ := star φ ⬝ᵥ ψ

/-- The rank-one operator `|φ⟩⟨ψ|` (lines 492-493, 611). -/
def ketbra {ι : Type*} (φ ψ : ι → ℂ) : Matrix ι ι ℂ := vecMulVec φ (star ψ)

/-- `Z_x`, the Pauli matrix `diag(1,-1)` acting on site `x` (lines 137-138). -/
def pauliZ {n : ℕ} (x : Fin n) : Op n := diagonal fun σ => ((spin (σ x) : ℤ) : ℂ)

/-- The total magnetization `∑ₓ Z_x` (lines 219-220, 226). -/
def totalZ (n : ℕ) : Op n := ∑ x, pauliZ x

/-- `A` preserves the total magnetization, i.e. commutes with `∑ₓ Z_x` (line 226). -/
def PreservesMagnetization {n : ℕ} (A : Op n) : Prop := Commute A (totalZ n)

/-- The eigenvalue of `∑ₓ Z_x` on `|σ⟩` (lines 219-220). -/
def magnetization {n : ℕ} (σ : Config n) : ℤ := ∑ x, spin (σ x)

/-- Configurations of magnetization zero: a basis of the neutral sector (lines 219-220).
The type is empty for odd `n`; the paper uses it only for `n` even. -/
abbrev NeutralConfig (n : ℕ) : Type := {σ : Config n // magnetization σ = 0}

/-- The `ℓ` spins of `σ` at the sites with values `a, …, a + ℓ - 1` (line 217). -/
def window {n : ℕ} (a : ℕ) {ℓ : ℕ} (h : a + ℓ ≤ n) (σ : Config n) : Config ℓ :=
  fun i => σ ⟨a + i, by omega⟩

/-- The translate of an operator `A` on `ℓ` sites to the sites with values `a, …, a + ℓ - 1` of a chain
of `n` sites: `𝟙 ⊗ A ⊗ 𝟙` with `a` sites to the left (lines 139, 152-154, 217, 225). -/
def placeAt (n a : ℕ) {ℓ : ℕ} (h : a + ℓ ≤ n) (A : Op ℓ) : Op n := fun σ τ =>
  if ∀ x : Fin n, (x : ℕ) < a ∨ a + ℓ ≤ x → σ x = τ x then A (window a h σ) (window a h τ) else 0

/-- `B ⊗ 𝟙` for an operator `B` on the spins in `S` and the identity on the other spins
(line 139). -/
def onSites {n : ℕ} (S : Finset (Fin n)) (B : Matrix (S → Bool) (S → Bool) ℂ) : Op n := fun σ τ =>
  if ∀ x, x ∉ S → σ x = τ x then B (fun x => σ x) (fun x => τ x) else 0

/-- `O` is supported in the set of sites `S`: `O = O_S ⊗ 𝟙` (lines 139, 239, 370). For `S = ∅` these
are the scalars. -/
def SupportedIn {n : ℕ} (S : Finset (Fin n)) (O : Op n) : Prop :=
  ∃ B : Matrix (S → Bool) (S → Bool) ℂ, O = onSites S B

/-- Nonempty intervals `{first, …, last}` of the chain, single sites included (lines 136-137, 140). -/
@[ext]
structure Interval (n : ℕ) where
  /-- The leftmost site. -/
  first : Fin n
  /-- The rightmost site. -/
  last : Fin n
  /-- The interval is nonempty. -/
  le : first ≤ last
deriving DecidableEq

end SpinCorrelations

namespace SpinCorrelations.Interval

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Intervals are the ordered pairs of sites; used only to know that they are finitely many
(lines 136-137). -/
def equivSubtype (n : ℕ) : {p : Fin n × Fin n // p.1 ≤ p.2} ≃ Interval n where
  toFun p := ⟨p.1.1, p.1.2, p.2⟩
  invFun I := ⟨(I.first, I.last), I.le⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- There are finitely many intervals (lines 136-137). -/
instance instFintype (n : ℕ) : Fintype (Interval n) := Fintype.ofEquiv _ (equivSubtype n)

end SpinCorrelations.Interval

namespace SpinCorrelations.Interval

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

/-- The number of sites `|I|` (line 133). -/
def len (I : Interval n) : ℕ := (I.last : ℕ) - I.first + 1

/-- The interval fits in the chain (lines 136-137). -/
theorem first_add_len_le (I : Interval n) : (I.first : ℕ) + I.len ≤ n := by sorry

/-- The operator `A` on `|I|` sites, translated to `I` (lines 152-154, 225). -/
def place (I : Interval n) (A : Op I.len) : Op n := placeAt n I.first I.first_add_len_le A

end SpinCorrelations.Interval

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The disorder on `[1,n]`: one number in `[0,1]` for each site (`h_x`) and one for each nonempty
interval (`ξ_I`, single sites included) (lines 140-141). -/
abbrev Disorder (n : ℕ) : Type := Fin n ⊕ Interval n → unitInterval

/-- The field `h_x ∈ [0,1]` (lines 131-141). -/
def field {n : ℕ} (ω : Disorder n) (x : Fin n) : ℝ := ω (Sum.inl x)

/-- The amplitude `ξ_I ∈ [0,1]` (lines 131-141). -/
def amplitude {n : ℕ} (ω : Disorder n) (I : Interval n) : ℝ := ω (Sum.inr I)

/-- The law of the disorder: all `h_x` and `ξ_I` independent and uniform on `[0,1]`
(lines 140-141). -/
noncomputable def disorderMeasure (n : ℕ) : Measure (Disorder n) := Measure.pi fun _ => volume

/-- A translation-covariant interaction: one matrix `W_ℓ` for each length; `W_I` is the translate of
`W_{|I|}` to `I` (lines 152-154, 225). The value at length `0` is never used. -/
abbrev Interaction : Type := (ℓ : ℕ) → Op ℓ

/-- The Hamiltonian `H_n = ∑ₓ h_x Z_x + ∑_I γ^{|I|} ξ_I W_I`, (1.1), lines 131-142. -/
noncomputable def hamiltonian (W : Interaction) (γ : ℝ) {n : ℕ} (ω : Disorder n) : Op n :=
  ∑ x, (field ω x : ℂ) • pauliZ x +
    ∑ I : Interval n, ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (W I.len)

/-- `Cov_ψ(A,B) = ⟨ψ, ABψ⟩ - ⟨ψ, Aψ⟩⟨ψ, Bψ⟩` (lines 207-209). -/
def cov {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (A B : Matrix ι ι ℂ) : ℂ :=
  braket ψ ((A * B) *ᵥ ψ) - braket ψ (A *ᵥ ψ) * braket ψ (B *ᵥ ψ)

/-- `ψ` is an orthonormal eigenbasis of `A` (lines 209-210): as many orthonormal vectors as the
dimension, each an eigenvector with a real eigenvalue. -/
structure IsEigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (ψ : ι → ι → ℂ) : Prop where
  orthonormal : ∀ i j, braket (ψ i) (ψ j) = if i = j then 1 else 0
  eigenvector : ∀ i, ∃ E : ℝ, A *ᵥ ψ i = (E : ℂ) • ψ i

/-- `ψ` is an orthonormal eigenbasis of the restriction of `A` to the neutral sector (lines 219-220,
253-255). The vectors are kept in the full space, so `cov` applies to them. -/
structure IsNeutralEigenbasis {n : ℕ} (A : Op n) (ψ : NeutralConfig n → Config n → ℂ) : Prop where
  orthonormal : ∀ i j, braket (ψ i) (ψ j) = if i = j then 1 else 0
  eigenvector : ∀ i, ∃ E : ℝ, A *ᵥ ψ i = (E : ℂ) • ψ i
  neutral : ∀ i σ, magnetization σ ≠ 0 → ψ i σ = 0

/-- `max_ψ |Cov_ψ(A,B)|` over a finite nonempty family of vectors (line 241). -/
noncomputable def maxAbsCov {ι κ : Type*} [Fintype ι] (ψ : κ → ι → ℂ) (A B : Matrix ι ι ℂ) : ℝ :=
  ⨆ i, ‖cov (ψ i) A B‖

/-- `|𝓔|⁻¹ ∑_ψ |Cov_ψ(A,B)|` over a finite nonempty family of vectors (lines 247-248). -/
noncomputable def avgAbsCov {ι κ : Type*} [Fintype ι] [Fintype κ] (ψ : κ → ι → ℂ)
    (A B : Matrix ι ι ℂ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i, ‖cov (ψ i) A B‖

/-- `J`, (1.3), lines 211-215: `J|+,-⟩ = i|-,+⟩`, `J|-,+⟩ = -i|+,-⟩`, zero on `|+,+⟩`, `|-,-⟩`. -/
noncomputable def opJ : Op 2 :=
  Complex.I • ketbra (ket ![false, true]) (ket ![true, false]) -
    Complex.I • ketbra (ket ![true, false]) (ket ![false, true])

/-- The translate of `J` to the sites with values `x`, `x + 1`; this is `J_{x+1}` of the paper
(lines 217-218). -/
noncomputable def opJAt (n x : ℕ) (h : x + 2 ≤ n) : Op n := placeAt n x h opJ

/-- Sign vectors `s ∈ {-1,1}^m`, with `true = 1`, `false = -1`; the coordinate `s_j` of the paper is
the entry with value `j - 1` (lines 480-487). -/
abbrev SignVec (m : ℕ) : Type := Fin m → Bool

/-- `s^1 = (1,1,…,1)` (line 483). -/
def signFirst (m : ℕ) : SignVec m := fun _ => true

/-- `s^D = (1,-1,1,…,1)` (line 483). -/
def signLast (m : ℕ) : SignVec m := fun i => decide ((i : ℕ) ≠ 1)

/-- The sign vectors with first coordinate `+1` other than `s^1`, `s^D`, in increasing lexicographic
order for `-1 < 1`, first coordinate most significant (lines 480-484). -/
noncomputable def signRest (m : ℕ) : List (SignVec m) :=
  ((Finset.univ.filter fun s : Lex (SignVec m) =>
    (∀ i : Fin m, (i : ℕ) = 0 → ofLex s i = true) ∧
      ofLex s ≠ signFirst m ∧ ofLex s ≠ signLast m).sort (· ≤ ·)).map ofLex

/-- The enumeration `s^1, …, s^D`, `D = 2^{m-1}`, with the `1`-based index `j` of the paper:
`s^1` first, `s^D` last, the others in lexicographic order (lines 480-484). Values of `j` outside
`1..D` are never used. -/
noncomputable def signSeq (m j : ℕ) : SignVec m :=
  (signFirst m :: (signRest m ++ [signLast m])).getD (j - 1) (signFirst m)

/-- `p_j = 2^{-1/2}(|s^j⟩ + |-s^j⟩)`, (2.2), lines 487-490. -/
noncomputable def pVec (m j : ℕ) : SignVec m → ℂ :=
  ((√2 : ℝ) : ℂ)⁻¹ • (ket (signSeq m j) + ket fun i => !signSeq m j i)

/-- `q_j = 2^{-1/2}(|s^j⟩ - |-s^j⟩)`, (2.2), lines 487-490. -/
noncomputable def qVec (m j : ℕ) : SignVec m → ℂ :=
  ((√2 : ℝ) : ℂ)⁻¹ • (ket (signSeq m j) - ket fun i => !signSeq m j i)

/-- `V = ∑_{j=1}^{D-1} (|p_{j+1}⟩⟨q_j| + |q_j⟩⟨p_{j+1}|)`, (2.3), lines 492-496. -/
noncomputable def opV (m : ℕ) : Matrix (SignVec m) (SignVec m) ℂ :=
  ∑ j ∈ Finset.Ico 1 (2 ^ (m - 1)),
    (ketbra (pVec m (j + 1)) (qVec m j) + ketbra (qVec m j) (pVec m (j + 1)))

/-- `k_m = 4m + 10` (line 571). -/
def wordLen (m : ℕ) : ℕ := 4 * m + 10

/-- `𝒟_m = {2^m, …, 2^{m+1} - 1}` (line 571). -/
def bridgeDist (m : ℕ) : Finset ℕ := Finset.Ico (2 ^ m) (2 ^ (m + 1))

/-- The letters of `w_m(s) = (+,+,+,+,-) ∏_j (s_j,-s_j,+,-) (+,-,-,-,-)`, (2.11), lines 572-578. -/
def wordList {m : ℕ} (s : SignVec m) : List Bool :=
  [true, true, true, true, false] ++
    (List.ofFn s).flatMap (fun b => [b, !b, true, false]) ++
      [true, false, false, false, false]

/-- A word has `k_m` letters (lines 570-572). -/
theorem wordList_length {m : ℕ} (s : SignVec m) : (wordList s).length = wordLen m := by sorry

/-- The word `w_m(s)` as a configuration of `k_m` spins (lines 572-583). -/
def word {m : ℕ} (s : SignVec m) : Config (wordLen m) :=
  fun i => (wordList s).get (i.cast (wordList_length s).symm)

/-- The isometry `|s⟩ ↦ |w_m(s)⟩` onto `𝓚_m`, the span of the `|w_m(s)⟩` (lines 596-600). -/
def wordIso (m : ℕ) : Matrix (Config (wordLen m)) (SignVec m) ℂ :=
  fun σ s => if σ = word s then 1 else 0

/-- An operator on `𝓚_m`, extended by zero on the orthogonal complement (lines 603-604). -/
def wordOp {m : ℕ} (A : Matrix (SignVec m) (SignVec m) ℂ) : Op (wordLen m) :=
  wordIso m * A * (wordIso m)ᴴ

/-- `Ω_m = (p_1 ⊗ p_1 + q_D ⊗ q_D)/√2` in `𝓚_m ⊗ 𝓚_m`, (2.12), lines 610-613. -/
noncomputable def omegaVec (m : ℕ) : Config (wordLen m) × Config (wordLen m) → ℂ := fun στ =>
  ((√2 : ℝ) : ℂ)⁻¹ *
    ((wordIso m *ᵥ pVec m 1) στ.1 * (wordIso m *ᵥ pVec m 1) στ.2 +
      (wordIso m *ᵥ qVec m (2 ^ (m - 1))) στ.1 * (wordIso m *ᵥ qVec m (2 ^ (m - 1))) στ.2)

/-- `B_ends ⊗ 𝟙_middle` on `ℓ` sites, for `B` on two copies of `k` spins: the ends are the first and the
last `k` sites (lines 610-614). Used only when the ends are disjoint, `2k ≤ ℓ`. -/
def onEnds {ℓ k : ℕ} (h : k ≤ ℓ)
    (B : Matrix (Config k × Config k) (Config k × Config k) ℂ) : Op ℓ := fun σ τ =>
  if ∀ x : Fin ℓ, k ≤ x → x + k < ℓ → σ x = τ x then
    B (window 0 (by omega) σ, window (ℓ - k) (by omega) σ)
      (window 0 (by omega) τ, window (ℓ - k) (by omega) τ)
  else 0

/-- Rule 1 for words `w_m`: `V_F` if `|F| = ℓ` equals `k_m`, else zero (lines 604-608). -/
noncomputable def wordTerm (m ℓ : ℕ) : Op ℓ :=
  if h : ℓ = wordLen m then placeAt ℓ 0 (by omega) (wordOp (opV m)) else 0

/-- Rule 2 for words `w_m`, without the factor `λ`: `|Ω_m⟩⟨Ω_m|_ends ⊗ 𝟙_middle` if `|F| = ℓ` equals
`k_m + r` for some `r ∈ 𝒟`, else zero, (2.12), lines 609-614. -/
noncomputable def bridgeTerm (m : ℕ) (𝒟 : Finset ℕ) (ℓ : ℕ) : Op ℓ :=
  if h : ∃ r ∈ 𝒟, ℓ = wordLen m + r then
    onEnds (k := wordLen m) (by obtain ⟨r, -, hr⟩ := h; omega) (ketbra (omegaVec m) (omegaVec m))
  else 0

/-- **The interaction `W(λ)`** (lines 604-616): `W_1 = Z`, `W_2 = Z ⊗ Z`, and for `ℓ > 2` the word term
plus `λ` times the bridge term. The sum is over `m ≥ 8`; since `k_m > m`, the terms with `m > ℓ` are zero,
and at most one `m` contributes to each rule. -/
noncomputable def mainW (lam : ℝ) : Interaction
  | 0 => 0
  | 1 => pauliZ 0
  | 2 => pauliZ 0 * pauliZ 1
  | ℓ + 3 => ∑ m ∈ Finset.Icc 8 (ℓ + 3),
      (wordTerm m (ℓ + 3) + (lam : ℂ) • bridgeTerm m (bridgeDist m) (ℓ + 3))

/-- `S` and `T` lie on opposite sides of the interval `K`, in either order (lines 238-239). -/
def OppositeSides {n : ℕ} (K : Interval n) (S T : Finset (Fin n)) : Prop :=
  (∀ x ∈ S, x < K.first) ∧ (∀ x ∈ T, K.last < x) ∨ (∀ x ∈ T, x < K.first) ∧ ∀ x ∈ S, K.last < x

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The set `𝒫` of pairs `x < y` that are consecutive in `S_A ∪ S_B` and belong to different supports
(lines 1166-1167). -/
def consecutivePairs {n : ℕ} (S T : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p =>
    p.1 < p.2 ∧ (p.1 ∈ S ∧ p.2 ∈ T ∨ p.1 ∈ T ∧ p.2 ∈ S) ∧ ∀ z ∈ S ∪ T, ¬(p.1 < z ∧ z < p.2)

/-- The distance `min |x - y|` between two nonempty sets of sites (lines 1197-1199). For an empty
set the value is `0`; it is used only for nonempty sets. -/
noncomputable def siteDist {n : ℕ} (S T : Finset (Fin n)) : ℕ :=
  sInf {δ : ℕ | ∃ x ∈ S, ∃ y ∈ T, δ = (((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)).natAbs}

/-- The number `M = ⌊n/(k+d)⌋` of word intervals, `k = k_m` (lines 1202-1204). -/
def exampleCount (n m d : ℕ) : ℕ := n / (wordLen m + d)

/-- A letter of the `i`-th word interval lies in the chain (lines 1202-1204). -/
theorem exampleSite_lt {n m d : ℕ} (i : Fin (exampleCount n m d)) {o : ℕ} (ho : o < wordLen m) :
    i * (wordLen m + d) + o < n := by sorry

/-- `x_i = b_i + 5`, `b_i = 1 + (i-1)(k+d)` (lines 1204-1207), with `i` and the sites counted from `0`. -/
def exampleX (n m d : ℕ) (i : Fin (exampleCount n m d)) : Fin n :=
  ⟨i * (wordLen m + d) + 5, exampleSite_lt i (by unfold wordLen; omega)⟩

/-- `y_i = b_i + 4m + 2` (lines 1204-1207), with `i` and the sites counted from `0`. -/
def exampleY (n m d : ℕ) (i : Fin (exampleCount n m d)) : Fin n :=
  ⟨i * (wordLen m + d) + (4 * m + 2), exampleSite_lt i (by unfold wordLen; omega)⟩

/-- `A_n = ∏_i Z_{x_i}` (lines 1204-1208). -/
def exampleA (n m d : ℕ) : Op n := (List.ofFn fun i => pauliZ (exampleX n m d i)).prod

/-- `B_n = ∏_i Z_{y_i}` (lines 1204-1208). -/
def exampleB (n m d : ℕ) : Op n := (List.ofFn fun i => pauliZ (exampleY n m d i)).prod

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- `Z_{a_1} Z_{a_2}` on a word of length `k_m`, `m ≥ 2`: the letters `s_1`, `s_2` have the offsets `5` and `9`
(lines 1490-1491). -/
def wordZZ (m : ℕ) (hm : 2 ≤ m) : Op (wordLen m) :=
  pauliZ ⟨5, by unfold wordLen; omega⟩ * pauliZ ⟨9, by unfold wordLen; omega⟩

/-- `qT/(4m)`, `q = 2^{-12}γ⁸`, `T = γ^{k_m}`: the bound imposed on the `|v_j|` in (2.17) in Section 4
(lines 685-692, 1330). -/
noncomputable def fieldWindow (γ : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 * γ ^ wordLen m / (4 * m)

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-! ## Used in the statements below -/

/-- For `r ≥ 256` the word index `m = ⌊log₂ r⌋` of assertion (3) is at least `8`, so `k ≥ 42` and `J_{x+r}`
fits in the chain (lines 243-246). -/
theorem eight_le_log {r : ℕ} (hr : 256 ≤ r) : 8 ≤ Nat.log 2 r := by sorry

/-! ## The two-site observable `J` -/

/-- `J|+,-⟩ = i|-,+⟩` (line 213). -/
theorem opJ_plus_minus : opJ *ᵥ ket ![true, false] = Complex.I • ket ![false, true] := by sorry

/-- `J|-,+⟩ = -i|+,-⟩` (line 213). -/
theorem opJ_minus_plus : opJ *ᵥ ket ![false, true] = (-Complex.I) • ket ![true, false] := by sorry

/-- `J|+,+⟩ = J|-,-⟩ = 0` (line 214). -/
theorem opJ_equal (b : Bool) : opJ *ᵥ ket ![b, b] = 0 := by sorry

/-- `J` is self-adjoint, has norm one, and preserves the sum of the two spins (lines 218-219). -/
theorem opJ_properties : opJ.IsHermitian ∧ ‖opJ‖ = 1 ∧ PreservesMagnetization opJ := by sorry

/-! ## Decay of correlations at `λ = 0` -/

/-- Assertion (2), (1.5), with `C = 1` and `c = 1/6` (lines 238-242, 251-252): at `λ = 0`, for
contractions `A`, `B` supported on opposite sides of an interval `K` of `d = |K| ≥ 1` sites,
`E max_ψ |Cov_ψ(A,B)| ≤ γ^{d/6}`, for every choice of eigenbasis; the maximum is a.e. measurable. -/
theorem mainW_cov_decay {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (K : Interval n)
    {S T : Finset (Fin n)} (hST : OppositeSides K S T) {A B : Op n} (hA : SupportedIn S A)
    (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1)
    (ψ : Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ ω, IsEigenbasis (hamiltonian (mainW 0) γ ω) (ψ ω)) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
      ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
        ENNReal.ofReal (γ ^ ((K.len : ℝ) / 6)) := by sorry

/-- (1.5) in the sector of zero magnetization, `n` even (lines 238-242, 251-255). The observables need
not preserve the sector. -/
theorem mainW_cov_decay_neutral {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (heven : Even n)
    (K : Interval n) {S T : Finset (Fin n)} (hST : OppositeSides K S T) {A B : Op n}
    (hA : SupportedIn S A) (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1)
    (ψ : Disorder n → NeutralConfig n → Config n → ℂ)
    (hψ : ∀ ω, IsNeutralEigenbasis (hamiltonian (mainW 0) γ ω) (ψ ω)) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
      ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
        ENNReal.ofReal (γ ^ ((K.len : ℝ) / 6)) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-! ## Lower bound for correlations at `λ > 0` -/

/-- The condition `[x-9, x+r+k-10] ⊆ [1,n]` of (1.6) can be met for every `r`, with `n` even (lines 243-245). -/
theorem exists_correlation_margin (r : ℕ) :
    ∃ n y : ℕ, Even n ∧ 9 ≤ y ∧ y + r + (4 * Nat.log 2 r + 10) ≤ n + 9 := by sorry

/-- Theorem 1.1 (3), (1.6) with `C = 27`, for the defined family, also in the sector of zero magnetization (lines
243-255). Let `0 < γ ≤ 1/8`, `r ≥ 256`, `2^{14-3r} ≤ λ ≤ 1`, `k = 4⌊log₂ r⌋ + 10` and `[x-9, x+r+k-10] ⊆ [1,n]`;
here `y = x - 1` is the value of the site `x`. For every choice of eigenbases the average of
`|Cov_ψ(J_x, J_{x+r})|` over the basis is a.e. measurable, and its expectation is at least
`exp[-27(1 + |log γ|)(log r)²]`. -/
theorem mainW_correlation {lam γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ} (hr : 256 ≤ r)
    (hlam : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam) (h1 : lam ≤ 1) {n y : ℕ} (hy : 9 ≤ y)
    (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9) :
    (∀ ψ : Disorder n → Config n → Config n → ℂ,
      (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) ∧
    (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
      (∀ ω, IsNeutralEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) := by sorry

/-- For fixed `λ > 0` the condition `2^{14-3r} ≤ λ` is `r ≥ (log₂(1/λ) + 14)/3`, so (1.6) holds at all
distances `r ≥ max{256, (log₂(1/λ)+14)/3}` (lines 270-273). -/
theorem lam_window_iff {lam : ℝ} (h0 : 0 < lam) (r : ℕ) :
    (Real.logb 2 (1 / lam) + 14) / 3 ≤ r ↔ (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam := by sorry

/-- Lines 1482-1488: for `0 < λ < 2^{14-3r}` the expected average of `|Cov_ψ(J_x, J_{x+r})|` is at least
`(λ 2^{3r-14})^{2m/(D-1)} exp[-27(1 + |log γ|)(log r)²]`, `m = ⌊log₂ r⌋`, `D = 2^{m-1}`: the bound (1.6) with an
additional factor. The same holds in the sector of zero magnetization. -/
theorem mainW_correlation_small_lam {lam γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ}
    (hr : 256 ≤ r) (h0 : 0 < lam) (hlam : lam < (2 : ℝ) ^ (14 - 3 * (r : ℤ))) {n y : ℕ} (hy : 9 ≤ y)
    (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9) :
    (∀ ψ : Disorder n → Config n → Config n → ℂ,
      (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal ((lam * (2 : ℝ) ^ (3 * (r : ℤ) - 14)) ^
            (2 * (Nat.log 2 r : ℝ) / (2 ^ (Nat.log 2 r - 1) - 1)) *
              Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) ∧
    (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
      (∀ ω, IsNeutralEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal ((lam * (2 : ℝ) ^ (3 * (r : ℤ) - 14)) ^
            (2 * (Nat.log 2 r : ℝ) / (2 ^ (Nat.log 2 r - 1) - 1)) *
              Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory

/-- Lines 285-287, a remark in the introduction: the contribution exhibited in (1.6) comes from a rare event
`E` and, on `E`, from a fraction of order `r^{-8}` of the eigenstates. With `m = ⌊log₂ r⌋` and `w = qT/(4m)`
(`fieldWindow`), `2^{-6} w^{2m} ≤ P(E) ≤ 2^{-6} (2w)^{2m}`, and almost surely on `E` at least a fraction
`2^{-21} r^{-8}` of any eigenbasis has `|Cov_ψ(J_x, J_{x+r})| ≥ 1/2`. "Of order" is read as this lower bound; no
upper bound for the number of such eigenstates is claimed. -/
theorem mainW_resonant_fraction {lam γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ} (hr : 256 ≤ r)
    (hlam : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam) (h1 : lam ≤ 1) {n y : ℕ} (hy : 9 ≤ y)
    (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9) :
    ∃ E : Set (Disorder n), MeasurableSet E ∧
      (2 : ℝ)⁻¹ ^ 6 * fieldWindow γ (Nat.log 2 r) ^ (2 * Nat.log 2 r) ≤ (disorderMeasure n).real E ∧
      (disorderMeasure n).real E ≤
        (2 : ℝ)⁻¹ ^ 6 * (2 * fieldWindow γ (Nat.log 2 r)) ^ (2 * Nat.log 2 r) ∧
      ∀ ψ : Disorder n → Config n → Config n → ℂ,
        (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
          ∀ᵐ ω ∂disorderMeasure n, ω ∈ E →
            ((2 : ℝ) ^ 21 * (r : ℝ) ^ 8)⁻¹ * 2 ^ n ≤
              (Nat.card {i : Config n // 1 / 2 ≤ ‖cov (ψ ω i)
                (opJAt n y (by have := eight_le_log hr; omega))
                (opJAt n (y + r) (by have := eight_le_log hr; omega))‖} : ℝ) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- The numbers `exp[-K (log s)²]`, the form of the lower bounds in (1.6) with `s = r` and in (1.4) with
`s = n`, are eventually below every inverse power of `s` (lines 287-288, 330-333). This compares numbers
only and asserts nothing about correlations or spacings. -/
theorem tendsto_rpow_mul_exp_neg_log_sq {K : ℝ} (hK : 0 < K) (p : ℝ) :
    Tendsto (fun s : ℝ => s ^ p * Real.exp (-(K * Real.log s ^ 2))) atTop (𝓝 0) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-! ## Every stretched exponential bound fails at `λ > 0` -/

/-- For every fixed `λ ∈ (0,1]` the average over the eigenstates exceeds every stretched exponential
`C' exp(-c' r^α)`, `α > 0`, at all sufficiently large distances `r`, for all `n`, `x` with
`[x-9, x+r+k-10] ⊆ [1,n]`, `k = 4⌊log₂ r⌋ + 10`, and all choices of eigenbases (lines 270-277). -/
theorem mainW_exceeds_stretched {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∀ C' c' α : ℝ, 0 < C' → 0 < c' → 0 < α →
      ∃ (r₀ : ℕ) (hr₀ : 256 ≤ r₀), ∀ (r : ℕ) (hr' : r₀ ≤ r) (n y : ℕ) (hy : 9 ≤ y)
        (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9),
        ∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
        ENNReal.ofReal (C' * Real.exp (-(c' * (r : ℝ) ^ α))) <
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
            (opJAt n y (by have := eight_le_log (hr₀.trans hr'); omega))
            (opJAt n (y + r) (by have := eight_le_log (hr₀.trans hr'); omega))) ∂disorderMeasure n := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory

/-- Abstract, lines 74-77: for every fixed `λ ∈ (0,1]` every stretched exponential bound fails for translates of
`J`, "even upon replacing the maximum by the average over all eigenstates of zero magnetization". For even `n`
that average exceeds `C' exp(-c' r^α)` at all sufficiently large distances `r`, for all `n`, `x` with
`[x-9, x+r+k-10] ⊆ [1,n]`, `k = 4⌊log₂ r⌋ + 10`, and all choices of neutral eigenbases. The full-space form is
`mainW_exceeds_stretched`. -/
theorem mainW_exceeds_stretched_neutral {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) :
    ∀ C' c' α : ℝ, 0 < C' → 0 < c' → 0 < α →
      ∃ (r₀ : ℕ) (hr₀ : 256 ≤ r₀), ∀ (r : ℕ) (hr' : r₀ ≤ r) (n y : ℕ) (hy : 9 ≤ y)
        (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9), Even n →
        ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
          (∀ ω, IsNeutralEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
          ENNReal.ofReal (C' * Real.exp (-(c' * (r : ℝ) ^ α))) <
            ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
              (opJAt n y (by have := eight_le_log (hr₀.trans hr'); omega))
              (opJAt n (y + r) (by have := eight_le_log (hr₀.trans hr'); omega))) ∂disorderMeasure n := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- For every fixed `λ ∈ (0,1]` the bound of DHH, Corollary 2, (1.12), `E max_ψ |Cov_ψ(A,B)| ≤ C ‖A‖ ‖B‖
γ^{c'|K|^α}` for all observables supported on opposite sides of an interval `K`, fails for all `C`, `c'`,
`α > 0`, even with the maximum replaced by the average (lines 273-277). -/
theorem mainW_not_stretched_clustering {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (ψ : ∀ n : ℕ, Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ n ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ n ω))
    {C c' α : ℝ} (hc : 0 < c') (hα : 0 < α) :
    (¬ ∀ (n : ℕ) (K : Interval n) (S T : Finset (Fin n)) (A B : Op n), OppositeSides K S T →
      SupportedIn S A → SupportedIn T B →
        ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ n ω) A B) ∂disorderMeasure n ≤
          ENNReal.ofReal (C * ‖A‖ * ‖B‖ * γ ^ (c' * (K.len : ℝ) ^ α))) ∧
    ¬ ∀ (n : ℕ) (K : Interval n) (S T : Finset (Fin n)) (A B : Op n), OppositeSides K S T →
      SupportedIn S A → SupportedIn T B →
        ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ n ω) A B) ∂disorderMeasure n ≤
          ENNReal.ofReal (C * ‖A‖ * ‖B‖ * γ ^ (c' * (K.len : ℝ) ^ α)) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-! ## Interleaved supports -/

/-- (3.26), lines 1164-1177: at `λ = 0`, for contractions `A`, `B` with disjoint supports
`S`, `T` in any position, `E max_ψ |Cov_ψ(A,B)| ≤ ∑_{(x,y) ∈ 𝒫} γ^{(y-x)/6}`, for every choice of
eigenbasis; the maximum is a.e. measurable. -/
theorem mainW_interleaved_upper {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n)
    {S T : Finset (Fin n)} (hST : Disjoint S T) {A B : Op n} (hA : SupportedIn S A)
    (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1)
    (ψ : Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ ω, IsEigenbasis (hamiltonian (mainW 0) γ ω) (ψ ω)) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
      ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
        ENNReal.ofReal (∑ p ∈ consecutivePairs S T, γ ^ ((((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) / 6)) := by sorry

/-- The sum in (3.26) cannot be replaced by a function of the distance that tends to zero
(lines 1197-1199). For fixed `λ ∈ [0,1]` and `γ`, there is no `f`, independent of `n`, of the two supports
and of the observables, with `f(δ) → 0` and `E max_ψ |Cov_ψ(A,B)| ≤ f(dist(S,T))` for all `n ≥ 1`, all
disjoint nonempty `S`, `T` and all contractions `A`, `B` supported there. The paper says this at
`λ = 0`. -/
theorem mainW_no_distance_bound {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) :
    ¬ ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ S T : Finset (Fin n), S.Nonempty → T.Nonempty → Disjoint S T →
        ∀ A B : Op n, SupportedIn S A → SupportedIn T B → ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
          ∀ ψ : Disorder n → Config n → Config n → ℂ,
            (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
              ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
                ENNReal.ofReal (f (siteDist S T)) := by sorry

/-- Lines 1202-1210: `y_i - x_i = 4m - 3`, `x_{i+1} - y_i = d + 13`; the two supports have distance at
least `d + 1`; `A_n` and `B_n` are contractions supported there. -/
theorem example_geometry (n : ℕ) {m d : ℕ} (hd : 1 ≤ d) (hm : 8 ≤ m) (hmd : d ≤ 4 * m - 4) :
    (∀ i, (exampleY n m d i : ℕ) = exampleX n m d i + (4 * m - 3)) ∧
      (∀ i j : Fin (exampleCount n m d), (j : ℕ) = i + 1 →
        (exampleX n m d j : ℕ) = exampleY n m d i + (d + 13)) ∧
      (∀ i j, d + 1 ≤ (((exampleX n m d i : ℕ) : ℤ) - ((exampleY n m d j : ℕ) : ℤ)).natAbs) ∧
      SupportedIn (Finset.univ.image (exampleX n m d)) (exampleA n m d) ∧
      SupportedIn (Finset.univ.image (exampleY n m d)) (exampleB n m d) ∧
      ‖exampleA n m d‖ ≤ 1 ∧ ‖exampleB n m d‖ ≤ 1 := by sorry

/-- Lines 1201-1216, first limit: for every fixed `λ ∈ [0,1]`, `d ≥ 1` and `m ≥ 8` with `4m - 4 ≥ d`,
`E max_ψ |Cov_ψ(A_n,B_n)| → 1` as `n → ∞`, for every choice of eigenbases. -/
theorem mainW_example_limit {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) {m d : ℕ} (hd : 1 ≤ d) (hm : 8 ≤ m) (hmd : d ≤ 4 * m - 4)
    (ψ : ∀ n : ℕ, Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ n ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ n ω)) :
    (∀ n, AEMeasurable (fun ω => maxAbsCov (ψ n ω) (exampleA n m d) (exampleB n m d))
      (disorderMeasure n)) ∧
      Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal
          (maxAbsCov (ψ n ω) (exampleA n m d) (exampleB n m d)) ∂disorderMeasure n)
        atTop (𝓝 1) := by sorry

/-- Lines 1201-1216, second limit: `E max_ψ |Cov_ψ(A_n,B_n)| → 1` also in the sector of zero magnetization, as
`n → ∞` through the even integers, for every fixed `λ ∈ [0,1]`, `d ≥ 1` and `m ≥ 8` with `4m - 4 ≥ d`. -/
theorem mainW_example_limit_neutral {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) {m d : ℕ} (hd : 1 ≤ d) (hm : 8 ≤ m) (hmd : d ≤ 4 * m - 4)
    (ψ : ∀ n : ℕ, Disorder n → NeutralConfig n → Config n → ℂ)
    (hψ : ∀ n, Even n → ∀ ω, IsNeutralEigenbasis (hamiltonian (mainW lam) γ ω) (ψ n ω)) :
    (∀ n, Even n → AEMeasurable (fun ω => maxAbsCov (ψ n ω) (exampleA n m d) (exampleB n m d))
      (disorderMeasure n)) ∧
      Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal
          (maxAbsCov (ψ n ω) (exampleA n m d) (exampleB n m d)) ∂disorderMeasure n)
        (atTop ⊓ 𝓟 {n | Even n}) (𝓝 1) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-! ## Two diagonal observables -/

/-- Lines 1490-1491: `Z_{a_1} Z_{a_2}` has the eigenvalues `+1` on `p_1` and `-1` on `q_D`, so in the unit
vector `Ω_m` the two observables, one on each word, have mean zero and covariance `+1`. -/
theorem wordZZ_covariance {m : ℕ} (hm : 8 ≤ m) :
    wordZZ m (by omega) *ᵥ (wordIso m *ᵥ pVec m 1) = wordIso m *ᵥ pVec m 1 ∧
      wordZZ m (by omega) *ᵥ (wordIso m *ᵥ qVec m (2 ^ (m - 1))) =
        -(wordIso m *ᵥ qVec m (2 ^ (m - 1))) ∧
      braket (omegaVec m) (omegaVec m) = 1 ∧
      braket (omegaVec m) ((wordZZ m (by omega) ⊗ₖ (1 : Op (wordLen m))) *ᵥ omegaVec m) = 0 ∧
      braket (omegaVec m) (((1 : Op (wordLen m)) ⊗ₖ wordZZ m (by omega)) *ᵥ omegaVec m) = 0 ∧
      cov (omegaVec m) (wordZZ m (by omega) ⊗ₖ (1 : Op (wordLen m)))
        ((1 : Op (wordLen m)) ⊗ₖ wordZZ m (by omega)) = 1 := by sorry

end SpinCorrelations

end
