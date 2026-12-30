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
# Theorem 1.1 and the failure of limited level attraction

Statements from M. Rosenzweig, *Limited level attraction and eigenstate correlations in random spin chains*, Hexagon
2612.11597v1. The main theorem, the construction behind it, and the bounds on small level spacings.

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

/-- The block of `A` on the neutral sector (lines 219-220, 253-255). It is the restriction of `A` to
that sector when `A` preserves the magnetization. -/
def neutralPart {n : ℕ} (A : Op n) : Matrix (NeutralConfig n) (NeutralConfig n) ℂ :=
  A.submatrix Subtype.val Subtype.val

/-- A real symmetric matrix, as a complex matrix (lines 225, 492). -/
def IsRealSymm {ι : Type*} (A : Matrix ι ι ℂ) : Prop := Aᵀ = A ∧ ∀ i j, (A i j).im = 0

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

/-- The set of sites of `I` (lines 136-137). -/
def sites (I : Interval n) : Finset (Fin n) := Finset.Icc I.first I.last

/-- The number of sites `|I|` (line 133). -/
def len (I : Interval n) : ℕ := (I.last : ℕ) - I.first + 1

/-- The interval fits in the chain (lines 136-137). -/
theorem first_add_len_le (I : Interval n) : (I.first : ℕ) + I.len ≤ n := by sorry

/-- The interval with `a` sites to its left and `ℓ ≥ 1` sites, `[a+1, a+ℓ]` in the paper
(lines 136-137). -/
def ofStartLen (a ℓ : ℕ) (hℓ : 0 < ℓ) (h : a + ℓ ≤ n) : Interval n where
  first := ⟨a, by omega⟩
  last := ⟨a + ℓ - 1, by omega⟩
  le := by simp only [Fin.mk_le_mk]; omega

/-- The operator `A` on `|I|` sites, translated to `I` (lines 152-154, 225). -/
def place (I : Interval n) (A : Op I.len) : Op n := placeAt n I.first I.first_add_len_le A

/-- An interval of the chain `J`, regarded as an interval of `[1,n]` (lines 152-155). -/
def shift (J : Interval n) (I : Interval J.len) : Interval n where
  first := ⟨J.first + I.first, by have := J.first_add_len_le; omega⟩
  last := ⟨J.first + I.last, by have := J.first_add_len_le; omega⟩
  le := by have : (I.first : ℕ) ≤ I.last := I.le; simp only [Fin.mk_le_mk]; omega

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

/-- The law of the disorder is a probability measure (lines 140-141). -/
instance instIsProbabilityMeasureDisorderDisorderMeasure (n : ℕ) : IsProbabilityMeasure (disorderMeasure n) := by sorry

/-- The σ-algebra generated by `h_x`, `x ∈ S`, and `ξ_J`, `J ⊆ S` (lines 355-356).
For an interval `I` use `S = I.sites`. -/
@[instance_reducible]
def disorderSigma {n : ℕ} (S : Finset (Fin n)) : MeasurableSpace (Disorder n) :=
  (⨆ x ∈ S, MeasurableSpace.comap (fun ω : Disorder n => field ω x) inferInstance) ⊔
    ⨆ J : Interval n, ⨆ _ : J.sites ⊆ S,
      MeasurableSpace.comap (fun ω : Disorder n => amplitude ω J) inferInstance

open Classical in
/-- The random set `𝓡 = ⋃ {I : B_I occurs}` for a family of events `B_I` (lines 352, 941). -/
noncomputable def coveredSites {n : ℕ} (B : Interval n → Set (Disorder n)) (ω : Disorder n) :
    Finset (Fin n) :=
  Finset.univ.filter fun x => ∃ I : Interval n, ω ∈ B I ∧ x ∈ I.sites

/-- `ℓ_n(S) = |S \ 𝓡|` (lines 356-357). -/
def uncovered {n : ℕ} (R S : Finset (Fin n)) : ℕ := (S \ R).card

/-- `J` is a connected component of the set of sites `R`: a maximal interval contained in `R`
(lines 1040-1043). -/
def IsComponent {n : ℕ} (R : Finset (Fin n)) (J : Interval n) : Prop :=
  J.sites ⊆ R ∧ ∀ J' : Interval n, J.sites ⊆ J'.sites → J'.sites ⊆ R → J' = J

/-- The disorder inside `J`, regarded as disorder of a chain of `|J|` sites (lines 152-155). -/
def restrictDisorder {n : ℕ} (J : Interval n) (ω : Disorder n) : Disorder J.len
  | Sum.inl x => ω (Sum.inl ⟨J.first + x, by have := J.first_add_len_le; omega⟩)
  | Sum.inr I => ω (Sum.inr (J.shift I))

/-- A translation-covariant interaction: one matrix `W_ℓ` for each length; `W_I` is the translate of
`W_{|I|}` to `I` (lines 152-154, 225). The value at length `0` is never used. -/
abbrev Interaction : Type := (ℓ : ℕ) → Op ℓ

/-- The Hamiltonian `H_n = ∑ₓ h_x Z_x + ∑_I γ^{|I|} ξ_I W_I`, (1.1), lines 131-142. -/
noncomputable def hamiltonian (W : Interaction) (γ : ℝ) {n : ℕ} (ω : Disorder n) : Op n :=
  ∑ x, (field ω x : ℂ) • pauliZ x +
    ∑ I : Interval n, ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (W I.len)

/-- The restriction of (1.1) to the subinterval `J`, acting on the spins in `J`: only the terms with
`x ∈ J` and `I ⊆ J` (lines 152-155). `place_hamiltonianOn` is the check. -/
noncomputable def hamiltonianOn (W : Interaction) (γ : ℝ) {n : ℕ} (J : Interval n) (ω : Disorder n) :
    Op J.len :=
  hamiltonian W γ (restrictDisorder J ω)

/-- `gap A`: the minimum distance between two eigenvalues, counted with multiplicity (lines 144-145).
`{a, b} ≤ roots` means that `a` and `b` are two members of the multiset of eigenvalues, so `a = b` needs
multiplicity at least two. For a matrix of size `0` or `1` the set is empty and `gap` is the junk value `0`.
For `H_n` this occurs only for `n = 0`; for its neutral block it occurs for `n = 0` and for every odd `n`, so
bounds on the gap of that block assume `n` even. -/
noncomputable def gap {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  sInf {d | ∃ a b : ℂ, ({a, b} : Multiset ℂ) ≤ A.charpoly.roots ∧ d = ‖a - b‖}

/-- **Limited level attraction** in full, (1.2), lines 146-155: `C₀` and `ν > 0` do not depend on `n`,
and the bound holds for `H_n` and for its restriction to any subinterval `J`, with `C₀^{|J|}`. -/
def LLA (W : Interaction) (γ : ℝ) : Prop :=
  ∃ C₀ ν : ℝ, 0 < ν ∧
    (∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian W γ ω) < ε} ≤ C₀ ^ n * ε ^ ν) ∧
    ∀ (n : ℕ) (J : Interval n) (ε : ℝ), 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonianOn W γ J ω) < ε} ≤ C₀ ^ J.len * ε ^ ν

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

/-- The linear form `s · v` (lines 498-508). -/
def signDot {m : ℕ} (s : SignVec m) (v : Fin m → ℝ) : ℝ := ∑ i, (spin (s i) : ℝ) * v i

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

/-- `f_x = h_x + γ ξ_{x}` for the site with value `x` (line 662). -/
noncomputable def siteField {n : ℕ} (γ : ℝ) (ω : Disorder n) (x : ℕ) (h : x + 1 ≤ n) : ℝ :=
  field ω ⟨x, h⟩ + γ * amplitude ω (Interval.ofStartLen x 1 one_pos h)

/-- `b_x = γ² ξ_[x,x+1]` for the sites with values `x`, `x + 1` (line 662). -/
noncomputable def bondCoupling {n : ℕ} (γ : ℝ) (ω : Disorder n) (x : ℕ) (h : x + 2 ≤ n) : ℝ :=
  γ ^ 2 * amplitude ω (Interval.ofStartLen x 2 two_pos h)

/-- `v_j = f_{a_j} - f_{a_j+1} - b_{a_j-1} - b_{a_j+1}`, (2.16), lines 663-677, for the word interval of
length `k_m` with `a` sites to its left. With `j` `0`-based, `a_j` has value `a + 5 + 4j`. -/
noncomputable def effField {n : ℕ} (γ : ℝ) (ω : Disorder n) (m a : ℕ) (h : a + wordLen m ≤ n) :
    Fin m → ℝ := fun j =>
  siteField γ ω (a + 5 + 4 * j) (by unfold wordLen at h; omega) -
    siteField γ ω (a + 6 + 4 * j) (by unfold wordLen at h; omega) -
    bondCoupling γ ω (a + 4 + 4 * j) (by unfold wordLen at h; omega) -
    bondCoupling γ ω (a + 6 + 4 * j) (by unfold wordLen at h; omega)

/-- The spectrum of `A` is simple: no eigenvalue is repeated in the multiset of eigenvalues
(line 232). -/
def HasSimpleSpectrum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
  A.charpoly.roots.Nodup

/-- `A` has two eigenvalues, counted with multiplicity, at distance less than `δ`. For a matrix of size at
least two this is `gap A < δ`; for a `1 × 1` matrix it is false (lines 144-145, 262-264). -/
def HasCloseLevels {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (δ : ℝ) : Prop :=
  ∃ a b : ℂ, ({a, b} : Multiset ℂ) ≤ A.charpoly.roots ∧ ‖a - b‖ < δ

/-- The block of `A` on the configurations of magnetization `M` (lines 262-264). -/
def sectorPart {n : ℕ} (M : ℤ) (A : Op n) :
    Matrix {σ : Config n // magnetization σ = M} {σ : Config n // magnetization σ = M} ℂ :=
  A.submatrix Subtype.val Subtype.val

/-- The weakened estimate discussed at lines 769-776, in the uniform reading: there are `ν, c₄ > 0` and
`v₀ ∈ (0,1)` with `P(g_n < v^n) ≤ v^{ν(1 + c₄ (log n)²)}` for all `n ≥ 1` and all `0 < v ≤ v₀`, with the same
constants. This is weaker than `LLA` and is not called LLA. -/
def QuasiPolynomialSpacingBound (W : Interaction) (γ : ℝ) : Prop :=
  ∃ ν c₄ v₀ : ℝ, 0 < ν ∧ 0 < c₄ ∧ 0 < v₀ ∧ v₀ < 1 ∧
    ∀ n : ℕ, 1 ≤ n → ∀ v : ℝ, 0 < v → v ≤ v₀ →
      (disorderMeasure n).real {ω | gap (hamiltonian W γ ω) < v ^ n} ≤
        v ^ (ν * (1 + c₄ * Real.log n ^ 2))

/-- `U` is a measurable unitary, depending on the disorder, and `U† H_n U` is almost surely diagonal in the
spin basis (lines 159, 363-364, 1007-1038; DHH Theorem 1). -/
structure IsMeasurableDiagonalization (W : Interaction) (γ : ℝ) {n : ℕ} (U : Disorder n → Op n) :
    Prop where
  measurable : Measurable U
  unitary : ∀ ω, U ω ∈ Matrix.unitaryGroup (Config n) ℂ
  isDiag : ∀ᵐ ω ∂disorderMeasure n, ((U ω)ᴴ * hamiltonian W γ ω * U ω).IsDiag

/-- The cover condition (1.8), lines 350-356, which is conclusion (i) of DHH Theorem 1: each `B_I` is an
event of the disorder `h_x`, `x ∈ I`, and `ξ_J`, `J ⊆ I`, and `P(B_I) ≤ γ^{c|I|^α}`. The random set is
`𝓡 = coveredSites B`, for every realization. -/
structure CoverCondition (γ α c : ℝ) {n : ℕ} (B : Interval n → Set (Disorder n)) : Prop where
  measurableSet : ∀ I, MeasurableSet[disorderSigma I.sites] (B I)
  prob_le : ∀ I, (disorderMeasure n).real (B I) ≤ γ ^ (c * (I.len : ℝ) ^ α)

/-- For one realization: `O₁`, `O₂` decompose `U O U†` and `U† O U` over the intervals `J ⊇ S`, the terms are
supported in `J`, and `∑_{J ⊇ S} γ^{-c|(J \ S) \ 𝓡|} max(‖O₁_J‖, ‖O₂_J‖) ≤ C‖O‖` (lines 1057-1120;
DHH (1.6)-(1.7)). Values at `J` not containing `S` are irrelevant. -/
structure IsLocalDecomposition (γ c C : ℝ) {n : ℕ} (R : Finset (Fin n)) (U : Op n) (S : Interval n)
    (O : Op n) (O₁ O₂ : Interval n → Op n) : Prop where
  supported₁ : ∀ J : Interval n, S.sites ⊆ J.sites → SupportedIn J.sites (O₁ J)
  supported₂ : ∀ J : Interval n, S.sites ⊆ J.sites → SupportedIn J.sites (O₂ J)
  sum₁ : U * O * Uᴴ = ∑ J : Interval n with S.sites ⊆ J.sites, O₁ J
  sum₂ : Uᴴ * O * U = ∑ J : Interval n with S.sites ⊆ J.sites, O₂ J
  weighted_le : ∑ J : Interval n with S.sites ⊆ J.sites,
    γ ^ (-(c * (uncovered R (J.sites \ S.sites) : ℝ))) * max ‖O₁ J‖ ‖O₂ J‖ ≤ C * ‖O‖

/-- Conclusion (ii) of DHH Theorem 1, first sentence: almost surely, for every interval `S` and every operator
`O` supported in `S`, both decompositions exist, with the same `𝓡` and `U` (lines 1057-1120). One null set
serves all `S` and `O`. -/
def ConjugationLocality (γ c C : ℝ) {n : ℕ} (B : Interval n → Set (Disorder n))
    (U : Disorder n → Op n) : Prop :=
  ∀ᵐ ω ∂disorderMeasure n, ∀ (S : Interval n) (O : Op n), SupportedIn S.sites O →
    ∃ O₁ O₂ : Interval n → Op n, IsLocalDecomposition γ c C (coveredSites B ω) (U ω) S O O₁ O₂

/-- Conclusion (ii) of DHH Theorem 1, last sentence: for fixed `O` the terms can be chosen measurably in the
disorder (line 1113). -/
def ConjugationLocalityMeasurable (γ c C : ℝ) {n : ℕ} (B : Interval n → Set (Disorder n))
    (U : Disorder n → Op n) : Prop :=
  ∀ (S : Interval n) (O : Op n), SupportedIn S.sites O →
    ∃ O₁ O₂ : Interval n → Disorder n → Op n,
      (∀ J, Measurable (O₁ J)) ∧ (∀ J, Measurable (O₂ J)) ∧
        ∀ᵐ ω ∂disorderMeasure n, IsLocalDecomposition γ c C (coveredSites B ω) (U ω) S O
          (fun J => O₁ J ω) (fun J => O₂ J ω)

open Classical in
/-- Conclusion (iii) of DHH Theorem 1 (lines 1040-1054; DHH (1.8)-(1.9)): almost surely
`U† H_n U = ∑_{x ∉ 𝓡} h_x Z_x + ∑_{J component of 𝓡} D_J + ∑_{I ⊄ 𝓡} E_I`, with measurable, diagonal,
self-adjoint terms supported in `J` and `I`, `‖D_J‖ ≤ C|J|`, and
`sup_x ∑_{I ∋ x, I ⊄ 𝓡} γ^{-c|I|} ‖E_I‖ ≤ C`. The two families are indexed by all intervals and used only on
the random index sets. -/
def DiagonalStructure (W : Interaction) (γ c C : ℝ) {n : ℕ} (B : Interval n → Set (Disorder n))
    (U : Disorder n → Op n) : Prop :=
  ∃ D E : Interval n → Disorder n → Op n,
    (∀ J, Measurable (D J)) ∧ (∀ I, Measurable (E I)) ∧
      ∀ᵐ ω ∂disorderMeasure n,
        (U ω)ᴴ * hamiltonian W γ ω * U ω =
            ∑ x : Fin n with x ∉ coveredSites B ω, (field ω x : ℂ) • pauliZ x +
              ∑ J : Interval n with IsComponent (coveredSites B ω) J, D J ω +
              ∑ I : Interval n with ¬I.sites ⊆ coveredSites B ω, E I ω ∧
          (∀ J, IsComponent (coveredSites B ω) J →
            (D J ω).IsDiag ∧ (D J ω).IsHermitian ∧ SupportedIn J.sites (D J ω) ∧
              ‖D J ω‖ ≤ C * J.len) ∧
          (∀ I : Interval n, ¬I.sites ⊆ coveredSites B ω →
            (E I ω).IsDiag ∧ (E I ω).IsHermitian ∧ SupportedIn I.sites (E I ω)) ∧
          ∀ x : Fin n, ∑ I : Interval n with x ∈ I.sites ∧ ¬I.sites ⊆ coveredSites B ω,
            γ ^ (-(c * (I.len : ℝ))) * ‖E I ω‖ ≤ C

/-- All conclusions of DHH Theorem 1 for one chain and given `B` and `U`: the diagonalization and (i), (ii),
(iii), with the same `𝓡`, `U` and `c` throughout (lines 236-238, 927-1120). -/
structure DHHConclusionsFor (W : Interaction) (γ α c C : ℝ) {n : ℕ}
    (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n) : Prop where
  diagonalizes : IsMeasurableDiagonalization W γ U
  cover : CoverCondition γ α c B
  locality : ConjugationLocality γ c C B U
  locality_measurable : ConjugationLocalityMeasurable γ c C B U
  diagonal : DiagonalStructure W γ c C B U

/-- The events (3.1), lines 937-945: if `|I| = k_m` with `m ≥ 8`, then
`B_I = {gap(D_I⁰) < γ^{k_m/2}}`, `D_I⁰ = diag_s(s·v)` with the `v` of (2.16); for all other lengths
`B_I = ∅`. The random set of Section 3 is `𝓡 = coveredSites (badEvent γ)`. -/
def badEvent (γ : ℝ) {n : ℕ} (I : Interval n) : Set (Disorder n) :=
  {ω | ∃ (m : ℕ) (h : I.len = wordLen m), 8 ≤ m ∧
    gap (diagonal fun s : SignVec m =>
        (signDot s (effField γ ω m I.first (h ▸ I.first_add_len_le)) : ℂ)) <
      γ ^ ((wordLen m : ℝ) / 2)}

/-- `S` and `T` lie on opposite sides of the interval `K`, in either order (lines 238-239). -/
def OppositeSides {n : ℕ} (K : Interval n) (S T : Finset (Fin n)) : Prop :=
  (∀ x ∈ S, x < K.first) ∧ (∀ x ∈ T, K.last < x) ∨ (∀ x ∈ T, x < K.first) ∧ ∀ x ∈ S, K.last < x

/-! ## Used in the statements below -/

/-- For `r ≥ 256` the word index `m = ⌊log₂ r⌋` of assertion (3) is at least `8`, so `k ≥ 42` and `J_{x+r}`
fits in the chain (lines 243-246). -/
theorem eight_le_log {r : ℕ} (hr : 256 ≤ r) : 8 ≤ Nat.log 2 r := by sorry

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1**, lines 222-255, all assertions in one statement: one family `W(λ)`, chosen before
`n` and `γ`, with the listed properties; (1) almost sure simplicity and (1.4) with `C = 15`; (2) at `λ = 0`
the conclusions of DHH Theorem 1 with `c = 1/6` and a numerical `C`, and (1.5) with `C = 1`, `c = 1/6`;
(3) (1.6) with `C = 27`; and the bounds on spacings and correlations in the sector of zero magnetization for
`n` even. In (2) the random set and the unitary are chosen before `α`, which is stronger than
`main_theorem_printed`. In (3), `y = x - 1`. -/
theorem main_theorem :
    ∃ W : ℝ → Interaction,
      -- affine in λ ∈ [0,1]; independence of n and γ is the order of the quantifiers
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ, 1 ≤ ℓ →
        W lam ℓ = ((1 - lam : ℝ) : ℂ) • W 0 ℓ + (lam : ℂ) • W 1 ℓ) ∧
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ, 1 ≤ ℓ →
        IsRealSymm (W lam ℓ) ∧ ‖W lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (W lam ℓ)) ∧
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → W lam 1 = pauliZ 0 ∧ W lam 2 = pauliZ 0 * pauliZ 1) ∧
      ∃ C : ℝ,  -- the numerical constant of the DHH conclusions only
        ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 →
          -- (1)
          (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
            (∀ n : ℕ, ∀ᵐ ω ∂disorderMeasure n, HasSimpleSpectrum (hamiltonian (W lam) γ ω)) ∧
            ∀ (a : ℝ) (n : ℕ), 0 < a → 129 ≤ n →
              Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
                (disorderMeasure n).real {ω | gap (hamiltonian (W lam) γ ω) < Real.exp (-(a * n))} ∧
              (Even n →
                Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
                  (disorderMeasure n).real
                    {ω | gap (neutralPart (hamiltonian (W lam) γ ω)) < Real.exp (-(a * n))})) ∧
          -- (2)
          (∀ n : ℕ, 1 ≤ n → ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
            ∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (W 0) γ α (1 / 6) C B U) ∧
          (∀ (n : ℕ) (I : Interval n) (S T : Finset (Fin n)) (A B : Op n),
            OppositeSides I S T →
            SupportedIn S A → SupportedIn T B → ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
            (∀ ψ : Disorder n → Config n → Config n → ℂ,
              (∀ ω, IsEigenbasis (hamiltonian (W 0) γ ω) (ψ ω)) →
              AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
              ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
                ENNReal.ofReal (γ ^ ((I.len : ℝ) / 6))) ∧
            (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
              (∀ ω, IsNeutralEigenbasis (hamiltonian (W 0) γ ω) (ψ ω)) →
              AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
              ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
                ENNReal.ofReal (γ ^ ((I.len : ℝ) / 6)))) ∧
          -- (3), with y = x - 1 and k = 4⌊log₂ r⌋ + 10
          ∀ (r : ℕ) (hr : 256 ≤ r) (lam : ℝ), (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam → lam ≤ 1 →
            ∀ (n y : ℕ) (hy : 9 ≤ y) (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9),
              (∀ ψ : Disorder n → Config n → Config n → ℂ,
                (∀ ω, IsEigenbasis (hamiltonian (W lam) γ ω) (ψ ω)) →
                AEMeasurable (fun ω => avgAbsCov (ψ ω)
                  (opJAt n y (by have := eight_le_log hr; omega))
                  (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
                ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
                  ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
                    (opJAt n y (by have := eight_le_log hr; omega))
                    (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) ∧
              (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
                (∀ ω, IsNeutralEigenbasis (hamiltonian (W lam) γ ω) (ψ ω)) →
                AEMeasurable (fun ω => avgAbsCov (ψ ω)
                  (opJAt n y (by have := eight_le_log hr; omega))
                  (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
                ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
                  ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
                    (opJAt n y (by have := eight_le_log hr; omega))
                    (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) := by sorry

/-! ## Spin chain, disorder, eigenbases -/

/-- `H_n` is self-adjoint for every realization of the disorder (lines 131-142). -/
theorem hamiltonian_isHermitian {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) {n : ℕ}
    (ω : Disorder n) : (hamiltonian W γ ω).IsHermitian := by sorry

/-- Each `h_x` is uniform on `[0,1]` (lines 140-141). -/
theorem map_field (n : ℕ) (x : Fin n) :
    (disorderMeasure n).map (fun ω => field ω x) = volume.restrict (Set.Icc 0 1) := by sorry

/-- Each `ξ_I` is uniform on `[0,1]` (lines 140-141). -/
theorem map_amplitude (n : ℕ) (I : Interval n) :
    (disorderMeasure n).map (fun ω => amplitude ω I) = volume.restrict (Set.Icc 0 1) := by sorry

/-- The `h_x` and `ξ_I` are mutually independent (lines 140-141). -/
theorem iIndepFun_disorder (n : ℕ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin n ⊕ Interval n) (ω : Disorder n) => (ω i : ℝ))
      (disorderMeasure n) := by sorry

/-- `H_n` depends measurably on the disorder (lines 131-142). -/
theorem measurable_hamiltonian (W : Interaction) (γ : ℝ) (n : ℕ) :
    Measurable fun ω : Disorder n => hamiltonian W γ ω := by sorry

/-- A translate is supported where it is placed (lines 139, 225). -/
theorem supportedIn_place {n : ℕ} (I : Interval n) (A : Op I.len) :
    SupportedIn I.sites (I.place A) := by sorry

/-- Translation commutes with the adjoint (line 139). -/
theorem placeAt_conjTranspose (n a : ℕ) {ℓ : ℕ} (h : a + ℓ ≤ n) (A : Op ℓ) :
    (placeAt n a h A)ᴴ = placeAt n a h Aᴴ := by sorry

end SpinCorrelations

namespace SpinCorrelations.Interval

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

/-- `len` counts the sites (line 133). -/
theorem card_sites (I : Interval n) : I.sites.card = I.len := by sorry

end SpinCorrelations.Interval

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- An orthonormal eigenbasis exists for every self-adjoint matrix (lines 209-210). -/
theorem exists_isEigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : ∃ ψ, IsEigenbasis A ψ := by sorry

/-! ## The sector of zero magnetization -/

/-- `H_n` preserves the magnetization if the interaction does (lines 226, 253-255). -/
theorem hamiltonian_preservesMagnetization {W : Interaction}
    (hW : ∀ ℓ, PreservesMagnetization (W ℓ)) (γ : ℝ) {n : ℕ} (ω : Disorder n) :
    PreservesMagnetization (hamiltonian W γ ω) := by sorry

/-- The vectors supported on `NeutralConfig n` are exactly the kernel of `∑ₓ Z_x` (lines 219-220). -/
theorem totalZ_mulVec_eq_zero_iff {n : ℕ} (ψ : Config n → ℂ) :
    totalZ n *ᵥ ψ = 0 ↔ ∀ σ, magnetization σ ≠ 0 → ψ σ = 0 := by sorry

/-- For `n` even the neutral sector has dimension `n.choose (n/2)` (lines 219-220, 1456-1463). In
particular it is at least two for even `n ≥ 2`, where the neutral gap is not a junk value. -/
theorem card_neutralConfig {n : ℕ} (hn : Even n) :
    Fintype.card (NeutralConfig n) = n.choose (n / 2) := by sorry

/-- The neutral sector is nontrivial for `n` even (lines 219-220). -/
theorem nonempty_neutralConfig {n : ℕ} (hn : Even n) : Nonempty (NeutralConfig n) := by sorry

/-- A neutral eigenbasis exists for every self-adjoint operator preserving the magnetization
(lines 219-220, 253-255). -/
theorem exists_isNeutralEigenbasis {n : ℕ} {A : Op n} (hA : A.IsHermitian)
    (hM : PreservesMagnetization A) : ∃ ψ, IsNeutralEigenbasis A ψ := by sorry

/-! ## The interactions `W(λ)` -/

/-- In a word, `s_j` and `-s_j` sit at the offsets `5 + 4(j-1)` and `6 + 4(j-1)` (lines 572-578);
here `j` is `0`-based. -/
theorem wordList_pair {m : ℕ} (s : SignVec m) (j : Fin m) :
    (wordList s)[5 + 4 * (j : ℕ)]? = some (s j) ∧
      (wordList s)[6 + 4 * (j : ℕ)]? = some (!s j) := by sorry

/-- Different `m` have words of different lengths, so rule 1 applies for at most one `m`
(lines 617-618). -/
theorem wordLen_inj {m m' : ℕ} (h : wordLen m = wordLen m') : m = m' := by sorry

/-- The sets `k_m + 𝒟_m` are disjoint, so rule 2 applies for at most one `m` (lines 617-618). -/
theorem bridgeDist_unique {m m' r r' : ℕ} (hr : r ∈ bridgeDist m) (hr' : r' ∈ bridgeDist m')
    (h : wordLen m + r = wordLen m' + r') : m = m' := by sorry

/-- The two ends of a bridge are disjoint in the main family: `k_m ≤ 2^m` for `m ≥ 8`
(lines 569-570, 613). -/
theorem wordLen_le_two_pow {m : ℕ} (hm : 8 ≤ m) : wordLen m ≤ 2 ^ m := by sorry

/-- The matrices `W_ℓ(λ)` are real symmetric contractions preserving the magnetization (lines 225-226,
617-628). -/
theorem mainW_wellFormed {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ℓ : ℕ) :
    IsRealSymm (mainW lam ℓ) ∧ ‖mainW lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (mainW lam ℓ) := by sorry

/-- The defined family has the properties listed in Theorem 1.1 (lines 223-229): affine in `λ`,
independent of `n` and `γ` (by its type), real symmetric magnetization-preserving contractions, `Z` and
`Z ⊗ Z` at lengths one and two. -/
theorem mainW_family :
    (∀ (lam : ℝ) (ℓ : ℕ),
      mainW lam ℓ = ((1 - lam : ℝ) : ℂ) • mainW 0 ℓ + (lam : ℂ) • mainW 1 ℓ) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ,
      IsRealSymm (mainW lam ℓ) ∧ ‖mainW lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (mainW lam ℓ)) ∧
    ∀ lam : ℝ, mainW lam 1 = pauliZ 0 ∧ mainW lam 2 = pauliZ 0 * pauliZ 1 := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Lines 66-67 and 198: the interactions `W(λ)` have unbounded range, at `λ = 0` and at `λ > 0`. For every
`λ ∈ [0,1]` and every `N` there is a length `ℓ > N` such that `W_ℓ(λ)` acts on all of its `ℓ` sites, i.e. is not
supported in any smaller set; in particular it is not zero. Same form as `fastW_unbounded_range`. -/
theorem mainW_unbounded_range {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (N : ℕ) :
    ∃ ℓ : ℕ, N < ℓ ∧ ∀ S : Finset (Fin ℓ), SupportedIn S (mainW lam ℓ) → S = Finset.univ := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-! ## Simple spectrum and small spacings -/

/-- For every interaction the spectrum of `H_n` is almost surely simple (lines 174-176, 705-717). -/
theorem ae_hasSimpleSpectrum {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂disorderMeasure n, HasSimpleSpectrum (hamiltonian W γ ω) := by sorry

/-- Assertion (1), first half: for each fixed `λ ∈ [0,1]` the spectrum is almost surely simple
(lines 230-233). -/
theorem mainW_ae_simple {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (n : ℕ) : ∀ᵐ ω ∂disorderMeasure n, HasSimpleSpectrum (hamiltonian (mainW lam) γ ω) := by sorry

/-- For a Hermitian matrix `gap` is the minimum of `|E_i - E_j|` over `i ≠ j`, eigenvalues repeated with
multiplicity (lines 144-145). -/
theorem gap_eq_iInf {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    gap A = ⨅ p : {p : ι × ι // p.1 ≠ p.2}, |hA.eigenvalues p.1.1 - hA.eigenvalues p.1.2| := by sorry

/-- `g_n = gap(H_n)` is a measurable function of the disorder (lines 144-148), so the events `{g_n < ε}`
are measurable. -/
theorem measurable_gap_hamiltonian {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) (n : ℕ) :
    Measurable fun ω : Disorder n => gap (hamiltonian W γ ω) := by sorry

/-- The gap in the neutral sector is a measurable function of the disorder (lines 144-148, 253-255). -/
theorem measurable_gap_neutralPart {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) (n : ℕ) :
    Measurable fun ω : Disorder n => gap (neutralPart (hamiltonian W γ ω)) := by sorry

/-- Theorem 1.1 (1), (1.4) with `C = 15`, for the defined family (lines 230-235, 251): for `0 ≤ λ ≤ 1`,
`0 < γ ≤ 1/8`, `a > 0` and `n ≥ 129`, the minimum spacing satisfies
`P(g_n < e^{-an}) ≥ exp[-15(1 + a + |log γ|)(log n)²]`. -/
theorem mainW_small_gap {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 129 ≤ n) :
    Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
      (disorderMeasure n).real
        {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-(a * n))} := by sorry

/-- The bound of `mainW_small_gap`, `P(g_n < e^{-an}) ≥ exp[-15(1 + a + |log γ|)(log n)²]`, with the minimum spacing
of the levels in the sector of zero magnetization, `n` even (lines 253-255). -/
theorem mainW_small_gap_neutral {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 129 ≤ n) (heven : Even n) :
    Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
      (disorderMeasure n).real
        {ω | gap (neutralPart (hamiltonian (mainW lam) γ ω)) < Real.exp (-(a * n))} := by sorry

/-- The event of `mainW_small_gap_sector` is measurable (lines 144-148, 262-264). -/
theorem measurableSet_hasCloseLevels {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) (n : ℕ)
    (δ : ℝ) :
    MeasurableSet
      {ω : Disorder n | ∃ M : ℤ, HasCloseLevels (sectorPart M (hamiltonian W γ ω)) δ} := by sorry

/-- The two close levels can be taken in one magnetization sector, for every `n ≥ 129`, even or odd (lines 262-264):
with at least the probability in (1.4), two levels of one sector are closer than `e^{-an}`. -/
theorem mainW_small_gap_sector {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 129 ≤ n) :
    Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
      (disorderMeasure n).real
        {ω | ∃ M : ℤ, HasCloseLevels (sectorPart M (hamiltonian (mainW lam) γ ω))
          (Real.exp (-(a * n)))} := by sorry

/-- (2.24), lines 758-765: `P(g_n < e^{-s}) ≥ exp[-15(1 + |log γ|)(log s)²]` for real `s ≥ n ≥ 129` with
`4⌈log₂ s⌉ + 10 ≤ n`, in the full spectrum and, for `n` even, in the sector of zero magnetization. -/
theorem mainW_finer_spacing {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 129 ≤ n) {s : ℝ} (hs : (n : ℝ) ≤ s)
    (hfit : 4 * ⌈Real.logb 2 s⌉₊ + 10 ≤ n) :
    Real.exp (-(15 * (1 + |Real.log γ|) * Real.log s ^ 2)) ≤
        (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-s)} ∧
      (Even n →
        Real.exp (-(15 * (1 + |Real.log γ|) * Real.log s ^ 2)) ≤
          (disorderMeasure n).real
            {ω | gap (neutralPart (hamiltonian (mainW lam) γ ω)) < Real.exp (-s)}) := by sorry

/-- For every fixed `p ≥ 1` the choice `s = n^p` is admissible in (2.24) once `n` is large
enough (lines 766-767). -/
theorem finer_spacing_admissible {p : ℝ} (hp : 1 ≤ p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      129 ≤ n ∧ (n : ℝ) ≤ (n : ℝ) ^ p ∧ 4 * ⌈Real.logb 2 ((n : ℝ) ^ p)⌉₊ + 10 ≤ n := by sorry

/-! ## Limited level attraction fails -/

/-- The restriction to `J`, put back on the chain, is the sum of the terms of (1.1) inside `J`
(lines 152-155). -/
theorem place_hamiltonianOn (W : Interaction) (γ : ℝ) {n : ℕ} (J : Interval n) (ω : Disorder n) :
    J.place (hamiltonianOn W γ J ω) =
      ∑ x ∈ J.sites, (field ω x : ℂ) • pauliZ x +
        ∑ I : Interval n with I.sites ⊆ J.sites,
          ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (W I.len) := by sorry

/-- The restriction of `H_n` to a subinterval `J` has the law of `H_{|J|}` (lines 152-155). -/
theorem map_hamiltonianOn (W : Interaction) (γ : ℝ) {n : ℕ} (J : Interval n) :
    (disorderMeasure n).map (hamiltonianOn W γ J) =
      (disorderMeasure J.len).map (hamiltonian W γ) := by sorry

/-- The law of the spectrum of the restriction depends only on the length of the subinterval
(lines 153-155). The spectrum with multiplicities is given by the characteristic polynomial. -/
theorem identDistrib_spectrum (W : Interaction) (γ : ℝ) {n n' : ℕ} (J : Interval n)
    (J' : Interval n') (h : J.len = J'.len) :
    ProbabilityTheory.IdentDistrib
      (fun ω (i : ℕ) => (hamiltonianOn W γ J ω).charpoly.coeff i)
      (fun ω (i : ℕ) => (hamiltonianOn W γ J' ω).charpoly.coeff i)
      (disorderMeasure n) (disorderMeasure n') := by sorry

/-- The clause on subintervals in `LLA` is automatic for translation-covariant interactions
(lines 152-155): full LLA is exactly the displayed bound (1.2). -/
theorem lla_iff (W : Interaction) (γ : ℝ) :
    LLA W γ ↔ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian W γ ω) < ε} ≤ C₀ ^ n * ε ^ ν := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- **Limited level attraction fails at every exponential scale** `ε = e^{-an}`, also in the sector of zero
magnetization (lines 67-69, 257-262). For given `a > 0`, `C₀` and `ν` with `aν > log C₀` the bound (1.2) at
this `ε`, whose right-hand side is then exponentially small, is violated for all large `n`; for `n` even also
by the minimum spacing in the neutral sector. (If `aν ≤ log C₀` the bound at this `ε` is at least one, so it holds
trivially.) `n₀` does not depend on `λ`. Proved from `mainW_small_gap` and `mainW_small_gap_neutral`. -/
theorem mainW_lla_fails_at_scale {C₀ ν a γ : ℝ} (hC : 0 < C₀) (ha0 : 0 < a)
    (ha : Real.log C₀ < a * ν) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      C₀ ^ n * Real.exp (-(a * n)) ^ ν <
          (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-(a * n))} ∧
        (Even n → C₀ ^ n * Real.exp (-(a * n)) ^ ν <
          (disorderMeasure n).real
            {ω | gap (neutralPart (hamiltonian (mainW lam) γ ω)) < Real.exp (-(a * n))}) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- **Limited level attraction fails** for every `λ ∈ [0,1]` and `0 < γ ≤ 1/8`: there are no `C₀` and
`ν > 0` for which the displayed bound (1.2) holds for all `n ≥ 1` and `ε > 0` (lines 257-262). -/
theorem mainW_not_lla_bound {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) :
    ¬ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < ε} ≤ C₀ ^ n * ε ^ ν := by sorry

/-- Limited level attraction in full, `LLA`, with its clause on subintervals, fails for every `λ ∈ [0,1]` and
`0 < γ ≤ 1/8` (lines 146-155, 257-262). -/
theorem mainW_not_lla {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) : ¬ LLA (mainW lam) γ := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- The displayed bound (1.2) also fails for the minimum spacing in the sector of zero magnetization
(lines 67-69, 253-262): no `C₀` and `ν > 0` serve all even `n ≥ 2` and all `ε > 0`. The case `n = 0` is excluded
because `gap` is there the junk value `0`. Proved from `mainW_lla_fails_at_scale`. -/
theorem mainW_not_lla_bound_neutral {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) :
    ¬ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 2 ≤ n → Even n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (neutralPart (hamiltonian (mainW lam) γ ω)) < ε} ≤
        C₀ ^ n * ε ^ ν := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The weakened estimate (I.42) of Borgnia et al., `QuasiPolynomialSpacingBound`, which is uniform in the
resolution `v`, also fails (lines 773-782). Nothing is claimed about a single fixed `v`. -/
theorem mainW_not_quasiPolynomial {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) : ¬ QuasiPolynomialSpacingBound (mainW lam) γ := by sorry

/-- For one prescribed `v ∈ (0,1)` and constants `ν, c₄ > 0` depending on it, the proposed upper bound is
not below the lower bound of (1.4) at `a = |log v|`, where `e^{-an} = v^n` (lines 784-786). So (1.4) does
not contradict such an estimate. This compares two numbers; it does not say that the estimate holds. -/
theorem single_scale_compatible {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    ∃ ν c₄ : ℝ, 0 < ν ∧ 0 < c₄ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∀ n : ℕ, 129 ≤ n →
      Real.exp (-(|Real.log v| * n)) = v ^ n ∧
      Real.exp (-(15 * (1 + |Real.log v| + |Real.log γ|) * Real.log n ^ 2)) ≤
        v ^ (ν * (1 + c₄ * Real.log n ^ 2)) := by sorry

/-! ## Quasi-local diagonalization at `λ = 0` -/

/-- Assertion (2) of Theorem 1.1, first half (lines 236-238, 927-1120): at `λ = 0` the conclusions of
DHH Theorem 1 hold with `c = 1/6`, every `α ∈ (0,1)` and `C = 2.001`, for all `n ≥ 1` and `0 < γ ≤ 1/8`. The
random set is that of (3.1), and one `U` serves all `α`. Proved from
`mainW_quasilocal_diagonalization_sharp`. -/
theorem mainW_quasilocal_diagonalization {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : Disorder n → Op n,
      ∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (mainW 0) γ α (1 / 6) 2.001 (badEvent γ) U := by sorry

end SpinCorrelations

end
