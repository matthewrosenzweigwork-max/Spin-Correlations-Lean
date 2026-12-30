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
# The definitions

All definitions behind the 155 theorems of the formalization, with the three theorems that occur inside them. The files
`Challenge.lean` in `SpinCorrelationsComparator` repeat the ones they need, word for word and in the same order.

Conventions. "Lines" are those of the TeX source `paper/tex/Spin_Correlations_20261229_1437_MST.tex`; numbers
such as (1.6) are those of the published PDF. The sites of a chain are `Fin n`, so the site `x ∈ [1,n]` of the paper has
the value `x - 1`. `true` is a spin up, `false` a spin down. Operators are complex matrices in the spin basis, and `‖·‖` is the
operator norm. Expectations of quantities whose measurability is part of the claim are integrals `∫⁻` with values in
`[0,∞]`. DHH is the paper of De Roeck, Hannani and Huveneers (arXiv:2612.37679v1).
-/

@[expose] public section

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

/-- `M_b = ∑_{x ≤ b} Z_x`, the first `b` sites (line 1686). -/
def leftZ (n b : ℕ) : Op n := ∑ x : Fin n with x.val < b, pauliZ x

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
theorem first_add_len_le (I : Interval n) : (I.first : ℕ) + I.len ≤ n := by
  have h1 := I.last.isLt
  have h2 : (I.first : ℕ) ≤ I.last := I.le
  unfold len; omega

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
instance instIsProbabilityMeasureDisorderDisorderMeasure (n : ℕ) : IsProbabilityMeasure (disorderMeasure n) := by
  unfold disorderMeasure; infer_instance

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

/-- The Heisenberg evolution `τ_t(O) = e^{itH} O e^{-itH}` (lines 1685-1686). -/
noncomputable def heisenberg {n : ℕ} (H : Op n) (t : ℝ) (O : Op n) : Op n :=
  NormedSpace.exp ((Complex.I * t) • H) * O * NormedSpace.exp ((-(Complex.I * t)) • H)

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

/-- `K(v,t) = diag_s(s·v) + tV`, (2.4), lines 498-502. -/
noncomputable def opK {m : ℕ} (v : Fin m → ℝ) (t : ℝ) : Matrix (SignVec m) (SignVec m) ℂ :=
  diagonal (fun s => (signDot s v : ℂ)) + (t : ℂ) • opV m

/-- `M = diag(d_1,…,d_D) + tS`, `d_j = s^j·v`, `S_{ij} = 1_{i=j+1}`, (2.5), lines 503-511.
Rows and columns are `0`-based: entry `(i,j)` here is entry `(i+1,j+1)` there. -/
noncomputable def matM {m : ℕ} (v : Fin m → ℝ) (t : ℝ) :
    Matrix (Fin (2 ^ (m - 1))) (Fin (2 ^ (m - 1))) ℂ := fun i j =>
  (if i = j then (signDot (signSeq m (i + 1)) v : ℂ) else 0) +
    (t : ℂ) * (if (i : ℕ) = j + 1 then 1 else 0)

/-- `P_0`, the orthogonal projection onto the span of `p_1`, `q_D` (line 512). -/
noncomputable def projP0 (m : ℕ) : Matrix (SignVec m) (SignVec m) ℂ :=
  ketbra (pVec m 1) (pVec m 1) + ketbra (qVec m (2 ^ (m - 1))) (qVec m (2 ^ (m - 1)))

/-- `s_min(M)`: the least singular value, i.e. the least square root of an eigenvalue of `M* M`
(lines 521-529). -/
noncomputable def sMin {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ :=
  ⨅ i, √((isHermitian_conjTranspose_mul_self M).eigenvalues i)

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
theorem wordList_length {m : ℕ} (s : SignVec m) : (wordList s).length = wordLen m := by
  simp [wordList, wordLen, List.length_flatMap, Function.comp_def]; omega

/-- The word `w_m(s)` as a configuration of `k_m` spins (lines 572-583). -/
def word {m : ℕ} (s : SignVec m) : Config (wordLen m) :=
  fun i => (wordList s).get (i.cast (wordList_length s).symm)

/-- The isometry `|s⟩ ↦ |w_m(s)⟩` onto `𝓚_m`, the span of the `|w_m(s)⟩` (lines 596-600). -/
def wordIso (m : ℕ) : Matrix (Config (wordLen m)) (SignVec m) ℂ :=
  fun σ s => if σ = word s then 1 else 0

/-- An operator on `𝓚_m`, extended by zero on the orthogonal complement (lines 603-604). -/
def wordOp {m : ℕ} (A : Matrix (SignVec m) (SignVec m) ℂ) : Op (wordLen m) :=
  wordIso m * A * (wordIso m)ᴴ

/-- `P_I` for the word interval `I` of length `k_m` with `a` sites to its left: the projection onto `𝓚_m`
on `I`, tensored with the identity elsewhere (lines 602-603). -/
def wordProjAt (n m a : ℕ) (h : a + wordLen m ≤ n) : Op n :=
  placeAt n a h (wordOp (1 : Matrix (SignVec m) (SignVec m) ℂ))

/-- `V_I` for the word interval `I` of length `k_m` with `a` sites to its left: the operator `V` of (2.3) on `𝓚_m`,
extended by zero, on `I`, tensored with the identity elsewhere (lines 603-604). -/
noncomputable def wordVAt (n m a : ℕ) (h : a + wordLen m ≤ n) : Op n :=
  placeAt n a h (wordOp (opV m))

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

/-- The variant that agrees up to length `R` (lines 1746-1750): the interactions at different `λ` agree on
intervals of length at most `R`, because the bridge term is omitted at those lengths. All words and all
longer bridges are kept, so the range is still unbounded; this is not a finite-range model. -/
noncomputable def agreeW (R : ℕ) (lam : ℝ) : Interaction
  | 0 => 0
  | 1 => pauliZ 0
  | 2 => pauliZ 0 * pauliZ 1
  | ℓ + 3 => ∑ m ∈ Finset.Icc 8 (ℓ + 3),
      (wordTerm m (ℓ + 3) +
        (lam : ℂ) • if ℓ + 3 ≤ R then 0 else bridgeTerm m (bridgeDist m) (ℓ + 3))

/-- `w_ℓ = exp(-exp((log ℓ)²))` (lines 1775-1778). -/
noncomputable def fastWeight (ℓ : ℕ) : ℝ := Real.exp (-Real.exp (Real.log ℓ ^ 2))

/-- **The fast family** (lines 1770-1778): only words with `m = j²`, `j ≥ 12`, bridge distances
`2^j ≤ r < 2^{j+1}`, and both rules multiplied by `w_ℓ` at lengths `ℓ > 2`. -/
noncomputable def fastW (lam : ℝ) : Interaction
  | 0 => 0
  | 1 => pauliZ 0
  | 2 => pauliZ 0 * pauliZ 1
  | ℓ + 3 => (fastWeight (ℓ + 3) : ℂ) • ∑ j ∈ Finset.Icc 12 (ℓ + 3),
      (wordTerm (j ^ 2) (ℓ + 3) +
        (lam : ℂ) • bridgeTerm (j ^ 2) (Finset.Ico (2 ^ j) (2 ^ (j + 1))) (ℓ + 3))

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

/-- The amplitude `ξ_I` of the word interval `I` of length `k_m` with `a` sites to its left. In (2.16)
`t = γ^{k_m} ξ_I`; in the fast family there is the further factor `w_{k_m}` (lines 674-677, 1779). -/
noncomputable def wordAmplitude {n : ℕ} (ω : Disorder n) (m a : ℕ) (h : a + wordLen m ≤ n) : ℝ :=
  amplitude ω (Interval.ofStartLen a (wordLen m) (by unfold wordLen; omega) h)

/-- No interaction: `H_n = ∑ₓ h_x Z_x` (lines 91-96). -/
def freeW : Interaction := fun _ => 0

/-- The energy `∑ₓ h_x σ_x` of a spin configuration in the fields alone (lines 91-96, 104-120). -/
noncomputable def freeEnergy {n : ℕ} (ω : Disorder n) (σ : Config n) : ℝ :=
  ∑ x, field ω x * (spin (σ x) : ℝ)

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

/-- The normalized sum (`plus = true`) or difference of two basis vectors (lines 105-107). -/
noncomputable def superposition {n : ℕ} (σ τ : Config n) (plus : Bool) : Config n → ℂ :=
  ((√2 : ℝ) : ℂ)⁻¹ • (ket σ + ((spin plus : ℤ) : ℂ) • ket τ)

/-- `P` is the spectral projection of `A` for the set `S` of real numbers: it fixes the eigenvectors
with eigenvalue in `S` and annihilates the others (line 528). For Hermitian `A` this determines `P`. -/
def IsSpectralProjection {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (S : Set ℝ)
    (P : Matrix ι ι ℂ) : Prop :=
  ∀ (E : ℝ) (ψ : ι → ℂ), A *ᵥ ψ = (E : ℂ) • ψ → (E ∈ S → P *ᵥ ψ = ψ) ∧ (E ∉ S → P *ᵥ ψ = 0)

/-- `ΔΦ_I = γ^{|I|} ξ_I (W_I(λ) - W_I(0))` (lines 279-280). -/
noncomputable def deltaPhi (lam γ : ℝ) {n : ℕ} (ω : Disorder n) (I : Interval n) : Op n :=
  ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • (I.place (mainW lam I.len) - I.place (mainW 0 I.len))

/-- The weakened estimate discussed at lines 769-776, in the uniform reading: there are `ν, c₄ > 0` and
`v₀ ∈ (0,1)` with `P(g_n < v^n) ≤ v^{ν(1 + c₄ (log n)²)}` for all `n ≥ 1` and all `0 < v ≤ v₀`, with the same
constants. This is weaker than `LLA` and is not called LLA. -/
def QuasiPolynomialSpacingBound (W : Interaction) (γ : ℝ) : Prop :=
  ∃ ν c₄ v₀ : ℝ, 0 < ν ∧ 0 < c₄ ∧ 0 < v₀ ∧ v₀ < 1 ∧
    ∀ n : ℕ, 1 ≤ n → ∀ v : ℝ, 0 < v → v ≤ v₀ →
      (disorderMeasure n).real {ω | gap (hamiltonian W γ ω) < v ^ n} ≤
        v ^ (ν * (1 + c₄ * Real.log n ^ 2))

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- The places `(m, a)` for a word in a chain of `n` sites: `m ≥ 8`, and `a` sites to the left of the word
interval of length `k_m` (lines 569-576, 601-603). -/
abbrev WordPlace (n : ℕ) : Type := {p : ℕ × ℕ // 8 ≤ p.1 ∧ p.2 + wordLen p.1 ≤ n}

/-- The joint eigenspace, within the sector of zero magnetization, of all the projections `P_I`, with the
eigenvalue `1` where `e` is `true` and `0` where it is `false` (lines 306-311). -/
noncomputable def neutralWordSpace (n : ℕ) (e : WordPlace n → Bool) : Submodule ℂ (Config n → ℂ) :=
  LinearMap.ker (toLin' (totalZ n)) ⊓
    ⨅ p : WordPlace n, Module.End.eigenspace (toLin' (wordProjAt n p.1.1 p.1.2 p.2.2))
      (if e p then 1 else 0)

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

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

/-- The conclusions of DHH Theorem 1 at coupling `γ` with constants `α`, `c`, `C`: for every `n ≥ 1` there are a
random set `𝓡` and a measurable unitary `U` with (i), (ii), (iii) (lines 236-238). As in DHH, `𝓡` and `U`
may depend on all the parameters. -/
def DHHConclusions (W : Interaction) (γ α c C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
    DHHConclusionsFor W γ α c C B U

open Classical in
/-- Conclusion (iii) of DHH Theorem 1 with the bounds as printed in lines 1040-1054: the decomposition is that of
`DiagonalStructure`, but the bound for the components, `‖D_J‖ ≤ C₁|J|`, and the bound for the weighted sums have
separate constants, and **one** decomposition `D`, `E` serves every exponent `c ∈ s`, with the bound `C₂ c`. For
`s = {c}` and equal constants this is `DiagonalStructure` (`diagonalStructureOn_singleton`). -/
def DiagonalStructureOn (W : Interaction) (γ : ℝ) (s : Set ℝ) (C₁ : ℝ) (C₂ : ℝ → ℝ) {n : ℕ}
    (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n) : Prop :=
  ∃ D E : Interval n → Disorder n → Op n,
    (∀ J, Measurable (D J)) ∧ (∀ I, Measurable (E I)) ∧
      ∀ᵐ ω ∂disorderMeasure n,
        (U ω)ᴴ * hamiltonian W γ ω * U ω =
            ∑ x : Fin n with x ∉ coveredSites B ω, (field ω x : ℂ) • pauliZ x +
              ∑ J : Interval n with IsComponent (coveredSites B ω) J, D J ω +
              ∑ I : Interval n with ¬I.sites ⊆ coveredSites B ω, E I ω ∧
          (∀ J, IsComponent (coveredSites B ω) J →
            (D J ω).IsDiag ∧ (D J ω).IsHermitian ∧ SupportedIn J.sites (D J ω) ∧
              ‖D J ω‖ ≤ C₁ * J.len) ∧
          (∀ I : Interval n, ¬I.sites ⊆ coveredSites B ω →
            (E I ω).IsDiag ∧ (E I ω).IsHermitian ∧ SupportedIn I.sites (E I ω)) ∧
          ∀ c ∈ s, ∀ x : Fin n, ∑ I : Interval n with x ∈ I.sites ∧ ¬I.sites ⊆ coveredSites B ω,
            γ ^ (-(c * (I.len : ℝ))) * ‖E I ω‖ ≤ C₂ c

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
    i * (wordLen m + d) + o < n := by
  have hi : (i : ℕ) + 1 ≤ n / (wordLen m + d) := i.isLt
  have h1 : ((i : ℕ) + 1) * (wordLen m + d) ≤ n :=
    (Nat.mul_le_mul_right _ hi).trans (Nat.div_mul_le_self _ _)
  have h2 : ((i : ℕ) + 1) * (wordLen m + d) = i * (wordLen m + d) + (wordLen m + d) := by ring
  omega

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

/-- The number of up spins to the right of the cut between the `b`-th and the next site,
`N_R = ∑_{x > b} (1 + Z_x)/2` (lines 1727-1730). -/
noncomputable def rightCharge (n b : ℕ) : Op n :=
  ∑ x : Fin n with b ≤ x.val, (1 / 2 : ℂ) • (1 + pauliZ x)

/-- The maximal net charge transfer across the cut,
`sup_{t, ψ₀} |⟨ψ₀, (N_R(t) - N_R(0)) ψ₀⟩|` over real times and unit vectors, as a value in `[0,∞]`
(lines 1727-1730, citing (3) of Jiang, Surace and Motrunich). -/
noncomputable def maxChargeTransfer {n : ℕ} (H : Op n) (b : ℕ) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (ψ : {ψ : Config n → ℂ // braket ψ ψ = 1}),
    ENNReal.ofReal ‖braket ψ.1 ((heisenberg H t (rightCharge n b) - rightCharge n b) *ᵥ ψ.1)‖

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- `Z_{a_1} Z_{a_2}` on a word of length `k_m`, `m ≥ 2`: the letters `s_1`, `s_2` have the offsets `5` and `9`
(lines 1490-1491). -/
def wordZZ (m : ℕ) (hm : 2 ≤ m) : Op (wordLen m) :=
  pauliZ ⟨5, by unfold wordLen; omega⟩ * pauliZ ⟨9, by unfold wordLen; omega⟩

/-- The locality hypothesis (1.9), lines 364-370, literally: almost surely, for every `1 ≤ x < n`,
`U† J_x U = ∑_{I ⊇ S_x} A_{x,I}` with `A_{x,I}` supported in `I` and
`∑_{I ⊇ S_x} γ^{-c ℓ_n(I \ S_x)} ‖A_{x,I}‖ ≤ C_n`. The site `x + 1` of the paper has the value `x`; `C_n`
may be random and may take the value `∞`. Only this conjugation and only the translates of `J` occur
(lines 357-359). -/
def TranslateLocality (γ c : ℝ) {n : ℕ} (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
    (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞) : Prop :=
  ∀ᵐ ω ∂disorderMeasure n, ∀ (x : ℕ) (h : x + 2 ≤ n),
    let S := (Interval.ofStartLen x 2 two_pos h).sites
    (∀ I : Interval n, S ⊆ I.sites → SupportedIn I.sites (A x I ω)) ∧
      (U ω)ᴴ * opJAt n x h * U ω = ∑ I : Interval n with S ⊆ I.sites, A x I ω ∧
      ENNReal.ofReal (∑ I : Interval n with S ⊆ I.sites,
        γ ^ (-(c * (uncovered (coveredSites B ω) (I.sites \ S) : ℝ))) * ‖A x I ω‖) ≤ Cn ω

/-- `ρ = ∑_{j ≥ 1} j γ^{c j^α}`, (1.11), lines 383-386; the term `j = 0` is zero. -/
noncomputable def coverSeries (γ α c : ℝ) : ℝ := ∑' j : ℕ, (j : ℝ) * γ ^ (c * (j : ℝ) ^ α)

/-- The events of lines 397-403, with `u = γ^c`: `{h_x < u}` for `{x}`, `{max(h_x, h_{x+1}) ≥ u}` for `[x,x+1]`,
and empty events for all longer intervals. -/
def sureCoverEvent (u : ℝ) {n : ℕ} (I : Interval n) : Set (Disorder n) :=
  {ω | I.len = 1 ∧ field ω I.first < u ∨
    I.len = 2 ∧ u ≤ max (field ω I.first) (field ω I.last)}

/-- `r = n - 4⌈log₂ n⌉ - 10`, line 1500; used for large `n`, where the difference is a true one. -/
def obstructionDist (n : ℕ) : ℕ := n - 4 * Nat.clog 2 n - 10

/-- `k = 4⌊log₂ r⌋ + 10` for this `r`, line 1501. -/
def obstructionWordLen (n : ℕ) : ℕ := wordLen (Nat.log 2 (obstructionDist n))

/-- The interval `D_n` strictly between `I_L` and `I_R`, with `h` sites deleted at each end: the sites with values
`k + h, …, r - h - 1`. For `h = 0` it is `D_n`, for `h = ⌈A (log n)^{2/α}⌉` it is `Q_n` (lines 1504-1506,
1578-1580). -/
def middleSites (n h : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => obstructionWordLen n + h ≤ x ∧ (x : ℕ) + h < obstructionDist n

/-- `qT/(4m)`, `q = 2^{-12}γ⁸`, `T = γ^{k_m}`: the bound imposed on the `|v_j|` in (2.17) in Section 4
(lines 685-692, 1330). -/
noncomputable def fieldWindow (γ : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 * γ ^ wordLen m / (4 * m)

/-- The event `E_n^-` (lines 1653-1654): `ξ_{I_L} ≥ 3/4` and the field restriction on `I_L = [1,k]`. Empty if
`I_L` does not fit in the chain. -/
def leftWordEvent (γ : ℝ) (n : ℕ) : Set (Disorder n) :=
  {ω | ∃ h : 0 + wordLen (Nat.log 2 (obstructionDist n)) ≤ n, 3 / 4 ≤ wordAmplitude ω _ 0 h ∧
    ∀ j, |effField γ ω _ 0 h j| ≤ fieldWindow γ (Nat.log 2 (obstructionDist n))}

/-- The event `E_n` (lines 1332-1336, 1498-1509): `ξ_{I_L} ∈ [3/4,1]`, `ξ_{I_R} ∈ [1/4,3/8]`, `ξ_F ∈ [1/2,1]` for
the hull `F = [1,r+k]`, and both field restrictions. In Lean this is an event of the disorder, not to be
confused with an eigenbasis. -/
def resonanceEvent (γ : ℝ) (n : ℕ) : Set (Disorder n) :=
  {ω | ∃ (hL : 0 + wordLen (Nat.log 2 (obstructionDist n)) ≤ n)
      (hR : obstructionDist n + wordLen (Nat.log 2 (obstructionDist n)) ≤ n),
    3 / 4 ≤ wordAmplitude ω _ 0 hL ∧
    1 / 4 ≤ wordAmplitude ω _ _ hR ∧ wordAmplitude ω _ _ hR ≤ 3 / 8 ∧
    1 / 2 ≤ amplitude ω (Interval.ofStartLen 0
      (obstructionDist n + wordLen (Nat.log 2 (obstructionDist n))) (by unfold wordLen; omega) (by omega)) ∧
    (∀ j, |effField γ ω _ 0 hL j| ≤ fieldWindow γ (Nat.log 2 (obstructionDist n))) ∧
    ∀ j, |effField γ ω _ _ hR j| ≤ fieldWindow γ (Nat.log 2 (obstructionDist n))}

/-- The family with the single event `E` attached to the interval `[1,L]`, all others empty (lines 1667-1668). -/
def singleEvent {n : ℕ} (L : ℕ) (E : Set (Disorder n)) (I : Interval n) : Set (Disorder n) :=
  {ω | (I.first : ℕ) = 0 ∧ I.len = L ∧ ω ∈ E}

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The hypotheses of Proposition 2.2 on the laws of `v` and `t` (lines 798-800), literally: the law
of `v` has bounded support and a bounded density that is bounded from below by a positive constant near the
origin; `t` is positive and bounded above (almost surely). `‖v‖` is the maximum norm. -/
structure IsAdmissibleLaw {m : ℕ} (μv : Measure (Fin m → ℝ)) (μt : Measure ℝ) : Prop where
  bounded_support : ∃ r : ℝ, ∀ᵐ v ∂μv, ‖v‖ ≤ r
  density : ∃ f : (Fin m → ℝ) → ℝ≥0∞, Measurable f ∧ μv = volume.withDensity f ∧
    (∃ B : ℝ, ∀ᵐ v, f v ≤ ENNReal.ofReal B) ∧
      ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ᵐ v, ‖v‖ < δ → ENNReal.ofReal κ ≤ f v
  pos : ∀ᵐ t ∂μt, 0 < t
  bounded_above : ∃ t₁ : ℝ, ∀ᵐ t ∂μt, t ≤ t₁

/-- `F(v) = ∏_{j=1}^D |s^j · v|`, `D = 2^{m-1}`, (2.29), lines 825-829. -/
noncomputable def formProduct {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 (2 ^ (m - 1)), |signDot (signSeq m j) v|

end SpinCorrelations

end
