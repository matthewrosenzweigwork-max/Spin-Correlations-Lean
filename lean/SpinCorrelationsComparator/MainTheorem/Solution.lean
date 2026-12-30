module

public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.BridgeDist_unique
public import SpinCorrelations.Frozen.A1.Card_neutralConfig
public import SpinCorrelations.Frozen.A1.Eight_le_log
public import SpinCorrelations.Frozen.A1.Exists_isEigenbasis
public import SpinCorrelations.Frozen.A1.Exists_isNeutralEigenbasis
public import SpinCorrelations.Frozen.A1.Gap_eq_iInf
public import SpinCorrelations.Frozen.A1.Hamiltonian_isHermitian
public import SpinCorrelations.Frozen.A1.Hamiltonian_preservesMagnetization
public import SpinCorrelations.Frozen.A1.IIndepFun_disorder
public import SpinCorrelations.Frozen.A1.Interval_card_sites
public import SpinCorrelations.Frozen.A1.Lla_iff
public import SpinCorrelations.Frozen.A1.MainW_wellFormed
public import SpinCorrelations.Frozen.A1.Map_amplitude
public import SpinCorrelations.Frozen.A1.Map_field
public import SpinCorrelations.Frozen.A1.Measurable_gap_hamiltonian
public import SpinCorrelations.Frozen.A1.Measurable_gap_neutralPart
public import SpinCorrelations.Frozen.A1.Measurable_hamiltonian
public import SpinCorrelations.Frozen.A1.Nonempty_neutralConfig
public import SpinCorrelations.Frozen.A1.PlaceAt_conjTranspose
public import SpinCorrelations.Frozen.A1.Place_hamiltonianOn
public import SpinCorrelations.Frozen.A1.SupportedIn_place
public import SpinCorrelations.Frozen.A1.TotalZ_mulVec_eq_zero_iff
public import SpinCorrelations.Frozen.A1.WordLen_inj
public import SpinCorrelations.Frozen.A1.WordLen_le_two_pow
public import SpinCorrelations.Frozen.A1.WordList_pair
public import SpinCorrelations.Frozen.A2.Ae_hasSimpleSpectrum
public import SpinCorrelations.Frozen.A2.Finer_spacing_admissible
public import SpinCorrelations.Frozen.A2.IdentDistrib_spectrum
public import SpinCorrelations.Frozen.A2.MainW_ae_simple
public import SpinCorrelations.Frozen.A2.MainW_family
public import SpinCorrelations.Frozen.A2.MainW_finer_spacing
public import SpinCorrelations.Frozen.A2.MainW_lla_fails_at_scale
public import SpinCorrelations.Frozen.A2.MainW_not_lla
public import SpinCorrelations.Frozen.A2.MainW_not_lla_bound
public import SpinCorrelations.Frozen.A2.MainW_not_lla_bound_neutral
public import SpinCorrelations.Frozen.A2.MainW_not_quasiPolynomial
public import SpinCorrelations.Frozen.A2.MainW_small_gap
public import SpinCorrelations.Frozen.A2.MainW_small_gap_neutral
public import SpinCorrelations.Frozen.A2.MainW_small_gap_sector
public import SpinCorrelations.Frozen.A2.Map_hamiltonianOn
public import SpinCorrelations.Frozen.A2.MeasurableSet_hasCloseLevels
public import SpinCorrelations.Frozen.A2.Single_scale_compatible
public import SpinCorrelations.Frozen.B1.MainW_quasilocal_diagonalization
public import SpinCorrelations.Frozen.B2.MainW_unbounded_range
public import SpinCorrelations.Frozen.J.Main_theorem

/-!
The theorems of `Challenge.lean` are proved in the library `SpinCorrelations`, under the same names and from the same
definitions. This file imports the modules that contain them. `lake comparator` checks that every statement and every
definition behind it is the same on both sides, and checks the proofs.
-/
