module

public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.AgreeW_eq_of_le
public import SpinCorrelations.Frozen.A1.AgreeW_eq_of_lt
public import SpinCorrelations.Frozen.A1.AgreeW_wellFormed
public import SpinCorrelations.Frozen.A1.Eight_le_log
public import SpinCorrelations.Frozen.A1.FastDist_unique
public import SpinCorrelations.Frozen.A1.FastW_wellFormed
public import SpinCorrelations.Frozen.A1.WordLen_sq_le_two_pow
public import SpinCorrelations.Frozen.B1.FastW_cov_decay
public import SpinCorrelations.Frozen.B1.FastW_cov_decay_neutral
public import SpinCorrelations.Frozen.B1.FastW_quasilocal_diagonalization
public import SpinCorrelations.Frozen.B1.FastW_quasilocal_diagonalization_cover
public import SpinCorrelations.Frozen.B1.FastW_quasilocal_diagonalization_sharp
public import SpinCorrelations.Frozen.B2.FastW_charge_transfer
public import SpinCorrelations.Frozen.B2.FastW_cut
public import SpinCorrelations.Frozen.B2.FastW_interleaved_upper
public import SpinCorrelations.Frozen.B2.FastW_memory
public import SpinCorrelations.Frozen.B2.FastW_memory_persists
public import SpinCorrelations.Frozen.B2.FastW_unbounded_range
public import SpinCorrelations.Frozen.B2.MainW_charge_transfer
public import SpinCorrelations.Frozen.B2.MainW_cut
public import SpinCorrelations.Frozen.B2.MainW_memory
public import SpinCorrelations.Frozen.B2.MainW_memory_persists
public import SpinCorrelations.Frozen.B2.Memory_bound_pos
public import SpinCorrelations.Frozen.C3.AgreeW_family
public import SpinCorrelations.Frozen.C3.AgreeW_place_eq
public import SpinCorrelations.Frozen.C3.Correlations
public import SpinCorrelations.Frozen.C3.FastW_ae_simple
public import SpinCorrelations.Frozen.C3.FastW_decay
public import SpinCorrelations.Frozen.C3.FastW_family
public import SpinCorrelations.Frozen.C3.FastW_no_stretched_spacing
public import SpinCorrelations.Frozen.C3.FastW_small_gap
public import SpinCorrelations.Frozen.C3.One_le_log_sq
public import SpinCorrelations.Frozen.C3.Tendsto_exp_loglog_sq_div_rpow

/-!
The theorems of `Challenge.lean` are proved in the library `SpinCorrelations`, under the same names and from the same
definitions. This file imports the modules that contain them. `lake comparator` checks that every statement and every
definition behind it is the same on both sides, and checks the proofs.
-/
