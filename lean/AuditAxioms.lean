/-
  AuditAxioms.lean
  Exhaustive axiom-purity audit for all 50 headline theorems across:
    - OrderedFieldFoundations.lean (Theorems 1-10)
    - DiscreteLSIAndRothaus.lean (Theorems 11-20)
    - WindowedConditionalAssembly.lean (Theorems 21-30)
    - TransferMatrixDoobBackend.lean (Theorems 31-42)
    - SharpObstructionsAndScope.lean (Theorems 43-50)
  Every audited theorem must depend strictly on standard Lean 4 axioms
  within [propext, Classical.choice, Quot.sound] (0 sorryAx, 0 ofReduceBool, 0 trustCompiler).
-/

import OrderedFieldFoundations
import DiscreteLSIAndRothaus
import WindowedConditionalAssembly
import TransferMatrixDoobBackend
import SharpObstructionsAndScope

open LSIDoobAssembly

-- OrderedFieldFoundations (1-10)
#print axioms quadratic_nonneg_of_disc_le
#print axioms finSum_cauchy_schwarz_sq
#print axioms discrete_variance_shift_invariance
#print axioms discrete_variance_expand
#print axioms discrete_cov_cauchy_schwarz
#print axioms discrete_law_of_total_variance
#print axioms reversible_self_adjoint
#print axioms reversible_dirichlet_nonneg
#print axioms reversible_dirichlet_inner_identity
#print axioms bernoulli_pow_lower_bound

-- DiscreteLSIAndRothaus (11-20)
#print axioms lsi_implies_poincare_linearization
#print axioms rational_log_mean_mlsi_kernel
#print axioms mlsi_dominates_two_lsi
#print axioms poincare_dominates_mlsi_linearization
#print axioms rothaus_defective_to_tight_lsi
#print axioms rothaus_tight_constant_monotone_and_bounds
#print axioms bernoulli_two_point_exact_poincare
#print axioms bernoulli_symmetric_lsi_mlsi_gap_coincidence
#print axioms bernoulli_asymmetric_lsi_rational_ceiling
#print axioms product_two_block_poincare_tensorization

-- WindowedConditionalAssembly (21-30)
#print axioms two_subspace_angle_norm_bound
#print axioms two_window_variance_contraction
#print axioms two_window_poincare_assembly
#print axioms two_window_entropy_quasi_factorization
#print axioms recursive_d_dim_binary_cover_lsi
#print axioms two_spin_ising_saturates_two_window_bound
#print axioms dobrushin_linf_power_contraction
#print axioms dobrushin_neumann_partial_sum_bound
#print axioms dobrushin_exponential_correlation_bound
#print axioms windowed_assembly_to_mass_gap_chain

-- TransferMatrixDoobBackend (31-42)
#print axioms row_normalized_detailed_balance
#print axioms doob_transform_stochastic
#print axioms doob_transform_reversible_gibbs
#print axioms doob_transform_exact_isospectral
#print axioms constant_row_sum_doob_coincidence
#print axioms two_by_two_row_norm_underestimates_gap
#print axioms two_by_two_rational_witness_underestimate
#print axioms three_by_three_rational_witness_overestimate
#print axioms z2_slab_2plus1_det_and_phys_ratio
#print axioms z2_slab_2plus1_row_norm_collapse
#print axioms reflection_positivity_gram_and_log_convexity
#print axioms gauge_commuting_kernel_preserves_phys

-- SharpObstructionsAndScope (43-50)
#print axioms clustering_power_domination_gap
#print axioms broken_window_interface_collapse
#print axioms fiber_oscillation_linear_in_beta_z2_su
#print axioms holley_stroock_naive_beta_collapse
#print axioms v1_sec9_plaquette_count_and_prefactor
#print axioms v1_sec9_geom_factor_rational_bracket
#print axioms non_rp_signed_transfer_breaks_monotonicity
#print axioms conditional_assembly_scope_ledger_irreducible
