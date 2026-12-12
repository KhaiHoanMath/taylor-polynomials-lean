import TaylorGalois

/-! # Selected proof statements with all hypotheses visible -/

open TaylorGalois

-- Prescribed sections and analytic conclusions
#check Hutchinson.hutchinson
#check Hutchinson.Morse.morse_lemma
#check Hutchinson.Morse.realize_morse
#check Prescription.realize
#check Prescription.Realization.real_roots
#check Prescription.Realization.irreducible_iff
#check Prescription.Realization.transitive_iff
#check Prescription.Realization.entire
#check Prescription.Realization.totally_real
#check Prescription.Realization.approximation
#check Prescription.transitivity_cluster

-- Local and permutation criteria
#check Reciprocal.TwoEdge.factor_degrees
#check Reciprocal.TwoEdge.dvd_gal
#check alternating_of_short_cycle
#check alternating_of_prime_cycle
#check alternating_of_two_cycles
#check gal_alternating_iff_order_witness
#check Sign.square_discr_iff_gal_le_alternating_of_splits

-- General reciprocal rows and binomial sections
#check Reciprocal.half_irreducible_field
#check Reciprocal.irreducible_of_interval
#check Reciprocal.exception_bound_of_local_tests
#check row_alternating
#check Binomial.discr_B
#check Binomial.gal_T_transfer
#check binomial_even
#check Binomial.central_irreducible
#check Binomial.central_irreducible_field

-- The central-binomial section
#check Central.sign_iff
#check Central.count_sign
#check Central.large_prime_divides
#check Central.half_alternating
#check Central.exact_of_pair
#check Central.exact_range
#check Central.quartic
#check Central.quintic
#check Central.frobenius_witness
#check Central.frob_transitive
#check Central.reciprocal_irreducible
#check Central.no_irreducible_reduction
#check Central.exceptional_reciprocal
#check Central.sextic
#check Central.degree_ten
#check Central.septic
#check Central.consecutive
#check Central.certified
#check gal_card_base_change
#check alternating_base_change
#check Central.odd_nonsquare_field
#check Central.fieldTest
#check Central.certified_field
#check Reciprocal.index_dvd_relative
#check Central.relative_divides
#check Central.half_alternating_field
#check Central.unramified_classification
#check Central.count_alternating

-- Catalan sections
#check Catalan.root_bound
#check Catalan.reduced_squarefree
#check Catalan.no_two_blocks
#check Catalan.gal_Q_of_window_cycles
#check Catalan.symmetric_Q_small
#check Frequency.Period.period_two
#check Means.two_means
#check Means.limits
#check Means.endpoint_iff
#check Means.all_endpoint_iff

-- Frequencies
#check Frequency.exists_cluster
#check Frequency.Classified.converges_iff
#check Frequency.energy_tendsto_zero_iff

#print axioms Hutchinson.Morse.realize_morse
#print axioms Prescription.transitivity_cluster
#print axioms Central.exact_range
#print axioms Central.certified
#print axioms Central.certified_field
#print axioms Central.unramified_classification
#print axioms Central.exceptional_reciprocal
#print axioms Catalan.no_two_blocks

-- Main results and their precise hypotheses
#check Prescription.theorem_A
#print Prescription.GaloisRealization
#check Reciprocal.theorem_B
#print Reciprocal.RowClassification
#print Reciprocal.UniformCount
#print Reciprocal.LogCount
#check Binomial.CountField.theoremC
#print Binomial.CountField.Conclusions
#check Central.exact_all
#check Central.field_of_ramificationBound
#check Central.count_alternating_all
#check Central.irreducible_reduction_iff_le_32
#check Central.theorem_D
#check Central.reduction_density
#check Central.reduction_dirichlet_density
#check Central.irreducible_reduction_iff
#check Marks.natural_frobenius
#check Marks.weighted_prime_norm_limit
#check Binomial.CountField.approximation_error
#check Binomial.CountField.leading_formula
#check Prescription.frequency_interval
#print Central.RelativePrimeDensity
#print Central.ExactGroup
#print Central.FieldGroup
#print Central.fieldTest
#print Reciprocal.Admissible
#print PrimeSupply.threshold
#print Prescription.PointedImage
#print Prescription.AnalyticConclusions
#print Binomial.CountField.criterion
#print Binomial.CountField.constant
#print axioms Central.theorem_D
#check Catalan.theorem_E
#print axioms Prescription.theorem_A
#print axioms Reciprocal.theorem_B
#print axioms Binomial.CountField.theoremC
#print axioms Central.exact_all
#print axioms Central.field_of_ramificationBound
#print axioms Catalan.theorem_E
