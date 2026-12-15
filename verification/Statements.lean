import TaylorGalois

/-! # Selected proof statements with all hypotheses visible -/

open TaylorGalois

-- Canonical automatic frequencies: the exact lcm period and digit-graph endpoints.
#check Automatic.canonicalPeriod
#check Automatic.canonicalPeriod_pos
#check Automatic.exists_canonical_power_limit
#check Automatic.exists_rational_canonical_power_limit
#check Automatic.PowerLimit.period_unique
#check Automatic.ProjectionCertificate.canonical
#check Automatic.ProjectionCertificate.matrix_unique
#check Frequency.DigitSystem.reaches_iff_digit_path
#check Frequency.DigitSystem.recurrent_iff_graphRecurrent
#check Frequency.DigitSystem.mean_zero_iff_graph_recurrent
#check Frequency.DigitSystem.mean_one_iff_graph_recurrent
#check Frequency.DigitSystem.exists_canonical_rational_limit
#check Frequency.DigitSystem.automatic_frequency_criterion_canonical
#check Frequency.DigitSystem.manuscript_automatic
#print axioms Automatic.exists_canonical_power_limit
#print axioms Automatic.ProjectionCertificate.canonical
#print axioms Frequency.DigitSystem.manuscript_automatic

-- Exponential sections: rational Schur classification and exact discriminants.
#check Exponential.sectionQ_eq_factorial
#check Exponential.sectionQ_irreducible
#check Exponential.sectionQ_separable
#check Exponential.sectionQ_discr
#check Exponential.sectionPoly_discr
#check Exponential.sectionQ_discr_div
#check Exponential.monic_section_discr
#check Exponential.rational_group
#check Exponential.manuscript_schur
#print axioms Exponential.sectionQ_discr
#print axioms Exponential.manuscript_schur

-- Exponential sections over each number field: all hypotheses discharged at N_F.
#check Exponential.squareClass_isSquare_iff
#check Exponential.fieldBound
#check Exponential.alternating_containment
#check Exponential.discriminant_square_iff
#check Exponential.labels_iff
#check Exponential.manuscript_exponential_field
#check Exponential.alternatingDegrees_density
#check Exponential.frequencies
#check Exponential.frequencies_of_square_neg_one
#check Exponential.frequencies_of_nonsquare_neg_one
#check Exponential.other_frequency_zero
#check Exponential.frequencies_rational
#check Exponential.manuscript_exponential
#print axioms Exponential.squareClass_isSquare_iff
#print axioms Exponential.manuscript_exponential_field
#print axioms Exponential.manuscript_exponential
#print axioms Exponential.frequencies_rational

-- Actual coefficient programs: exact rational decisions, bounds and attainable spectra.
#check Frequency.Programs.GaloisModel.model_degree_bound
#check Frequency.Programs.GaloisModel.distinctActions_card
#check Frequency.Programs.GaloisCode.symmetricTest_computable
#check Frequency.Programs.GaloisCode.symmetricTest_iff
#check Frequency.Programs.GaloisOrderCode.summary_computable
#check Frequency.Programs.GaloisOrderCode.summary_separable
#check Frequency.Programs.GaloisOrderCode.summary_order
#check Frequency.Programs.GaloisOrderCode.labels_computable
#check Frequency.Programs.GaloisOrderCode.alternatingTest_iff
#check Frequency.Programs.GaloisOrderCode.otherTest_iff
#check Frequency.Programs.RationalGalois.exists_galois_label_compiler
#check Frequency.Programs.RationalGalois.coefficient_program_all_labels
#check Frequency.Programs.RationalGalois.coefficient_program_frequency_limits_computable
#check Frequency.Programs.RationalGalois.limitComputable_iff_entire_attainable
#check Frequency.Programs.RationalGalois.computable_cluster_iff_entire_symmetric_cluster
#check Frequency.Programs.RationalGalois.computable_density_extrema_iff_entire_symmetric_extrema
#check Frequency.Programs.EffectiveBounds.coefficientCode_computable
#check Frequency.Programs.EffectiveBounds.exists_coefficient_program
#check Frequency.Programs.EffectiveBounds.exists_uniform_compiler
#check Frequency.Programs.EffectiveBounds.limitComputable_entire_interval_with_bounds
#check Frequency.Programs.EffectiveBounds.limitComputable_iff_entire_attainable_with_bounds
#print axioms Frequency.Programs.GaloisOrderCode.summary_order
#print axioms Frequency.Programs.RationalGalois.exists_galois_label_compiler
#print axioms Frequency.Programs.RationalGalois.limitComputable_iff_entire_attainable
#print axioms Frequency.Programs.RationalGalois.computable_density_extrema_iff_entire_symmetric_extrema
#print axioms Frequency.Programs.EffectiveBounds.limitComputable_iff_entire_attainable_with_bounds

-- Reduced half-integral cutoffs: the exact 2C margin in every degree.
#check Primes.HalfHigh.high_total_product
#check Primes.HalfHigh.high_residue_product
#check Primes.HalfHigh.prime_residue_product
#check Primes.HalfHigh.avoiding_witness
#check Reciprocal.half_group_large_of_high_margin_card
#check Reciprocal.half_group_of_reduced_threshold
#check Reciprocal.half_group_at_maximal_margin
#check Reciprocal.half_dichotomy_of_reduced_threshold
#print axioms Primes.HalfHigh.high_residue_product
#print axioms Primes.HalfHigh.avoiding_witness
#print axioms Reciprocal.half_group_of_reduced_threshold
#print axioms Reciprocal.half_dichotomy_of_reduced_threshold

-- Earlier finite-range and zero-margin endpoints remain available.
#check Reciprocal.half_group_of_reduced_threshold_below_two_pow_eighty
#check Reciprocal.half_group_at_linear_margin
#check Reciprocal.half_group_of_reduced_threshold_zero_margin
#check Reciprocal.half_dichotomy_of_reduced_threshold_zero_margin
#check Binomial.half_group_of_reduced_threshold
#check Binomial.half_classification_of_reduced_threshold
#check Binomial.half_rational_classification
#check Binomial.half_one_triangular_alternating
#check Primes.HalfHighShort.short_witness
#check Primes.HalfHighShort.short_witness_at_margin
#check Reciprocal.PolynomialWeights.group_at_half_appendix_bound_large
#print axioms Reciprocal.half_group_of_reduced_threshold_below_two_pow_eighty
#print axioms Reciprocal.half_group_at_linear_margin
#print axioms Reciprocal.half_dichotomy_of_reduced_threshold_zero_margin
#print axioms Binomial.half_classification_of_reduced_threshold
#print axioms Primes.HalfHighShort.short_witness_at_margin
#print axioms Reciprocal.PolynomialWeights.group_at_half_appendix_bound_large

-- 14 December continuation: closed endpoints and their remaining hypotheses.
#check RandomPolynomial.uniform_law_irreducibility_eventually
#check RandomPolynomial.exists_positive_law_irreducibility
#check RandomPolynomial.uniform_law_iid_irreducibility_eventually
#check RandomPolynomial.exists_positive_law_iid_irreducibility
#print axioms RandomPolynomial.uniform_law_irreducibility_eventually
#check RandomPolynomial.galois_alternating_of_primitive_prime_reduction
#check RandomPolynomial.galois_alternating_of_reduction_certificates
#print axioms RandomPolynomial.galois_alternating_of_reduction_certificates
#check Reciprocal.half_irreducible_of_reduced_threshold
#check Reciprocal.half_prime_group_of_reduced_threshold
#check Reciprocal.PolynomialWeights.irreducible_at_half_appendix_bound
#check Reciprocal.PolynomialWeights.prime_group_at_half_appendix_bound
#check Binomial.half_irreducible_of_reduced_threshold
#check Binomial.half_prime_group_of_reduced_threshold
#print axioms Reciprocal.half_irreducible_of_reduced_threshold
#check Factorial.factor_degree
#check Factorial.irreducible_of_coprime
#check Factorial.irreducible_of_prime
#check Factorial.squared_irreducible
#check Factorial.squared_irreducible_iff
#check Factorial.alternating_field
#check Factorial.eventually_irreducible
#check Factorial.eventually_alternating
#check Factorial.other_frequency_zero
#print axioms Factorial.other_frequency_zero
#check Nat.exists_prime_gt_and_dvd_ascFactorial
#check Factorial.small_factor_degree_le_mod
#check Factorial.irreducible_of_exponent_lt_degree
#check Factorial.alternating_field_all_exponents
#check Factorial.manuscript_factorial_power
#print axioms Factorial.manuscript_factorial_power
#check Mittag.exceptional_count
#check Mittag.exceptional_count_real
#check Mittag.exceptional_frequency_zero
#check Mittag.first_unit_irreducible_all_steps
#check Mittag.first_unit_alternating_all_steps
#check Mittag.first_unit_other_frequency_zero
#print axioms Mittag.first_unit_other_frequency_zero
#check Automatic.exists_periodic_power_limit
#check Automatic.exists_rational_periodic_power_limit
#check Automatic.exists_projection_certificate
#check Frequency.DigitSystem.automatic_frequency_criterion
#check Frequency.DigitSystem.frequency_limit_rational
#check Automatic.frequencyResult_eq_some_iff
#check Automatic.frequencyResult_eq_none_iff
#check Automatic.endpointTests_spec
#check Automatic.endpointTest_spec
#print axioms Automatic.frequencyResult_eq_some_iff
#check Frequency.Programs.limitComputable_iff_numbered_density
#check Frequency.Programs.convergence_no_semidecision
#check Frequency.Programs.endpoint_no_semidecision
#check Frequency.Programs.PolynomialCode.irreducibleIntegerTest_primrec
#check Frequency.Programs.PolynomialCode.irreducibleIntegerTest_iff
#check Frequency.Programs.CertificateSearch.searchWith_partrec
#check Frequency.Programs.CertificateSearch.searchTotal_computable
#print axioms Frequency.Programs.PolynomialCode.irreducibleIntegerTest_iff
#check Frequency.Programs.CertificateCode.goodTest_sound
#check Frequency.Programs.CertificateCode.goodTest_exists
#check Frequency.Programs.CertificateCode.coefficientCode_computable
#check Frequency.Programs.CertificateCode.galoisRealization
#check Frequency.Programs.exists_entire_compiler
#check Frequency.Programs.entire_convergence_no_semidecision
#check Frequency.Programs.entire_endpoint_no_semidecision
#check Frequency.Programs.positive_order_zero_convergence_no_semidecision
#check Frequency.Programs.positive_order_zero_endpoint_no_semidecision
#check Frequency.Programs.limitComputable_entire_attainable
#check Frequency.Programs.limitComputable_entire_interval
#print axioms Frequency.Programs.positive_order_zero_convergence_no_semidecision
#print axioms Frequency.Programs.positive_order_zero_endpoint_no_semidecision
#print axioms Frequency.Programs.limitComputable_entire_attainable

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
#check Binomial.CountField.theorem_C
#print axioms Binomial.CountField.theorem_C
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

-- Effective selection, finite dependence and uniform disk approximation
#check Prescription.Effective.irreducibleTest_iff
#check Prescription.Effective.good_sound
#check Prescription.Effective.good_exists
#check Prescription.Effective.coefficientsQ_spec
#check Prescription.Effective.coefficientsQ_local
#check Prescription.Effective.effective_prescription
#print axioms Prescription.Effective.effective_prescription
#check Prescription.Effective.effective_limit
#check Prescription.Effective.effective_interval
#check Prescription.Effective.convergence_switch
#check Prescription.Effective.other_switch

-- Executable field arithmetic
#check Binomial.CountField.Enumeration.table_iff
#check Binomial.CountField.Enumeration.enumerate_eq
#check Binomial.CountField.Enumeration.exists_table
#check Binomial.CountField.Enumeration.evaluate_error
#check Binomial.CountField.Enumeration.eventual_symmetry_iff
#check Binomial.CountField.Enumeration.binomial_group
#check Binomial.CountField.Enumeration.central_group
#print axioms Binomial.CountField.Enumeration.evaluate_error
#print axioms Binomial.CountField.Enumeration.eventual_symmetry_iff

-- Normalized generating functions
#check Binomial.series_iff
#check Binomial.trunc_series
#check Binomial.triple_series
#check Catalan.series_iff
#check Catalan.series_closed_form
#check Catalan.trunc_series
#check Catalan.triple_series

-- Half-integral specialization
#check Reciprocal.Half.all_degrees
#check Reciprocal.Half.uniform
#check Reciprocal.Half.factorial
#print axioms Reciprocal.Half.uniform

-- Relabeling on Fin n, including the full point stabilizer in A
#check Letters.prescription
#check Letters.reciprocal
#check Letters.binomial
#check Letters.central_rat
#check Letters.central_field
#check Letters.catalan_rat
#check Letters.catalan_field

-- December revision: sharp estimates and their actual quantifier order
#check Sieve.quadratic_tests
#check Sieve.weighted_classes_bias
#check Reciprocal.theorem_B_sharp
#print Reciprocal.SharpCount
#print Reciprocal.SharpCountReal
#check PrimeSupply.six_mul_dvd_modulus
#print axioms Sieve.quadratic_tests
#print axioms Reciprocal.theorem_B_sharp

-- Extremal comparison, field extension and attainment
#check HalfUnits.closure_eq_top_iff
#check Extremal.same_field_conclusions
#check Extremal.extremal_rat
#check Extremal.extremal_ordinary
#check Extremal.extremal_no_quadratic
#check Extremal.exists_comparison_extension
#check Extremal.comparison_at_most_quadratic
#print axioms Extremal.same_field_conclusions
#print axioms Extremal.comparison_at_most_quadratic

-- The exact prime-supply inputs and their unconditional proofs
#print Extremal.PolylogPrimes
#print Extremal.UniformPNT
#check Extremal.UniformPNT.polylog
#check Extremal.comparison_log
#check Extremal.uniformPNT
#check Extremal.polylogPrimes
#check Extremal.comparison_log_unconditional
#check Extremal.same_field_log_unconditional
#check Extremal.comparison_log_at_most_quadratic
#print axioms Extremal.uniformPNT
#print axioms Extremal.comparison_log_at_most_quadratic

-- Robust prime supply and polynomial weights
#check Reciprocal.subexponential
#check Reciprocal.exists_small_loss
#check Reciprocal.exists_fractional_loss
#check Slice.numerical_loss
#check Reciprocal.PolynomialWeights.main
#check Reciprocal.PolynomialWeights.at_explicitThreshold
#check Reciprocal.PolynomialWeights.half_at_appendix_bound
#check Reciprocal.PolynomialWeights.group_at_explicitThreshold
#check Reciprocal.PolynomialWeights.group_at_appendix_bound
#check Reciprocal.PolynomialWeights.group_at_tailThreshold
#check Reciprocal.half_group_of_reduced_threshold_finite
#check Binomial.half_classification_of_reduced_threshold_finite
#print axioms Reciprocal.PolynomialWeights.group_at_appendix_bound
#print axioms Binomial.half_classification_of_reduced_threshold_finite
#print axioms Reciprocal.PolynomialWeights.main
#print axioms Slice.numerical_loss

-- Logarithm and higher polylogarithms
#check Polylog.eventually_alternating
#check Polylog.eventually_symmetric
#check Polylog.even_weight_count
#check Polylog.sqrt_count_real
#check Polylog.density_one
#check Polylog.residual_limit
#check Polylog.higher_limit
#check Polylog.X_mul_derivative
#check Polylog.logarithm_discriminant_resultant
#check Polylog.logarithm_norm_identity
#check Polylog.logarithm_discriminant_roots_of_unity
#check Polylog.Two.odd_square_symmetric
#print axioms Polylog.sqrt_count_real
#print axioms Polylog.even_weight_count
#print axioms Polylog.higher_limit
#print axioms Polylog.logarithm_discriminant_roots_of_unity
#print axioms Polylog.Two.odd_square_symmetric

-- The original interfaces and the unconditional assembled bounds
#check Polylog.residual_log
#check Polylog.higher_log
#check Polylog.residual_log_unconditional
#check Polylog.higher_log_unconditional
#print axioms Polylog.higher_log_unconditional

-- Fourier certificates and unconditional computable upper endpoint
#check Fourier26.exists_law
#check Fourier26.four_prime_iff
#check Fourier26.Uniform.fourierTest
#print axioms Fourier26.Uniform.fourierTest
#check Alphabet.Upper.word_spec
#check Alphabet.Upper.word_visits
#print axioms Fourier26.four_prime_iff
#print axioms Alphabet.Upper.word_spec

-- Remaining probability inputs for full bounded-alphabet conclusions
#print Alphabet.FourPrimeEstimate
#print Alphabet.UniformEstimate
#check Alphabet.proposition_2_12
#check Alphabet.proposition_2_13
#check Alphabet.uniform_ae_zero
#check Alphabet.uniformEstimate_of_fourPrime
#check Alphabet.uniform_ae_zero_of_fourPrime

-- Rational-family irreducibility and the complete positive N=1 classification
#check Tail.positive_irreducible_iff
#check Tail.reduced_irreducible_prime_power
#check Tail.positive_of_edges_iff
#check Tail.positive_eleven_iff
#check Tail.positive_three_iff
#check Tail.small_multiplier_irreducible_iff
#check Tail.small_multiplier_irreducible_density
#check Tail.signed_cubics
#check Tail.positive_frequency
#check Tail.positive_symmetric
#check Tail.positive_symmetric_iff
#check Tail.positive_frequency_unconditional
#print axioms Tail.positive_symmetric
#print axioms Tail.positive_frequency_unconditional
#check Tail.signed_frequency
#check Tail.signed_power_two_irreducible
#check Tail.signed_power_two_symmetric
#print axioms Tail.signed_power_two_symmetric
#print axioms Tail.small_multiplier_irreducible_iff

-- Arithmetic ingredients, including dyadic ramification and discriminant cancellation
#check Tail.swan
#check Tail.swan_quotient
#check Tail.Swan.valuation
#check Tail.orbitField_eq_inf
#check Tail.orbitField_relative_degree
#check Tail.ThreeTerm.inertia
#check Tail.symmetric_label_of_orbitField_degree_one
#check Tail.three_halves_bound
#check Tail.two_power_quadratic
#print axioms Tail.ThreeTerm.inertia
#print axioms Tail.symmetric_label_of_orbitField_degree_one
#print axioms Tail.two_power_quadratic

#check Tail.symmetric_of_trinomial_discr
#check Tail.symmetric_of_trinomial_discr_le
#check Tail.symmetric_of_trinomial_discr_le_of_ramified_root
#check Tail.total_ramification_of_norm_two
#check Tail.total_ramification_of_powerBasis
#check Tail.signed_twice_odd_discr
#print axioms Tail.signed_twice_odd_discr

-- The signed group problem reduces completely to irreducibility.
#check Tail.signed_discr_bound
#check Tail.signed_symmetric_of_irreducible
#check Tail.signed_symmetric_iff_irreducible
#check Tail.signed_frequency_of_irreducible
#print axioms Tail.signed_symmetric_iff_irreducible
#print axioms Tail.signed_frequency_of_irreducible


-- Schinzel's argument and the complete signed classification
#check Schinzel.signedQuotient_irreducible
#check Tail.signed_irreducible
#check Tail.signed_irreducible_iff
#check Tail.signed_symmetric
#check Tail.signed_symmetric_iff
#check Tail.signed_frequency_unconditional
#print axioms Schinzel.signedQuotient_irreducible
#print axioms Tail.signed_irreducible_iff
#print axioms Tail.signed_symmetric_iff
#print axioms Tail.signed_frequency_unconditional

-- Uniform large-gap irreducibility, including noncoprime cores
#check Tail.integralReduced_irreducible_large_gap
#check Tail.reduced_irreducible_large_gap
#check Tail.core_irreducible_large_gap
#check Tail.positive_large_gap_iff
#check Tail.positive_irreducible_density
#print axioms Tail.core_irreducible_large_gap
#print axioms Tail.positive_irreducible_density

-- Exact ramification and ordinary-Minkowski obstructions
#check Tail.ramification_of_prime_norm
#check Tail.positive_prime_ramified_root
#check Tail.positive_prime_constant_discr
#check Tail.inertia_root_orbit_card
#check Tail.three_power_discr_lower
#check Tail.five_power_discr_lower
#check Tail.three_power_le_four
#check Tail.subfield_prime_power_exponent_le
#check Tail.symmetric_of_prime_three_orbit
#check Tail.symmetric_of_prime_five_orbit
#check Tail.positive_two_symmetric_iff
#check Tail.positive_two_frequency
#check Tail.positive_two_nine_symmetric_iff
#check Tail.positive_two_symmetric_iff_nonexceptional
#check Tail.positive_two_frequency_valuation_ne_one
#check Tail.positive_multiplier_four_symmetric_iff
#check Tail.positive_multiplier_four_frequency
#print axioms Tail.positive_two_symmetric_iff
#print axioms Tail.positive_two_frequency
#print axioms Tail.positive_two_nine_symmetric_iff
#print axioms Tail.positive_two_frequency_valuation_ne_one
#print axioms Tail.positive_multiplier_four_symmetric_iff
#print axioms Tail.positive_multiplier_four_frequency
#print axioms Tail.positive_prime_ramified_root
#check Inertia.exists_wild_character
#print axioms Inertia.exists_wild_character

-- Unconditional probability ingredients and one explicit endpoint word
#check Alphabet.constantTwoWord_endpoint
#check RandomPolynomial.positive_law_remainder_mixing
#check RandomPolynomial.polynomial_large_sieve
#check RandomPolynomial.fourPrime_farey_normalized
#check RandomPolynomial.fourPrime_farey_cutoff_long
#check RandomPolynomial.jointRemainderProbability_intervalFourier
#check RandomPolynomial.jointRemainderProbability_interval_discrepancy
#print axioms Alphabet.constantTwoWord_endpoint
#print axioms RandomPolynomial.positive_law_remainder_mixing
#print axioms RandomPolynomial.polynomial_large_sieve
#print axioms RandomPolynomial.fourPrime_farey_cutoff_long
#print axioms RandomPolynomial.jointRemainderProbability_intervalFourier
#print axioms RandomPolynomial.jointRemainderProbability_interval_discrepancy

-- The earlier finite-range reduced half-integral cutoff through degree 1,036,784
#check Reciprocal.half_group_of_reduced_threshold_checked
#check Reciprocal.PolynomialWeights.group_at_half_appendix_bound_checked
#check Binomial.half_classification_of_reduced_threshold_checked
#print axioms Reciprocal.PolynomialWeights.group_at_half_appendix_bound_checked
#print axioms Binomial.half_classification_of_reduced_threshold_checked

-- Complete multiplier-three, index-four classification and multiplier-eleven result
#check Tail.positive_three_four_symmetric
#check Tail.positive_three_four_odd_reducible
#check Tail.positive_three_four_symmetric_iff
#check Tail.positive_three_four_frequency
#check Tail.positive_eleven_four_symmetric
#print axioms Tail.positive_three_four_symmetric
#print axioms Tail.positive_three_four_frequency
#print axioms Tail.positive_eleven_four_symmetric

-- Actual field discriminants and the local degree budget
#check Tail.integral_family_discr
#check Tail.shiftedPowerFamily_discr
#check Tail.positive_three_four_field_discr
#check Tail.field_discriminant_valuation_sum
#check Tail.ramification_inertia_finset_sum
#check Tail.positive_root_prime_data
#check Tail.subfield_degree_bound_of_three_additive_discr
#print axioms Tail.positive_three_four_field_discr

-- Actual joint remainder probabilities and averaged discrepancies
#check RandomPolynomial.positive_law_joint_bounded_discrepancy_mixing
#print axioms RandomPolynomial.positive_law_joint_bounded_discrepancy_mixing

#check RandomPolynomial.positive_law_fourPrime_bounded_discrepancy
#print axioms RandomPolynomial.positive_law_fourPrime_bounded_discrepancy

-- All positive even multiplier-two indices, including exact v3(k)=1
#check Tail.local_different_three_bound
#check Tail.positive_two_field_discr_three_surplus
#check Tail.positive_two_symmetric_iff_even
#check Tail.positive_two_frequency_even
#print axioms Tail.local_different_three_bound
#print axioms Tail.positive_two_symmetric_iff_even
#print axioms Tail.positive_two_frequency_even

-- Multiplier-four indices divisible by25 and a strict Minkowski margin above5
#check Tail.positive_multiplier_four_symmetric_square_index
#check Tail.positive_multiplier_four_frequency_nonexceptional
#check Tail.five_margin_discr_lower
#check Tail.subfield_degree_bound_of_five_additive_discr
#print axioms Tail.positive_multiplier_four_symmetric_square_index

-- All positive even multiplier-four indices, including exact v5(k)=1
#check Tail.local_different_five_bound
#check Tail.positive_four_field_discr_five_surplus
#check Tail.positive_multiplier_four_symmetric_iff_even
#check Tail.positive_multiplier_four_frequency_even
#print axioms Tail.local_different_five_bound
#print axioms Tail.positive_multiplier_four_symmetric_iff_even
#print axioms Tail.positive_multiplier_four_frequency_even

-- Actual four-prime discrepancy decays faster than every power at half degree
#check RandomPolynomial.positive_law_fourPrime_half_discrepancy_rapid
#check RandomPolynomial.positive_law_fourPrime_half_discrepancy_bound
#print axioms RandomPolynomial.positive_law_fourPrime_half_discrepancy_rapid

-- Rapid decay beyond half the degree, including certified interval laws
#check RandomPolynomial.fourPrime_lambda2000
#check RandomPolynomial.positive_law_fourPrime_linear_discrepancy_rapid
#check RandomPolynomial.positive_law_fourPrime_linear_discrepancy_bound
#check RandomPolynomial.exists_positive_law_linear_discrepancy
#check RandomPolynomial.uniform_law_linear_discrepancy_rapid
#check RandomPolynomial.uniform_law_linear_discrepancy_bound
#print axioms RandomPolynomial.positive_law_fourPrime_linear_discrepancy_rapid
#print axioms RandomPolynomial.exists_positive_law_linear_discrepancy
#print axioms RandomPolynomial.uniform_law_linear_discrepancy_bound

-- All six small multipliers, with every arithmetic and analytic input discharged
#print Tail.smallMultiplierCutoff
#print Tail.RootFieldDiscrBound
#print Tail.ComplexDiscriminantDegreeBound
#check Tail.local_different_bound
#check Tail.positive_bad_three_root_field_discr_bound
#check Tail.positive_prime_power_field_discr_surplus
#check Tail.totallyComplex_discr_margin
#check Tail.totallyComplex_degree_bound_of_discr_le
#check Tail.positive_small_multiplier_symmetric_iff_even
#check Tail.positive_small_multiplier_frequency_even
#print axioms Tail.local_different_bound
#print axioms Tail.positive_bad_three_root_field_discr_bound
#print axioms Tail.totallyComplex_discr_margin
#print axioms Tail.positive_small_multiplier_symmetric_iff_even
#print axioms Tail.positive_small_multiplier_frequency_even

-- The actual discrepancy also covers every sublinear excess beyond half degree
#check RandomPolynomial.jointBoundedDiscrepancy_mono
#check RandomPolynomial.positive_law_fourPrime_sublinear_discrepancy_rapid
#check RandomPolynomial.uniform_law_sublinear_discrepancy_rapid
#check RandomPolynomial.exists_positive_law_sublinear_discrepancy
#print axioms RandomPolynomial.positive_law_fourPrime_sublinear_discrepancy_rapid
#print axioms RandomPolynomial.exists_positive_law_sublinear_discrepancy

-- Actual rational factors, coupled reductions, and the exceptional factor X
#print RandomPolynomial.jointFactorDegreeEvent
#print RandomPolynomial.jointShiftedUnitFactorDegreeEvent
#check RandomPolynomial.exists_monic_small_integral_factor
#check RandomPolynomial.exists_simultaneous_monic_small_factor
#check RandomPolynomial.reducible_monicPolynomial_mass_le_sum_joint_factors
#check RandomPolynomial.monicPolynomial_X_pow_mass
#check RandomPolynomial.exists_uniform_X_adic_rate
#check RandomPolynomial.reducible_mass_le_X_power_and_shifted_factors
#print axioms RandomPolynomial.reducible_monicPolynomial_mass_le_sum_joint_factors
#print axioms RandomPolynomial.exists_uniform_X_adic_rate
#print axioms RandomPolynomial.reducible_mass_le_X_power_and_shifted_factors

-- Finite polynomial sieves and their exact probability-space interpretation
#check RandomPolynomial.primePolynomial_euler_le
#check RandomPolynomial.joint_small_prime_avoidance_explicit
#check RandomPolynomial.joint_small_prime_avoidance_log
#check RandomPolynomial.polynomial_factor_count_geometric_tail
#check RandomPolynomial.joint_small_factor_count_tail
#check RandomPolynomial.iid_monicRow_event
#print axioms RandomPolynomial.joint_small_prime_avoidance_explicit
#print axioms RandomPolynomial.polynomial_factor_count_geometric_tail
#print axioms RandomPolynomial.iid_monicRow_event

-- A quantitative bound for actual simultaneous finite-field roughness
#print RandomPolynomial.jointRoughMass
#check RandomPolynomial.positive_law_joint_roughness_bound
#check RandomPolynomial.exists_positive_law_roughness
#check RandomPolynomial.uniform_law_roughness_bound
#check RandomPolynomial.iid_monicRow_reducible_le_joint_factors
#check RandomPolynomial.iid_monicRow_reducible_le_X_power_and_shifted_factors
#print axioms RandomPolynomial.exists_positive_law_roughness
#print axioms RandomPolynomial.uniform_law_roughness_bound
#print axioms RandomPolynomial.iid_monicRow_reducible_le_X_power_and_shifted_factors

-- Exact periodic sections and their actual other-frequency lower bound
#check Frequency.Period.not_alt_of_proper_divisor
#check Frequency.Period.all_other_of_three_le
#check Frequency.Period.periodic_generating_series
#check Frequency.Period.periodic_block_factorization
#check Frequency.Period.periodic_block_other
#check Frequency.Period.periodic_other_liminf
#print axioms Frequency.Period.all_other_of_three_le
#print axioms Frequency.Period.periodic_other_liminf

-- This finite-state limit criterion explicitly takes the matrix limit as input
#check Frequency.DigitSystem.matrix_criterion
#check Frequency.DigitSystem.matrix_limit_criterion

-- Closed bounded-alphabet probability, category and effective endpoints.
#check alternating_of_primitive_small_support
#check primitive_support_square_bound
#check PermutationMerging.primitive_of_merging_three_ranges
#check PermutationMerging.alternating_of_partition_anatomy
#check RandomPolynomial.positive_law_fourPrime_partition_additive_bound
#check RandomPolynomial.positive_law_fourPrime_nondivisibility_bound
#check RandomPolynomial.positive_law_witness_failure_eventually
#check RandomPolynomial.galoisAnatomyExponent_eq
#check RandomPolynomial.fourPrimeEstimate
#check Alphabet.proposition_2_12_unconditional
#check Alphabet.uniform_ae_zero_unconditional
#check Alphabet.proposition_2_13_unconditional
#check Alphabet.oscillatingWordClosed_spec
#check Alphabet.corollary_2_14_unconditional
#check Alphabet.no_semidecision_unconditional
#print axioms alternating_of_primitive_small_support
#print axioms RandomPolynomial.positive_law_witness_failure_eventually
#print axioms RandomPolynomial.fourPrimeEstimate
#print axioms Alphabet.proposition_2_12_unconditional
#print axioms Alphabet.proposition_2_13_unconditional
#print axioms Alphabet.oscillatingWordClosed_spec
#print axioms Alphabet.corollary_2_14_unconditional

-- The exact all-degree polynomial-weight half-integral appendix cutoff.
#check Reciprocal.PolynomialWeights.group_at_half_appendix_bound
#print axioms Reciprocal.PolynomialWeights.group_at_half_appendix_bound

-- Bounded factorial rows and fixed positive shifts.
#check Mittag.factor_tail_prime_power_dvd
#check Mittag.first_irreducible_of_leading_le_step
#check Mittag.first_irreducible_of_factorial_cutoff
#check Mittag.first_bounded_other_frequency_zero
#check Mittag.second_bounded_other_frequency_zero
#check Mittag.second_bounded_eventually_alternating
#check Mittag.general_irreducible_frequency_one
#check Mittag.shifted_irreducible_frequency_one
#print axioms Mittag.first_bounded_other_frequency_zero
#print axioms Mittag.second_bounded_other_frequency_zero
#print axioms Mittag.general_irreducible_frequency_one
#print axioms Mittag.shifted_irreducible_frequency_one

-- Fixed positive factorial shifts: actual cycles and unconditional densities.
#check TaylorGalois.Mittag.shiftedExpIntegral_map_rat
#check TaylorGalois.Mittag.shifted_prime_cycle
#check TaylorGalois.Mittag.shifted_long_cycle
#check TaylorGalois.Mittag.shifted_group_of_prime_windows
#check TaylorGalois.Mittag.shifted_alternating_containment_frequency_one
#check TaylorGalois.Mittag.shifted_other_frequency_zero
#check TaylorGalois.Mittag.shifted_symmetric_frequency_one_of_odd
#check TaylorGalois.Mittag.shifted_symmetric_frequencies_of_odd
#print axioms TaylorGalois.Mittag.shifted_prime_cycle
#print axioms TaylorGalois.Mittag.shifted_long_cycle
#print axioms TaylorGalois.Mittag.shifted_alternating_containment_frequency_one
#print axioms TaylorGalois.Mittag.shifted_other_frequency_zero
#print axioms TaylorGalois.Mittag.shifted_symmetric_frequencies_of_odd

-- Real roots, the actual conjugation action, and the two sign progressions.
#check Mittag.shiftedExpReal_roots_even
#check Mittag.shiftedExpReal_roots_odd_le
#check Mittag.shiftedConjugation_support_card
#check Mittag.shiftedConjugation_sign
#check Mittag.shifted_discr_neg_of_two_three_mod_four
#check Mittag.shifted_discr_nonsquare_of_two_three_mod_four
#check Mittag.shifted_discr_ne_zero
#check Mittag.shifted_real_discr_square_iff
#check Mittag.shifted_discr_pos_of_zero_one_mod_four
#check Mittag.shifted_parity_subsequence_symmetric_frequency_one
#check Mittag.shifted_parity_subsequence_frequencies
#print axioms Mittag.shiftedExpReal_roots_even
#print axioms Mittag.shiftedConjugation_sign
#print axioms Mittag.shifted_real_discr_square_iff
#print axioms Mittag.shifted_parity_subsequence_frequencies

-- Sharp first-family starting degree, with all arithmetic inputs proved.
#check Factorial.Nagura.exists_prime_between
#check Mittag.first_prime_power_obstruction
#check Mittag.first_irreducible_of_twice_top_le_expanded_degree
#check Mittag.first_bounded_irreducible_sharp
#check Mittag.first_bounded_alternating_sharp
#print axioms Factorial.Nagura.exists_prime_between
#print axioms Mittag.first_prime_power_obstruction
#print axioms Mittag.first_bounded_alternating_sharp

-- 15 December: exact positive-margin cutoffs and logarithmic prime losses.
#check Reciprocal.half_classification_of_reduced_threshold
#check Reciprocal.half_group_of_bounded_rational_weights
#check Reciprocal.affineHighRow_group
#check Reciprocal.shiftedFactorialHalfRow_group
#check Reciprocal.half_group_of_high_product_loss
#check Reciprocal.half_group_of_high_logarithmic_loss
#check Reciprocal.half_group_of_high_logarithmic_loss_at_margin
#print axioms Reciprocal.half_classification_of_reduced_threshold
#print axioms Reciprocal.shiftedFactorialHalfRow_group
#print axioms Reciprocal.half_group_of_high_logarithmic_loss_at_margin

-- Sharp bounded factorial families: actual mapped polynomials and discriminants.
#check Mittag.firstSharpCutoff
#check Mittag.secondSmallStepCutoff
#check Mittag.first_bounded_classification_sharp
#check Mittag.second_prime_power_obstruction
#check Mittag.second_irreducible_of_four_top_le_expanded_degree
#check Mittag.second_bounded_irreducible_sharp
#check Mittag.second_irreducible_of_step_ge_three
#check Mittag.second_bounded_irreducible_step_ge_three_sharp
#check Mittag.second_bounded_classification_small_step_sharp
#check Mittag.second_step_three_classification_sharp
#check Mittag.second_step_two_unit_classification_sharp
#check Mittag.second_bounded_classification_residue_steps
#check Mittag.second_residue_step_prime
#check Factorial.prime_one_mod_upper_window
#print axioms Mittag.first_bounded_classification_sharp
#print axioms Mittag.second_bounded_irreducible_step_ge_three_sharp
#print axioms Mittag.second_step_three_classification_sharp
#print axioms Mittag.second_bounded_classification_residue_steps

-- Actual local discriminants, one-mod-four nonsquareness and three-quarter density.
#check Mittag.padic_eisenstein_discr_residue
#check Mittag.shiftedExpIntegral_discr_local_one_mod_four
#check Mittag.shifted_eventually_integral_discr_nonsquare_one_mod_four
#check Mittag.shifted_nonzero_mod_four_subsequence_frequencies
#check Mittag.shifted_symmetric_frequency_lower_three_quarters
#check Mittag.shiftedExpIntegral_discr_local_zero_mod_four
#check Mittag.shifted_integral_square_discr_zero_mod_four_test
#check Mittag.shifted_square_discriminant_pair_residue
#check Mittag.shifted_square_discriminant_pair_legendre
#check Mittag.discr_C_mul_square_iff
#check Mittag.shifted_integral_discr_square_iff
#check Mittag.shifted_eventually_discr_nonsquare_one_mod_four
#check Mittag.shifted_section_square_discr_zero_mod_four_test
#check Mittag.shifted_section_square_discriminant_pair_legendre
#print axioms Mittag.shifted_eventually_integral_discr_nonsquare_one_mod_four
#print axioms Mittag.shifted_nonzero_mod_four_subsequence_frequencies
#print axioms Mittag.shifted_symmetric_frequency_lower_three_quarters
#print axioms Mittag.shifted_square_discriminant_pair_legendre
#print axioms Mittag.shifted_eventually_discr_nonsquare_one_mod_four
#print axioms Mittag.shifted_section_square_discriminant_pair_legendre

-- Uniform finite square-class multiplicities, with no analytic hypothesis.
#check Mittag.ClosePairs.card_le_block_pairs
#check Mittag.ClosePairs.exists_gap_of_reciprocal_density
#check Mittag.ClosePairs.frequently_fixed_gap
#check Mittag.ClosePairs.frequently_fixed_four_gap
#print axioms Mittag.ClosePairs.card_le_block_pairs
#print axioms Mittag.ClosePairs.frequently_fixed_four_gap
#check Mittag.SquareClassFibers.consecutive_square_class_count
#check Mittag.SquareClassFibers.prime_support_power_bound
#check Mittag.SquareClassFibers.consecutive_square_class_count_power
#check Mittag.SquareClassFibers.consecutive_square_class_count_fourth
#check Mittag.SquareClassFibers.distinct_productClasses_power
#check Mittag.SquareClassFibers.productClass_eq_iff
#check Mittag.SquareClassFibers.fixed_square_class_frequency_zero
#check Mittag.SquareClassFibers.square_consecutive_product_frequency_zero
#print axioms Mittag.SquareClassFibers.consecutive_square_class_count_power
#print axioms Mittag.SquareClassFibers.distinct_productClasses_power
#print axioms Mittag.SquareClassFibers.productClass_eq_iff
#print axioms Mittag.SquareClassFibers.square_consecutive_product_frequency_zero

-- Complete positive factorial-shift frequencies via arbitrary-power amplification.
#check Mittag.PrimeProducts.card_kProducts
#check Mittag.PrimeProducts.pow_card_le_factorial_mul_card
#check Sieve.prime_class_bound_power
#check Mittag.SquareClassFibers.eventually_many_productClasses
#check Mittag.PairIntervals.frequently_dense_block
#check Mittag.PairPrimes.rescaled_supply
#check Mittag.eventually_square_discriminant_pairs_sparse
#check Mittag.shifted_square_discriminant_zero_four_sparse
#check Mittag.shifted_square_discriminant_zero_four_frequency_zero
#check Mittag.shifted_nonsymmetric_frequency_zero
#check Mittag.shifted_symmetric_frequency_one
#check Mittag.shifted_alternating_frequency_zero
#check Mittag.shifted_symmetric_frequencies
#print axioms Sieve.prime_class_bound_power
#print axioms Mittag.SquareClassFibers.eventually_many_productClasses
#print axioms Mittag.eventually_square_discriminant_pairs_sparse
#print axioms Mittag.shifted_square_discriminant_zero_four_frequency_zero
#print axioms Mittag.shifted_symmetric_frequencies

-- Finite real Dusart input and exact interval progression sieve.
#check Primes.DusartFinite.exists_prime
#print axioms Primes.DusartFinite.exists_prime
#check Primes.DusartFinite.exists_prime_mul
#print axioms Primes.DusartFinite.exists_prime_mul
#check Primes.SharpBrunTitchmarsh.linear_prime_card_bound
#print axioms Primes.SharpBrunTitchmarsh.linear_prime_card_bound
#check Primes.SharpBrunTitchmarsh.interval_progression_bound
#print axioms Primes.SharpBrunTitchmarsh.interval_progression_bound

-- Exact interval-ratio and larger-divisor numerical budgets.
#check Primes.NumericalLoss.exp_half_ge_log_multiple
#check Primes.NumericalLoss.sqrt_ge_log_multiple
#check Primes.NumericalLoss.block_interval_ratio
#check Primes.NumericalLoss.exp_half_ge_square_log
#check Primes.NumericalLoss.sqrt_ge_square_log
#check Primes.NumericalLoss.sqrt_card_budget
#check Primes.NumericalLoss.card_of_divisible_indices
#check Primes.NumericalLoss.large_index_divisor_bound
#print axioms Primes.NumericalLoss.block_interval_ratio
#print axioms Primes.NumericalLoss.sqrt_card_budget
#print axioms Primes.NumericalLoss.card_of_divisible_indices
#print axioms Primes.NumericalLoss.large_index_divisor_bound

-- Exact second-family numerical cutoff on the certified real Dusart interval.
#check Mittag.secondSharpCutoff
#check Mittag.secondSharpCutoff_spec
#check Mittag.second_finite_prime_window
#check Mittag.second_bounded_alternating_finite
#check Mittag.second_bounded_alternating_finite_step_ge_three
#check Mittag.second_bounded_classification_finite
#check Mittag.second_bounded_classification_finite_step_ge_three
#check Mittag.secondSharpCutoff_le_one_million
#check Mittag.second_bounded_classification_one_million
#print axioms Mittag.second_finite_prime_window
#print axioms Mittag.second_bounded_classification_finite
#print axioms Mittag.second_bounded_classification_finite_step_ge_three
#print axioms Mittag.second_bounded_classification_one_million

-- Explicit logarithmic room for the coefficient-two progression sieve.
#check Primes.NumericalLoss.exp_quarter_ge_log_multiple
#check Primes.NumericalLoss.exp_sixth_ge_log_multiple
#check Primes.NumericalLoss.block_log_ratio_small
#check Primes.NumericalLoss.block_log_ratio_sqrt
#check Primes.NumericalLoss.block_log_budget
#check Primes.NumericalLoss.block_brun_titchmarsh_budget
#print axioms Primes.NumericalLoss.block_log_budget
#print axioms Primes.NumericalLoss.block_brun_titchmarsh_budget

-- Actual discarded-prime counts at the exact manuscript threshold.
#check Primes.NumericalLoss.threshold_log_bounds
#check Primes.NumericalLoss.progression_prime_card_lt
#check Primes.NumericalLoss.index_divisor_prime_card_lt
#check Primes.NumericalLoss.index_divisor_loss_at_threshold
#print axioms Primes.NumericalLoss.progression_prime_card_lt
#print axioms Primes.NumericalLoss.index_divisor_prime_card_lt
#print axioms Primes.NumericalLoss.index_divisor_loss_at_threshold


-- Actual short-cycle and block witnesses from the visible packet lower bound.
#check Primes.NumericalLoss.small_block_divisor_bound
#check Primes.NumericalLoss.block_survivor_card
#check Primes.NumericalLoss.exists_block_avoiding_prime
#check Primes.NumericalLoss.eighth_interval_prime_card_lt
#check Primes.NumericalLoss.bottom_eighth_prime_card_lt
#check Primes.NumericalLoss.complement_divisor_card
#check Primes.NumericalLoss.complement_divisor_loss
#check Primes.NumericalLoss.short_survivor_card
#check Primes.NumericalLoss.wide_index
#check Primes.NumericalLoss.short_index
#print axioms Primes.NumericalLoss.block_survivor_card
#print axioms Primes.NumericalLoss.bottom_eighth_prime_card_lt
#print axioms Primes.NumericalLoss.short_survivor_card
#print axioms Primes.NumericalLoss.wide_index
#print axioms Primes.NumericalLoss.short_index

-- Actual theta sums, exact numerical deductions, and explicitly conditional groups.
#check Primes.NumericalLoss.three_mul_totient_le
#check Primes.NumericalLoss.log_le_two_twentyfifths
#check Primes.NumericalLoss.theta_interval_logs
#check Primes.NumericalLoss.card_gt_four_fifths_of_theta_bounds
#check Primes.NumericalLoss.primePrefix
#check Primes.NumericalLoss.theta
#check Primes.NumericalLoss.intervalPacket
#check Primes.NumericalLoss.intervalPacket_mass
#check Primes.NumericalLoss.intervalPacket_card_of_theta_bounds
#check Primes.NumericalLoss.widePacket
#check Primes.NumericalLoss.theta_parameter_margins
#check Primes.NumericalLoss.group_at_threshold_of_packet_lower_bound
#check Primes.NumericalLoss.group_at_threshold_of_theta_bounds
#check Primes.NumericalLoss.group_at_threshold_of_uniform_theta_bounds
#print axioms Primes.NumericalLoss.three_mul_totient_le
#print axioms Primes.NumericalLoss.intervalPacket_card_of_theta_bounds
#print axioms Primes.NumericalLoss.group_at_threshold_of_packet_lower_bound
#print axioms Primes.NumericalLoss.group_at_threshold_of_theta_bounds
#print axioms Primes.NumericalLoss.group_at_threshold_of_uniform_theta_bounds


-- Expand the concrete quantities that occur in the new theorem hypotheses.
#print Primes.NumericalLoss.primePrefix
#print Primes.NumericalLoss.theta
#print Primes.NumericalLoss.intervalPacket
#print Primes.NumericalLoss.widePacket
#print Reciprocal.GoodWeights
#print Mittag.secondSharpCutoff


-- Exact applicability domain; the progression estimate itself is visible.
#print Primes.NumericalLoss.bmorCutoff
#check Primes.NumericalLoss.exp_half_ge_bmor_cubic
#check Primes.NumericalLoss.bmor_exponent_le_fifth
#check Primes.NumericalLoss.bmor_cutoff_le_exp_threshold
#check Primes.NumericalLoss.bmor_wide_window_domain
#check Primes.NumericalLoss.bmor_wide_window_domain_of_log_bounds
#check Primes.NumericalLoss.group_at_threshold_of_progression_estimate
#print axioms Primes.NumericalLoss.bmor_cutoff_le_exp_threshold
#print axioms Primes.NumericalLoss.bmor_wide_window_domain_of_log_bounds
#print axioms Primes.NumericalLoss.group_at_threshold_of_progression_estimate
