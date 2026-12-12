import MP

/-! Statements of the main results, followed by the axioms used by every named theorem and lemma. -/

#check MP.Physical.classification
#check MP.Physical.attainable_iff
#check MP.Physical.response_iff
#check MP.Angular.classification
#check MP.Angular.fixed_iff_realized
#check MP.Angular.angular_norm
#check MP.Angular.six_conserved
#check MP.equal_mass_pair
#check MP.volume_by_norm
#check MP.Allowed.between
#check MP.strict_total
#check MP.physical_counterexample
#check MP.Adiabatic.thermodynamic_volume
#check MP.Adiabatic.outer_near_flat
#check MP.single_classification
#check MP.low_dimensions_all_spins
#check MP.limiting_cut
#check MP.IsCut.sharp_box
#check MP.reverse_isoperimetric
#check MP.no_three_crossings
#check MP.physical_reentry
#check MP.even_phase
#check MP.odd_phase
#check MP.six_phase
#check MP.six_exact
#check MP.six_two_axes
#check MP.Allowed.realize
#check MP.no_local_support
#check MP.no_local_support_of_le
#check MP.Spectrum.volume_iff
#check MP.Spectrum.product_iff
#check MP.six_radius_iff
#check MP.three_signs_six
#check MP.Spectrum.volume_interval
#check MP.Spectrum.greatest_radius
#check MP.Spectrum.AtVolume
#check MP.Spectrum.Test
#check MP.Spectrum.greatest_volume
#check MP.Spectrum.least_volume_iff
#check MP.Spectrum.exists_least_volume_iff
#check MP.Spectrum.near_zero_iff
#check MP.Spectrum.angular_floor_lt
#check MP.Spectrum.angular_floor_iff
#check MP.Ratio.two_positive_iff
#check MP.Ratio.two_outer_iff
#check MP.six_unit_slice
#check MP.six_unit_order
#check MP.no_return
#check MP.two_crossing_chart
#check MP.no_local_support_of_axis

-- Angular.lean
#print axioms MP.Angular.band_mono
#print axioms MP.Angular.band_limit
#print axioms MP.Angular.band_inverse
#print axioms MP.Angular.fixed.le_band
#print axioms MP.Angular.fixed.gt_band
#print axioms MP.Angular.axis_above
#print axioms MP.Angular.axis_below
#print axioms MP.Angular.fail_iff
#print axioms MP.Angular.pass_low
#print axioms MP.Angular.pass_middle

-- Balance.lean
#print axioms MP.Spectrum.excess_lt_iff
#print axioms MP.Spectrum.balanceTotal_pos
#print axioms MP.Spectrum.balanceLog_deriv
#print axioms MP.Spectrum.balance_bound
#print axioms MP.Spectrum.balance_mass_iff
#print axioms MP.Spectrum.exists_least_radius_iff
#print axioms MP.Spectrum.exists_least_volume_iff

-- Basic.lean
#print axioms MP.boost_pos
#print axioms MP.total_nonneg
#print axioms MP.factor_pos
#print axioms MP.root_le_iff
#print axioms MP.volume_le_mass_iff
#print axioms MP.area_le_volume_iff
#print axioms MP.area_le_mass_iff
#print axioms MP.one_add_total_le_factor
#print axioms MP.reverse_isoperimetric

-- Boundary.lean
#print axioms MP.Even.big_pos
#print axioms MP.Even.den_pos
#print axioms MP.Even.small_gt
#print axioms MP.Even.small_le
#print axioms MP.Even.edge_eq
#print axioms MP.Even.load_pos
#print axioms MP.Even.load_one
#print axioms MP.Even.load_cont
#print axioms MP.Even.load_mono
#print axioms MP.Even.represent
#print axioms MP.Even.boost_formula
#print axioms MP.Even.edge_eq_log
#print axioms MP.Even.pass_at_edge
#print axioms MP.Even.den_deriv
#print axioms MP.Even.edge_deriv
#print axioms MP.Even.edge_cont
#print axioms MP.Even.edge_anti
#print axioms MP.Even.edge_one_pos
#print axioms MP.Even.edge_negative_far
#print axioms MP.Even.edge_unique

-- Charges.lean
#print axioms MP.Angular.classification
#print axioms MP.Angular.angular_norm
#print axioms MP.Angular.fixed_iff_realized

-- Classification.lean
#print axioms MP.six_cut
#print axioms MP.seven_cut
#print axioms MP.nine_cut
#print axioms MP.single_classification
#print axioms MP.reversal_every_high_dimension
#print axioms MP.tensorize
#print axioms MP.low_dimensions_all_spins
#print axioms MP.IsCut.box
#print axioms MP.IsCut.large_axis
#print axioms MP.IsCut.sharp_box
#print axioms MP.IsCut.sharp_total

-- Conserved.lean
#print axioms MP.Angular.even_iff
#print axioms MP.Angular.even_conserved
#print axioms MP.Angular.odd_conserved
#print axioms MP.Angular.six_conserved
#print axioms MP.Angular.realize

-- Deform.lean
#print axioms MP.drift_eq
#print axioms MP.drift_pos
#print axioms MP.ratio_pos
#print axioms MP.ratio_zero
#print axioms MP.ratio_deriv
#print axioms MP.binomial_two
#print axioms MP.ratio_lt_tangent
#print axioms MP.squares_nonneg
#print axioms MP.tilt_zero
#print axioms MP.factor_tilt
#print axioms MP.mass_tilt
#print axioms MP.heat_tilt_cont
#print axioms MP.score_eq
#print axioms MP.intercept_tilt

-- Dimension.lean
#print axioms MP.log_lower
#print axioms MP.profile_dim_decrease
#print axioms MP.cut_dim_decrease
#print axioms MP.boosted_limit
#print axioms MP.all_dimensions_iff
#print axioms MP.asymptotic_deriv
#print axioms MP.asymptotic_iff
#print axioms MP.limiting_cut

-- Distribution.lean
#print axioms MP.split_nonneg
#print axioms MP.split_total
#print axioms MP.split_factor
#print axioms MP.heat_recip
#print axioms MP.split_heat
#print axioms MP.Allowed.outer
#print axioms MP.single_allowed
#print axioms MP.canFail_iff
#print axioms MP.odd_pass
#print axioms MP.even_product_lt
#print axioms MP.split_approach
#print axioms MP.even_pass_iff

-- Endpoints.lean
#print axioms MP.Spectrum.smaller_of_slack
#print axioms MP.Spectrum.least_radius_iff
#print axioms MP.Spectrum.radius_atRadius
#print axioms MP.Spectrum.greatest_volume
#print axioms MP.Spectrum.least_volume_iff

-- Entropy.lean
#print axioms MP.violation_large
#print axioms MP.IsCut.large_axis_of_le
#print axioms MP.plane_initial
#print axioms MP.plane_deriv
#print axioms MP.plane_contact
#print axioms MP.no_contact
#print axioms MP.score_tilt
#print axioms MP.no_local_support_of_axis
#print axioms MP.no_local_support
#print axioms MP.no_local_support_of_le

-- Floor.lean
#print axioms MP.Spectrum.atRadius_zero
#print axioms MP.Spectrum.atRadius_strict
#print axioms MP.Spectrum.angular_floor_lt
#print axioms MP.Spectrum.glb_iff_near
#print axioms MP.Spectrum.norm_threshold
#print axioms MP.Spectrum.angular_floor_iff

-- Horizon.lean
#print axioms MP.log_weighted
#print axioms MP.outer_of_heat
#print axioms MP.heat_antitone
#print axioms MP.heat_of_few_spins

-- Interval.lean
#print axioms MP.Spectrum.axisMass_mono
#print axioms MP.Spectrum.axisMass_formula
#print axioms MP.Spectrum.fits_lower
#print axioms MP.Spectrum.dilute
#print axioms MP.Spectrum.fits_upward
#print axioms MP.Spectrum.radius_interval
#print axioms MP.Spectrum.greatest_radius
#print axioms MP.Spectrum.radiusSq_mono
#print axioms MP.Spectrum.volume_interval

-- Inverse.lean
#print axioms MP.Spectrum.norm_total
#print axioms MP.Spectrum.response_radius
#print axioms MP.Spectrum.atVolume_iff_fits
#print axioms MP.Spectrum.inverse_radius
#print axioms MP.Spectrum.volume_iff

-- Isentrope.lean
#print axioms MP.Adiabatic.disc_zero
#print axioms MP.Adiabatic.y_zero
#print axioms MP.Adiabatic.adjust_zero
#print axioms MP.Adiabatic.y_deriv
#print axioms MP.Adiabatic.adjust_deriv
#print axioms MP.Adiabatic.charge_eventually
#print axioms MP.Adiabatic.rPath_zero
#print axioms MP.Adiabatic.adjust_prod_deriv
#print axioms MP.Adiabatic.rPath_deriv
#print axioms MP.Adiabatic.lambda_deriv
#print axioms MP.Adiabatic.fixed_charges

-- Limit.lean
#print axioms MP.Spectrum.near_event
#print axioms MP.Spectrum.nonzero_norm
#print axioms MP.Spectrum.tail_bound
#print axioms MP.Spectrum.near_necessary
#print axioms MP.Spectrum.odd_fit
#print axioms MP.Spectrum.near_zero_iff

-- Means.lean
#print axioms MP.Means.gap_deriv
#print axioms MP.Means.gap_cont
#print axioms MP.Means.support
#print axioms MP.Means.drop_small
#print axioms MP.Means.normalized_upper
#print axioms MP.Means.product_upper

-- Phase.lean
#print axioms MP.Even.even_small_pass
#print axioms MP.Even.canPass_iff
#print axioms MP.Even.cap_strict
#print axioms MP.Even.distinct_cuts
#print axioms MP.Even.six_upper_bounds
#print axioms MP.odd_phase
#print axioms MP.even_phase
#print axioms MP.six_phase

-- Physical.lean
#print axioms MP.Physical.radius_order
#print axioms MP.Physical.reduced_mass_iff
#print axioms MP.Physical.norm_iff
#print axioms MP.Physical.response_iff
#print axioms MP.Physical.attainable_iff
#print axioms MP.Physical.classification

-- Range.lean
#print axioms MP.Spectrum.offset_bounds
#print axioms MP.Spectrum.stretch_eq
#print axioms MP.Spectrum.edge_data
#print axioms MP.Spectrum.balanced
#print axioms MP.Spectrum.interpolate
#print axioms MP.Spectrum.product_iff

-- Ratio.lean
#print axioms MP.Ratio.peak_bounds
#print axioms MP.Ratio.peak_sq
#print axioms MP.Ratio.peak_value
#print axioms MP.Ratio.curve_deriv
#print axioms MP.Ratio.curve_cont
#print axioms MP.Ratio.rising
#print axioms MP.Ratio.falling
#print axioms MP.Ratio.two_curve_iff
#print axioms MP.Ratio.endpoint_cut
#print axioms MP.Ratio.equality_heat
#print axioms MP.Ratio.load_mono
#print axioms MP.Ratio.load_pos
#print axioms MP.Ratio.point_spec
#print axioms MP.Ratio.parametrize
#print axioms MP.Ratio.endpoint_value
#print axioms MP.Ratio.roots_iff
#print axioms MP.Ratio.peak_before
#print axioms MP.Ratio.two_positive_iff
#print axioms MP.Ratio.radius_eq
#print axioms MP.Ratio.rayTie_iff
#print axioms MP.Ratio.two_outer_iff

-- Ray.lean
#print axioms MP.ray_nonneg
#print axioms MP.ray_total
#print axioms MP.margin_as_log
#print axioms MP.ray_criterion
#print axioms MP.margin_zero
#print axioms MP.deriv_margin
#print axioms MP.secant_identity
#print axioms MP.secant_strict
#print axioms MP.secant_upper
#print axioms MP.margin_mvt
#print axioms MP.no_three_crossings
#print axioms MP.no_return

-- Redistribute.lean
#print axioms MP.concentrate_total
#print axioms MP.concentrate_zero
#print axioms MP.concentrate_one
#print axioms MP.concentrate_nonneg
#print axioms MP.heat_compare
#print axioms MP.concentrate_warm
#print axioms MP.Allowed.between
#print axioms MP.pass_on_boundary

-- Reentry.lean
#print axioms MP.margin_cont
#print axioms MP.ray_strict
#print axioms MP.ray_weak
#print axioms MP.two_crossing_chart
#print axioms MP.demoU_pos
#print axioms MP.demoU_sum
#print axioms MP.demo_physical
#print axioms MP.three_tests
#print axioms MP.physical_reentry

-- Result.lean
#print axioms MP.spins6_values
#print axioms MP.physical_counterexample

-- Signs.lean
#print axioms MP.Angular.at_equality
#print axioms MP.Angular.equality_position
#print axioms MP.Angular.pass_downward
#print axioms MP.Angular.axis_tight
#print axioms MP.Angular.tight_iff
#print axioms MP.Angular.strict_from_tight
#print axioms MP.Angular.strict_iff

-- Six.lean
#print axioms MP.Allowed.realize
#print axioms MP.six_two_axes
#print axioms MP.six_cubic
#print axioms MP.six_cubic_unique
#print axioms MP.six_exact

-- Strict.lean
#print axioms MP.heat_continuous
#print axioms MP.gain_mix
#print axioms MP.strict_total

-- Threshold.lean
#print axioms MP.turn_pos
#print axioms MP.profile_iff
#print axioms MP.profile_zero_iff
#print axioms MP.profile_origin
#print axioms MP.slope_profile
#print axioms MP.cont_profile
#print axioms MP.profile_up
#print axioms MP.profile_down
#print axioms MP.profile_negative_far
#print axioms MP.low_dim
#print axioms MP.exists_cut
#print axioms MP.IsCut.criterion
#print axioms MP.IsCut.equality
#print axioms MP.unique_positive_cut

-- Triple.lean
#print axioms MP.six_radius_identities
#print axioms MP.six_axes_exist
#print axioms MP.six_radius_iff
#print axioms MP.six_sample_of
#print axioms MP.three_signs_six

-- Twins.lean
#print axioms MP.spin_norm
#print axioms MP.volume_by_norm
#print axioms MP.first_values
#print axioms MP.second_values
#print axioms MP.equal_mass_pair

-- UnitSlice.lean
#print axioms MP.six_unit_slice
#print axioms MP.six_unit_order

-- Volume.lean
#print axioms MP.Adiabatic.correct_zero
#print axioms MP.Adiabatic.correct_deriv
#print axioms MP.Adiabatic.mass_path_rewrite
#print axioms MP.Adiabatic.mass_path_initial
#print axioms MP.Adiabatic.mass_deriv
#print axioms MP.Adiabatic.quotient_limit
#print axioms MP.Adiabatic.thermodynamic_volume
#print axioms MP.Adiabatic.outer_near_flat

-- Witness.lean
#print axioms MP.single_physical
#print axioms MP.six_dimensional_counterexample
#print axioms MP.counterexample_in_physical_units
