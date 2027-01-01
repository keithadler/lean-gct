import LeanGCT
import Lean.Util.CollectAxioms

open Lean LeanGCT in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants do
    unless info.isTheorem && (`LeanGCT).isPrefixOf name do continue
    count := count + 1
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on disallowed constant {ax}"
  if count == 0 then throwError "No LeanGCT theorems found"
  logInfo m!"Checked {count} theorem declarations in LeanGCT"

open LeanGCT
#print axioms projection_iff
#print axioms dc_eq_find
#print axioms dc_perm_two
#print axioms dc_perm_three_le
#print axioms permanent_full_rank
#print axioms mignon_ressayre
#print axioms dc_bound
#print axioms glAction
#print axioms closure_of_orbit
#print axioms LeanGCT.Circuit.correct
#print axioms LeanGCT.Circuit.rule30_polynomial
#print axioms LeanGCT.Circuit.rule30_table
#print axioms LeanGCT.Circuit.multilinearize_degree
#print axioms LeanGCT.Circuit.multilinearize_eval
#print axioms LeanGCT.Circuit.multilinear_unique
#print axioms LeanGCT.Circuit.circuit_unique
#print axioms LeanGCT.Circuit.iterate30_correct
#print axioms LeanGCT.Circuit.iterate30_gate
#print axioms LeanGCT.Circuit.iterate30_multilinear
#print axioms LeanGCT.Circuit.centerTable_counts
#print axioms LeanGCT.Circuit.PairLaw.uniform_iff_collision
#print axioms LeanGCT.Circuit.PairLaw.uniform_iff_bias
#print axioms LeanGCT.Circuit.PairLaw.bias_tail_bound
#print axioms LeanGCT.Circuit.PairLaw.bias_tail_decay
#print axioms LeanGCT.Circuit.PairLaw.uniform_iff_trimmed
#print axioms LeanGCT.Circuit.PairLaw.mixed_left
#print axioms LeanGCT.Circuit.PairLaw.bias_cancel
#print axioms LeanGCT.Circuit.PairLaw.survivor_obstruction
#print axioms LeanGCT.Circuit.PairLaw.left_le_survivors
#print axioms LeanGCT.Circuit.PairLaw.uniform_of_left_decay
#print axioms LeanGCT.Circuit.PairLaw.left_decay_iff_shared
#print axioms LeanGCT.Circuit.PairLaw.left_tail_bound
#print axioms LeanGCT.Circuit.PairLaw.left_decay_iff_edited
#print axioms LeanGCT.Circuit.PairLaw.observations_bijective
#print axioms LeanGCT.Circuit.PairLaw.center_history_bijective
#print axioms LeanGCT.Circuit.PairLaw.outcome_toggle_left
#print axioms LeanGCT.Circuit.PairLaw.copy_history_bijective
#print axioms LeanGCT.Circuit.PairLaw.copy_collision_one
#print axioms LeanGCT.Circuit.PairLaw.shared_increment
#print axioms LeanGCT.Circuit.PairLaw.shared_limit_of_two_step
#print axioms LeanGCT.Circuit.PairLaw.step_pair
#print axioms LeanGCT.Circuit.PairLaw.two_step_balance
#print axioms LeanGCT.Circuit.PairLaw.contraction_iff_balance
#print axioms LeanGCT.Circuit.PairLaw.zero_side_increases
#print axioms LeanGCT.Circuit.PairLaw.narrow_risk
#print axioms LeanGCT.Circuit.PairLaw.collision_edit_bound
#print axioms LeanGCT.Circuit.PairLaw.two_step_of_fixed_edge
#print axioms LeanGCT.Circuit.PairLaw.shared_limit_of_fixed_edge
#print axioms LeanGCT.Circuit.PairLaw.edge_average
#print axioms LeanGCT.Circuit.PairLaw.shared_exact
#print axioms LeanGCT.Circuit.PairLaw.averaged_contraction
#print axioms LeanGCT.Circuit.PairLaw.averaged_three_five
#print axioms LeanGCT.Circuit.Timing.waves_agree
#print axioms LeanGCT.Circuit.Timing.cycle_settled
#print axioms LeanGCT.Circuit.Timing.run_period
#print axioms LeanGCT.Circuit.Timing.ring_never_settles
#print axioms LeanGCT.Circuit.Timing.hardware30_correct
#print axioms LeanGCT.Circuit.Timing.glitch30_iff
#print axioms LeanGCT.Circuit.Timing.glitchWindow_count
#print axioms LeanGCT.Circuit.Timing.lifeGates_correct
#print axioms LeanGCT.Circuit.Timing.lifeChip_correct
#print axioms LeanGCT.subst_mem_closure
#print axioms LeanGCT.padded_eq_subst
#print axioms LeanGCT.exact_mem_closure
#print axioms LeanGCT.separation_dc
#print axioms LeanGCT.gct_dc
#print axioms LeanGCT.det_sandwich
#print axioms LeanGCT.det_flip
#print axioms LeanGCT.perm_monomial
#print axioms LeanGCT.perm_flip
#print axioms LeanGCT.shear_separates
#print axioms LeanGCT.detPoly_homogeneous
#print axioms LeanGCT.permPoly_homogeneous
#print axioms LeanGCT.padded_homogeneous
#print axioms LeanGCT.totalDegree_le_dc
#print axioms LeanGCT.dc_det
#print axioms LeanGCT.Circuit.Timing.ringHardware30_correct
#print axioms LeanGCT.Circuit.Timing.viewer30_single_seed
#print axioms LeanGCT.Twins.match_iff_odd
#print axioms LeanGCT.Twins.wolfram_24_46
#print axioms LeanGCT.Fiber.simultaneous
#print axioms LeanGCT.Twins.oddDrift
#print axioms LeanGCT.Twins.affine_iff_fixed
#print axioms LeanGCT.Twins.wolfram_150_105
#print axioms LeanGCT.Classification.two_widths
#print axioms LeanGCT.Classification.classification
#print axioms LeanGCT.Classification.exactly_88
#print axioms LeanGCT.Classification.atWidth_iff
#print axioms LeanGCT.Twins.dark0
#print axioms LeanGCT.Twins.dark60
#print axioms LeanGCT.Twins.dark90
#print axioms LeanGCT.Twins.dark128
#print axioms LeanGCT.Twins.lit128
#print axioms LeanGCT.Classification.one_width_never_suffices
#print axioms LeanGCT.Classification.Small.threshold
#print axioms LeanGCT.Classification.Small.irredundant
#print axioms LeanGCT.Classification.Small.complete
#print axioms LeanGCT.Classification.Small.census4
#print axioms LeanGCT.Classification.Small.census123
#print axioms LeanGCT.Classification.Small.census124
#print axioms LeanGCT.Classification.Small.census34
#print axioms LeanGCT.Classification.Small.pairs4
#print axioms LeanGCT.Classification.Small.both_parities
#print axioms LeanGCT.Spectrum.trace_pow
#print axioms LeanGCT.Spectrum.koopman_apply
#print axioms LeanGCT.Spectrum.charpoly_iff
#print axioms LeanGCT.Classification.Spectra.five_cells
#print axioms LeanGCT.Classification.Spectra.spectral_classification
#print axioms LeanGCT.Classification.Spectra.exactly_77
#print axioms LeanGCT.Classification.Spectra.five_and_six
#print axioms LeanGCT.Classification.Spectra.one_width_never_spectral
#print axioms LeanGCT.Classification.complete_widths
#print axioms LeanGCT.Wide.wider_neighbourhoods
#print axioms LeanGCT.Wide.no_finite_set
#print axioms LeanGCT.Drift.conjugate
#print axioms LeanGCT.Patterns.every_divisor
#print axioms LeanGCT.Patterns.exponential
