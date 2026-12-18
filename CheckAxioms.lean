import Erdos837

/-! Inspect the trusted axioms of the public statements and key intermediate results. -/

#print axioms Erdos837.local_nonjump
#print axioms Erdos837.lagrangian_relabel
#print axioms Erdos837.LocalBound.iff_induced
#print axioms Erdos837.frankl_rodl_nonjump
#print axioms Erdos837.bounded_order_gap
#print axioms Erdos837.RightLimit.local_witnesses
#print axioms Erdos837.nonjump_of_accumulation
#print axioms Erdos837.Split.strict_drop
#print axioms Erdos837.splitLimit_bounds
#print axioms Erdos837.split_local_witnesses
#print axioms Erdos837.splitLimit_nonjump
#print axioms Erdos837.split_edge_nonjump
#print axioms Erdos837.below_two_sevenths
#print axioms Erdos837.Pair.blend_opt
#print axioms Erdos837.transfer_gap
#print axioms Erdos837.boundary_reduction
#print axioms Erdos837.Twin.digit_lower
#print axioms Erdos837.Twin.digit_upper
#print axioms Erdos837.twinLimit_bounds
#print axioms Erdos837.twinLimit_nonjump
#print axioms Erdos837.twin_split_nonjump
#print axioms Erdos837.capped_family
#print axioms Erdos837.infinitely_many_nonjumps
#print axioms Erdos837.Intervals.pure_formula
#print axioms Erdos837.Intervals.vary
#print axioms Erdos837.Intervals.overlap
#print axioms Erdos837.Intervals.band
#print axioms Erdos837.intervalLimit_bounds
#print axioms Erdos837.intervalLimit_nonjump
#print axioms Erdos837.open_intervals
#print axioms Erdos837.main_theorem

/- Check by defining module rather than declaration namespace: this includes
private lemmas, generated declarations and the four interface definitions.
This read-only audit is not imported by the proof library. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Erdos837).isPrefixOf mod then
      modules := modules + 1
      for decl in data.constNames do
        let deps ← collectAxioms decl
        for dep in deps do
          unless allowed.contains dep do
            throwError "{mod}: {decl} depends on unexpected assumption {dep}"
        checked := checked + 1
  if checked == 0 then throwError "No project declarations found"
  logInfo m!"Checked {checked} declarations across {modules} project modules."
