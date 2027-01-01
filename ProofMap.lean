import Voting
import Lean.Util.FoldConsts

/-!
# Which argument does each numbered result use?

Walk the dependencies of each elaborated proof, including private lemmas.
Importing a file that contains the named result is not enough. The result
must occur in the transitive closure of the specified declaration.
This check helps readers trace the proofs. It is separate from checking
the mathematical statements or replaying them in the kernel.
-/

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut deps : NameMap NameSet := {}
  let mut modules : NameMap Name := {}
  for mod in env.header.moduleNames, i in [:env.header.moduleNames.size] do
    unless (`Voting).isPrefixOf mod do continue
    for info in env.header.moduleData[i]!.constants do
      if info.isUnsafe || info.isPartial then continue
      deps := deps.insert info.name info.getUsedConstantsAsSet
      modules := modules.insert info.name mod
  let checks : List (Name × List Name) := [
    (`theorem1, [`Example.seven_test, `transfer, `small_committee, `few_candidates, `Limit.loyal]),
    (`lemma1, [`powers_closed, `powers_dimension, `ball_integral, `dist_mem_powers]),
    (`theorem2, [`one_mixture, `small_committee, `few_candidates, `Election.Tight.move,
      `Election.Tight.committee]),
    (`lemma2, [`minimax_lottery, `rounds_committee]),
    (`proposition1, [`one_profile_pos, `Choice.exists_goodBy, `few_exact]),
    (`proposition2, [`RayLimit.first, `Limit.second, `Limit.loyal, `Run.limit]),
    (`lemma3, [`Election.Tight.first, `Election.Tight.second]),
    (`lemma4, [`conditional_certificateBy, `Choice.exists_goodBy]),
    (`lemma5, [`Supports.not_opposite, `Supports.scale]),
    (`proposition3, [`one_profile_pos, `isCompact_hardTables, `lottery_or_law, `Tied.radial]),
    (`lemma6, [`Limit.on_ray, `Limit.exists_leading]),
    (`lemma7, [`Limit.Leading.negative, `Limit.Leading.opposite, `Limit.Leading.off_positive]),
    (`lemma8, [`Limit.Leading.near, `Limit.Leading.origin_share]),
    (`theorem3, [`embed_two, `embed_between, `plane_example, `city_block]),
    (`theorem4, [`transfer, `metric_above_two, `Exact.across_below, `Tri.small_value,
      `Cert.four_small, `Example.family]),
    (`lemma9, [`Tri.price_gaps, `Tri.slack_eq]),
    (`proposition4, [`Tri.six, `Tri.invertible, `Tri.max_margin, `Tri.at_crossing])]
  IO.FS.createDirAll ".lake/replay/deps"
  for (label, required) in checks do
    let mut work := [`Voting.Paper ++ label]
    let mut seen : NameSet := {}
    let mut lines : Array String := #[]
    repeat
      let name :: rest := work | break
      work := rest
      if seen.contains name then continue
      seen := seen.insert name
      let some mod := modules.find? name | throwError "Unknown declaration {name}"
      lines := lines.push (mod.toString ++ " " ++ name.toString)
      for dep in (deps.find? name).getD {} do
        if deps.contains dep then work := dep :: work
    for step in required do
      unless seen.contains (`Voting ++ step) do
        logError m!"{label} does not use {step} (known: {deps.contains (`Voting ++ step)})"
    IO.FS.writeFile (".lake/replay/deps/" ++ label.toString ++ ".txt")
      (String.intercalate "\n" (lines.qsort (· < ·)).toList ++ "\n")
    logInfo m!"Paper.{label} uses {required}, {lines.size} project declarations"
