import Voting
import Lean.Util.CollectAxioms

/-!
Run from the directory containing lakefile.toml after building Voting.
Every project module must be imported, even those proving an illustration
or an appendix result. Examine every declaration in those modules,
including private lemmas and definitions. Emit an exact root list for
the external checkers in .lake/replay/.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : NameSet := {}
  let mut project : NameSet := {}
  let mut seen : NameSet := {}
  let mut roots : Array String := #[]
  let mut dispatch : Nat := 0
  let mut recursors : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, i in [:env.header.moduleNames.size] do
    unless (`Voting).isPrefixOf mod do continue
    project := project.insert mod
    for info in env.header.moduleData[i]!.constants do
      -- The same generated congruence lemma can occur in several imports.
      if seen.contains info.name then continue
      seen := seen.insert info.name
      if info.isTheorem then proofs := proofs + 1
      if info.isAxiom then throwError "Local axiom {info.name}"
      -- Lean generates an unsafe dispatch function for inductive types.
      if info.isUnsafe then
        unless info.name.toString.endsWith ".ctorIdx._impl" do
          throwError "Unexpected unsafe declaration {info.name}"
        dispatch := dispatch + 1
      else if info.isPartial then
        -- Compiled implementations of structural recursion are ignored
        -- by the kernel. Export the logical (total) definitions instead.
        unless info.name.toString.endsWith "._unsafe_rec" do
          throwError "Unexpected partial declaration {info.name}"
        recursors := recursors + 1
      else
        -- These are leanexport's name and argument conventions.
        let s := info.name.toString
        if s.toList.any Char.isWhitespace || Syntax.decodeNameLit ("`" ++ s) != some info.name then
          throwError "Name cannot round-trip through leanexport: {info.name}"
        roots := roots.push s
      for ax in ← collectAxioms info.name do
        unless allowed.contains ax do
          throwError "{info.name} depends on disallowed axiom {ax}"
        used := used.insert ax
  for entry in ← System.FilePath.readDir "Voting" do
    if entry.path.extension == some "lean" then
      let mod := Name.str `Voting (entry.path.fileStem.getD "")
      unless project.contains mod do throwError "Missing import {mod}"
  if proofs == 0 then throwError "No project theorems loaded"
  IO.FS.createDirAll ".lake/replay"
  IO.FS.writeFile ".lake/replay/roots.txt" (String.intercalate "\n" roots.toList ++ "\n")
  logInfo m!"Audited {seen.toList.length} declarations in {project.toList.length} modules."
  logInfo m!"Export roots: {roots.size}, including {proofs} theorem entries. Skipped {dispatch} generated dispatch and {recursors} generated recursion implementations."
  logInfo m!"Axioms used by the project: {used.toList}"

-- The definitions behind the statements
#print Voting.Profile
#print Voting.Scene
#print Voting.Scene.strict
#print Voting.Scene.cost
#print Voting.Lot
#print Voting.voters
#print Voting.expo
#print Voting.Space
#print Voting.General
#print Voting.InLp
#print Voting.Across
#print Voting.Scope
#print Voting.Scope.full
#print Voting.MetricBound
#print Voting.LpBound
#print Voting.DMet
#print Voting.DLp
#print Voting.DMetM
#print Voting.DLpM
#print Voting.DMetNM
#print Voting.DLpNM
#print Voting.Exact.met
#print Voting.Exact.lp
#print Voting.Exact.across
#print Voting.bySize
#print Voting.strictSize
#print Voting.StrictGeneral
#print Voting.StrictInLp
#print Voting.OrdinalRule
#print Voting.Hereditary
#print Voting.HereditaryBy
#print Voting.Profile.restrict
#print Voting.Profile.share
#print Voting.Profile.balanced
#print Voting.Profile.arc
#print Voting.Profile.Objects
#print Voting.Step
#print Voting.threshold
#print Voting.rounds
#print Voting.binary
#print Voting.Election
#print Voting.Election.Comparators
#print Voting.Election.Tight
#print Voting.Election.Apart
#print Voting.Election.share
#print Voting.Triple.Respects
#print Voting.Triple.balanced
#print Voting.Supports
#print Voting.GeneralBy
#print Voting.AcrossBy
#print Voting.MetricFor
#print Voting.LpFor
#print Voting.Ranking
#print Voting.Lot.restrict
#print Voting.Labels
#print Voting.RayLimit
#print Voting.Limit
#print Voting.Limit.Leading
#print Voting.Limit.Loyal
#print Voting.Separates
#print Voting.Tri.Passes
#print Voting.Tri.miss
#print Voting.Tri.live
#print Voting.Tri.wins
#print Voting.Tri.firsts
#print Voting.Tri.lasts
#print Voting.Tri.phi
#print Voting.Tri.equalizer
#print Voting.Tri.weight
#print Voting.Price.suffix
#print Voting.Price.drop
#print Voting.Fixed.OK
#print Voting.Condorcet.profile
#print Voting.Example.election
#print Voting.Condorcet.pair
#print Voting.Condorcet.cert
#print Voting.Election.reach
#print Voting.Election.radius

-- The 17 numbered results in the order of the paper
#check @Voting.Paper.theorem1
#check @Voting.Paper.lemma1
#check @Voting.Paper.theorem2
#check @Voting.Paper.lemma2
#check @Voting.Paper.proposition1
#check @Voting.Paper.proposition2
#check @Voting.Paper.lemma3
#check @Voting.Paper.lemma4
#check @Voting.Paper.lemma5
#check @Voting.Paper.proposition3
#check @Voting.Paper.lemma6
#check @Voting.Paper.lemma7
#check @Voting.Paper.lemma8
#check @Voting.Paper.theorem3
#check @Voting.Paper.theorem4
#check @Voting.Paper.lemma9
#check @Voting.Paper.proposition4

-- The claims without a number
#check @Voting.Paper.between_benchmarks
#check @Voting.Paper.exponent_interval
#check @Voting.Paper.deterministic_example
#check @Voting.Paper.rules
#check @Voting.Paper.realization
#check @Voting.Paper.ties
#check @Voting.Paper.condorcet_cycle
#check @Voting.Paper.two_candidate_benchmark
#check @Voting.Paper.line_bound
#check @Voting.Paper.squares_rule
#check @Voting.Paper.support_bounds
#check @Voting.Paper.first_place_test
#check @Voting.Paper.random_favorite
#check @Voting.Paper.two_favorites
#check @Voting.Paper.lottery_deletion
#check @Voting.Paper.candidate_limits
#check @Voting.Paper.tests
#check @Voting.Paper.seven_voters
#check @Voting.Paper.why_a_margin
#check @Voting.Paper.survivors
#check @Voting.Paper.thresholds
#check @Voting.Paper.committee_objections
#check @Voting.Paper.path_bounds
#check @Voting.Paper.price_test
#check @Voting.Paper.unit_prices
#check @Voting.Paper.cycle_certificate
#check @Voting.Paper.midpoints
#check @Voting.Paper.limiting_election
#check @Voting.Paper.limiting_rays
#check @Voting.Paper.farthest_locations
#check @Voting.Paper.constant_vanishes
#check @Voting.Paper.planar_example
#check @Voting.Paper.largest_coordinate
#check @Voting.Paper.size_table
#check @Voting.Paper.exact_optimum
#check @Voting.Paper.compromise_family
#check @Voting.Paper.dimension_suffices
#check @Voting.Paper.large_exponents
#check @Voting.Paper.city_block_realization
#check @Voting.Paper.small_electorates
#check @Voting.Paper.metric_lower_bound

-- Axioms of each statement
#print axioms Voting.Paper.theorem1
#print axioms Voting.Paper.lemma1
#print axioms Voting.Paper.theorem2
#print axioms Voting.Paper.lemma2
#print axioms Voting.Paper.proposition1
#print axioms Voting.Paper.proposition2
#print axioms Voting.Paper.lemma3
#print axioms Voting.Paper.lemma4
#print axioms Voting.Paper.lemma5
#print axioms Voting.Paper.proposition3
#print axioms Voting.Paper.lemma6
#print axioms Voting.Paper.lemma7
#print axioms Voting.Paper.lemma8
#print axioms Voting.Paper.theorem3
#print axioms Voting.Paper.theorem4
#print axioms Voting.Paper.lemma9
#print axioms Voting.Paper.proposition4
#print axioms Voting.Paper.between_benchmarks
#print axioms Voting.Paper.exponent_interval
#print axioms Voting.Paper.deterministic_example
#print axioms Voting.Paper.rules
#print axioms Voting.Paper.realization
#print axioms Voting.Paper.ties
#print axioms Voting.Paper.condorcet_cycle
#print axioms Voting.Paper.two_candidate_benchmark
#print axioms Voting.Paper.line_bound
#print axioms Voting.Paper.squares_rule
#print axioms Voting.Paper.support_bounds
#print axioms Voting.Paper.first_place_test
#print axioms Voting.Paper.random_favorite
#print axioms Voting.Paper.two_favorites
#print axioms Voting.Paper.lottery_deletion
#print axioms Voting.Paper.candidate_limits
#print axioms Voting.Paper.tests
#print axioms Voting.Paper.seven_voters
#print axioms Voting.Paper.why_a_margin
#print axioms Voting.Paper.survivors
#print axioms Voting.Paper.thresholds
#print axioms Voting.Paper.committee_objections
#print axioms Voting.Paper.path_bounds
#print axioms Voting.Paper.price_test
#print axioms Voting.Paper.unit_prices
#print axioms Voting.Paper.cycle_certificate
#print axioms Voting.Paper.midpoints
#print axioms Voting.Paper.limiting_election
#print axioms Voting.Paper.limiting_rays
#print axioms Voting.Paper.farthest_locations
#print axioms Voting.Paper.constant_vanishes
#print axioms Voting.Paper.planar_example
#print axioms Voting.Paper.largest_coordinate
#print axioms Voting.Paper.size_table
#print axioms Voting.Paper.exact_optimum
#print axioms Voting.Paper.compromise_family
#print axioms Voting.Paper.dimension_suffices
#print axioms Voting.Paper.large_exponents
#print axioms Voting.Paper.city_block_realization
#print axioms Voting.Paper.small_electorates
#print axioms Voting.Paper.metric_lower_bound
