import Lean.Replay

open Lean

-- Read the clean replay objects as data. The initial environment has
-- only package imports and cannot resolve any local project modules.
def main (files : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut imports : Array Import := #[]
  let mut cs : HashMap Name ConstantInfo := {}
  let mut skipped := 0
  for file in files do
    let (m, _) ← readModuleData file
    for i in m.imports do
      if i.module == `Init || (`Mathlib).isPrefixOf i.module then
        imports := imports.push i
    for c in m.constants do
      if c.isUnsafe || c.isPartial then
        IO.println s!"Excluded compiler declaration {c.name}"
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := c then
        throw (IO.userError s!"Local axiom {c.name}")
      if c.getUsedConstantsAsSet.contains `sorryAx then
        throw (IO.userError s!"Placeholder in {c.name}")
      if cs.contains c.name then
        throw (IO.userError s!"Duplicate {c.name}")
      cs := cs.insert c.name c
  let env ← importModules imports {}
  for (n, _) in cs.toList do
    if env.contains n then
      throw (IO.userError s!"Already in package environment {n}")
  let checked ← Environment.replay cs env
  for (n, _) in cs.toList do
    unless checked.contains n do
      throw (IO.userError s!"Missing {n}")
  let publicNames : List Name := [
    `MaxWidth.Bounds.supports_on_subset,
    `MaxWidth.Bounds.support_floor,
    `MaxWidth.Bounds.width,
    `MaxWidth.Bounds.polynomial,
    `MaxWidth.Bounds.linear,
    `MaxWidth.Bounds.uniform,
    `MaxWidth.Bounds.quadratic,
    `MaxWidth.Bounds.quadratic_large,
    `MaxWidth.Bounds.quadratic_mixed,
    `MaxWidth.Bounds.quadratic_log_5_112,
    `MaxWidth.Bounds.quadratic_log_22,
    `MaxWidth.Bounds.power,
    `MaxWidth.Bounds.finite,
    `MaxWidth.Bounds.subcubic,
    `MaxWidth.Bounds.every_power,
    `MaxWidth.Bounds.polynomial_eventually,
    `MaxWidth.Bounds.local_density,
    `MaxWidth.Bounds.local_price,
    `MaxWidth.Bounds.subset,
    `MaxWidth.Bounds.triples,
    `MaxWidth.Bounds.weighted,
    `MaxWidth.Bounds.sparse_profile,
    `MaxWidth.Bounds.by_size,
    `MaxWidth.Bounds.finite_sizes,
    `MaxWidth.Bounds.shared_witnesses]
  let basics : List Name := [`MaxWidth.Network, `MaxWidth.Network.eval,
    `MaxWidth.Network.W₁, `MaxWidth.Maximum, `MaxWidth.Point, `MaxWidth.relu]
  for n in publicNames do
    let some d := cs.find? n | throw (IO.userError s!"Missing public theorem {n}")
    let .thmInfo _ := d | throw (IO.userError s!"Expected a theorem {n}")
    for dep in d.type.getUsedConstants do
      unless env.contains dep || basics.contains dep do
        throw (IO.userError s!"Unexpected dependency in type of {n}: {dep}")
    IO.println s!"Clean statement and replay {n}"
  for n in [`MaxWidth.supportLaw, `MaxWidth.rawSupportLaw, `MaxWidth.supportFloor, `MaxWidth.logBoundList, `MaxWidth.tripleFromLaw, `MaxWidth.supportProfileFromLaw, `MaxWidth.every_power_isLittleO, `MaxWidth.raw_bounds, `MaxWidth.superpolynomial_of_triples, `MaxWidth.tripleDensityLarge, `RawSupports.density, `RawSupports.eventual, `MaxWidth.restrict_supports, `MaxWidth.localTripleDensity, `MaxWidth.superpolynomial_on_subset, `MaxWidth.supportProfile, `MaxWidth.superpolynomial_of_profile, `MaxWidth.superpolynomial_by_size, `MaxWidth.superpolynomial_finite_sizes, `RawSupports.subset, `RawSupports.sizes, `MaxWidth.quadratic_log_mixed, `MaxWidth.quadratic_log_23, `MaxWidth.raw_mixed, `Raw.bounds,
            `MaxWidth.priceRational,
            `MaxWidth.pricePolynomial,
            `DeCaen.hitting,
            `Exchange.Counting.Perm.Strong.finiteDeCaen,
            `MaxWidth.strongRational,
            `MaxWidth.strongPolynomial,
            `MaxWidth.strongSubcubic,
            `Exchange.crossObstruction,
            `Exchange.crossLive,
            `Exchange.Counting.Perm.Refined.eightList,
            `Exchange.Counting.Blocks.Induced.sharp,
            `MaxWidth.Network.eval,
            `MaxWidth.Maximum,
            `MaxWidth.superpolynomial_second_width,
            `MaxWidth.injection_budget,
            `MaxWidth.injection_tradeoff,
            `MaxWidth.injection_tradeoff_dense,
            `MaxWidth.power_second_width,
            `MaxWidth.sqrt_second_width,
            `MaxWidth.polynomial_first_width,
            `MaxWidth.injection_superpolynomial,
            `MaxWidth.rounded_second_width,
            `MaxWidth.sqrt_second_width_floor,
            `MaxWidth.sqrt_exponential,
            `MaxWidth.quadratic_block_bound,
            `MaxWidth.quadratic_block_square,
            `MaxWidth.quadratic_log_gain_refined,
            `MaxWidth.quadratic_log_gain_strong,
            `MaxWidth.quadratic_log_gain,
            `MaxWidth.linear_second_width,
            `MaxWidth.induced_log_gain,
            `MaxWidth.uniform_log_bound_sharp,
            `MaxWidth.uniform_first_width_sharp,
            `MaxWidth.uniform_superpolynomial_second_width_sharp,
            `MaxWidth.quadratic_log_sharp,
            `MaxWidth.quadratic_log_200,
            `MaxWidth.quadratic_log_198] do
    unless cs.contains n do
      throw (IO.userError s!"Missing target {n}")
    IO.println s!"Replayed {n}"
  IO.println s!"PASS {files.length} objects, {cs.toList.length} safe total declarations, {skipped} excluded."
