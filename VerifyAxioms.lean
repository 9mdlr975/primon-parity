import PrimonParity

/-!
# Transitive dependency audit

The public results must use exactly the three standard principles below.
The audit also checks the dependencies of every other theorem imported
from the library, including private lemmas and numerical certificates.
A mismatch raises an elaboration error and makes the command fail.
-/

open Lean

private def headlines : Array Name := #[
  ``PrimonParity.rational_structure,
  ``PrimonParity.arithmetic_sectors,
  ``PrimonParity.liouville_sum,
  ``PrimonParity.moebius_sum,
  ``PrimonParity.squarefree_sum,
  ``PrimonParity.sector_factorization,
  ``PrimonParity.parity_invariance,
  ``PrimonParity.PrimeSystem.invariance,
  ``PrimonParity.PrimeSystem.factorization,
  ``PrimonParity.PrimeSystem.fermion_product,
  ``PrimonParity.PrimeSystem.mean_product,
  ``PrimonParity.PrimeSystem.artanh_sum,
  ``PrimonParity.logRatio_eq,
  ``PrimonParity.logRatio_coth,
  ``PrimonParity.universal_criterion,
  ``PrimonParity.universal_sign,
  ``PrimonParity.PrimeSystem.sign,
  ``PrimonParity.PrimeSystem.cold_tail,
  ``PrimonParity.reversal_of_transverse,
  ``PrimonParity.rational_reversal,
  ``PrimonParity.rational_critical_point,
  ``PrimonParity.CriticalTemperature.unique,
  ``PrimonParity.first_law,
  ``PrimonParity.simultaneous_maxima,
  ``PrimonParity.StrictPeak.unique,
  ``PrimonParity.basel_surplus,
  ``PrimonParity.zeta_divergence,
  ``PrimonParity.rational_boundary,
  ``PrimonParity.Critical.surplus,
  ``PrimonParity.Critical.divergence,
  ``PrimonParity.PrimeSystem.hagedorn_surplus,
  ``PrimonParity.PrimeSystem.regular_surplus,
  ``PrimonParity.PrimeSystem.power_surplus,
  ``PrimonParity.PrimeSystem.regular_sign,
  ``PrimonParity.PrimeSystem.regular_sectors,
  ``PrimonParity.dedekind_product,
  ``PrimonParity.dedekind_complex,
  ``PrimonParity.dedekind_potential,
  ``PrimonParity.number_field_sign,
  ``PrimonParity.number_field_surplus,
  ``PrimonParity.number_field_divergence,
  ``PrimonParity.ideal_surplus,
  ``PrimonParity.PrimeSystem.finite_reversal,
  ``PrimonParity.PrimeSystem.distinct_reversal,
  ``PrimonParity.Pair.threshold,
  ``PrimonParity.one_prime,
  ``PrimonParity.two_primes,
  ``PrimonParity.sharp_onset,
  ``PrimonParity.truncation_temperature,
  ``PrimonParity.truncation_reversal,
  ``PrimonParity.Prefix.strict_convergence,
  ``PrimonParity.gaussian_reversal,
  ``PrimonParity.gaussian_field_reversal,
  ``PrimonParity.gaussian_discriminant,
  ``PrimonParity.multi_reversal,
  ``PrimonParity.real838_degree,
  ``PrimonParity.real838_totally_real,
  ``PrimonParity.real838_discriminant,
  ``PrimonParity.real838_signs,
  ``PrimonParity.real_field_multi_reversal,
  ``PrimonParity.Selection.frequent_gdelta,
  ``PrimonParity.Selection.frequent_dense,
  ``PrimonParity.infinite_reversals,
  ``PrimonParity.recurrent_selections,
  ``PrimonParity.Selection.unbounded_with_prefix,
  ``PrimonParity.unbounded_finite_reversals,
  ``PrimonParity.RealFamily.Parameter.discriminant,
  ``PrimonParity.RealFamily.Parameter.distinct,
  ``PrimonParity.RealFamily.recurrent_sequence,
  ``PrimonParity.unbounded_quadratic_reversals,
  ``PrimonParity.RealFamily.progression,
  ``PrimonParity.quadratic_progression
]

private def permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let env ← getEnv
  for n in headlines do
    let some (.thmInfo _) := env.find? n | throwError "Not a theorem: {n}"
    let used ← collectAxioms n
    unless used.size == permitted.size && permitted.all used.contains do
      throwError "Unexpected dependencies for {n}: {used}"
    IO.println s!"'{n}' depends on axioms: {used.toList}"
  IO.println s!"PASS: {headlines.size} public theorems have exactly the required dependencies."

run_cmd do
  let header := (← getEnv).header
  let mut modules := 0
  let mut proofs := 0
  for mod in header.modules, data in header.moduleData do
    if (`PrimonParity).isPrefixOf mod.module then
      modules := modules + 1
      for info in data.constants do
        if let .thmInfo th := info then
          let deps ← collectAxioms th.name
          unless deps.all permitted.contains do
            throwError "Unexpected dependencies for {th.name} in {mod.module}: {deps}"
          proofs := proofs + 1
  unless modules > 0 && proofs ≥ headlines.size do
    throwError "No complete library found"
  IO.println s!"PASS: {proofs} theorem declarations in {modules} modules use only permitted dependencies."
