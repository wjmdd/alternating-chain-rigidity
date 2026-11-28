import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Real.Basic

/-!
# Infinite-period transfer principle

The periodic rigidity constant is independent of the period.  This file
formalizes the exact limit passage needed when a sequence of periodic cells
has convergent normalized variation and energy.  The analytic work of proving
those two limits for a chosen particle-chain family remains separate.
-/

namespace AlternatingChains

open scoped Topology

/-- An inequality with period-independent coefficients survives a convergent
    infinite-period limit. -/
theorem tendsto_periodic_rigidity_bound
    (alpha beta : ℝ) (variation energy : ℕ → ℝ)
    (variationLimit energyLimit : ℝ)
    (hbound : ∀ n, alpha * variation n ≤ beta * energy n)
    (hvariation : Filter.Tendsto variation (Filter.atTop : Filter ℕ)
      (𝓝 variationLimit))
    (henergy : Filter.Tendsto energy (Filter.atTop : Filter ℕ)
      (𝓝 energyLimit)) :
    alpha * variationLimit ≤ beta * energyLimit := by
  have hvariation' :
      Filter.Tendsto (fun n => alpha * variation n) (Filter.atTop : Filter ℕ)
        (𝓝 (alpha * variationLimit)) := by
    simpa only using (tendsto_const_nhds.mul hvariation)
  have henergy' :
      Filter.Tendsto (fun n => beta * energy n) (Filter.atTop : Filter ℕ)
        (𝓝 (beta * energyLimit)) := by
    simpa only using (tendsto_const_nhds.mul henergy)
  exact le_of_tendsto_of_tendsto (b := (Filter.atTop : Filter ℕ)) hvariation' henergy'
    (Filter.Eventually.of_forall hbound)

/-- The same transfer in the physical-gap normalization supplied by
    `finite_cycle_physical_gap_rigidity`. -/
theorem tendsto_physical_gap_bound
    (rho slope : ℝ) (variation energy : ℕ → ℝ)
    (variationLimit energyLimit : ℝ)
    (hbound : ∀ n,
      (1 - rho) * slope^2 * variation n ≤
        (1 + rho)^5 * energy n)
    (hvariation : Filter.Tendsto variation (Filter.atTop : Filter ℕ)
      (𝓝 variationLimit))
    (henergy : Filter.Tendsto energy (Filter.atTop : Filter ℕ)
      (𝓝 energyLimit)) :
    (1 - rho) * slope^2 * variationLimit ≤
      (1 + rho)^5 * energyLimit := by
  exact tendsto_periodic_rigidity_bound
    ((1 - rho) * slope^2) ((1 + rho)^5)
    variation energy variationLimit energyLimit hbound
    hvariation henergy

end AlternatingChains
