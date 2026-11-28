import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite-period limit of the uniform local coefficient

The finite-period uniform spectral candidate has denominator
`(1 + rho)^3 * (1 + 2 * rho * cos (2*pi/n) + rho^2)`.  This file proves its
limit as the period tends to infinity.  It does not assert the unresolved
global variable-coefficient sharp inequality.
-/

namespace AlternatingChains

open scoped Topology

noncomputable def uniformLocalCoefficient (rho c : ℝ) : ℝ :=
  (1 - rho) / ((1 + rho)^3 * (1 + 2 * rho * c + rho^2))

noncomputable def finiteUniformCoefficient (rho : ℝ) (n : ℕ) : ℝ :=
  uniformLocalCoefficient rho (Real.cos (2 * Real.pi / (n : ℝ)))

theorem cos_two_pi_div_nat_tendsto_one :
    Filter.Tendsto
      (fun n : ℕ => Real.cos (2 * Real.pi / (n : ℝ)))
      (Filter.atTop : Filter ℕ) (𝓝 1) := by
  have hn : Filter.Tendsto (fun n : ℕ => (n : ℝ))
      (Filter.atTop : Filter ℕ) Filter.atTop := tendsto_natCast_atTop_atTop
  have hi : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹)
      (Filter.atTop : Filter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hn
  have ha : Filter.Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ)⁻¹)
      (Filter.atTop : Filter ℕ) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hi)
  convert (Real.continuous_cos.tendsto 0).comp ha using 1
  simp

theorem finite_uniform_coefficient_tendsto
    (rho : ℝ) (hrho : 0 ≤ rho) :
    Filter.Tendsto (finiteUniformCoefficient rho)
      (Filter.atTop : Filter ℕ)
      (𝓝 ((1 - rho) / (1 + rho)^5)) := by
  have hden : (1 + rho)^3 * (1 + 2*rho*1 + rho^2) ≠ 0 := by
    positivity
  have hnum : ContinuousAt (fun _ : ℝ => 1 - rho) 1 := continuousAt_const
  have hbase : ContinuousAt (fun _ : ℝ => 1 + rho) 1 := continuousAt_const
  have hpow : ContinuousAt (fun _ : ℝ => (1 + rho)^3) 1 := hbase.pow 3
  have hlin : ContinuousAt (fun c : ℝ => 1 + 2*rho*c + rho^2) 1 := by
    fun_prop
  have hdenfun : ContinuousAt
      (fun c : ℝ => (1 + rho)^3 * (1 + 2*rho*c + rho^2)) 1 :=
    hpow.mul hlin
  have hc : ContinuousAt (fun c : ℝ => uniformLocalCoefficient rho c) 1 := by
    unfold uniformLocalCoefficient
    exact hnum.div₀ hdenfun hden
  have hlim := hc.tendsto.comp cos_two_pi_div_nat_tendsto_one
  have hvalue : uniformLocalCoefficient rho 1 =
      (1 - rho) / (1 + rho)^5 := by
    unfold uniformLocalCoefficient
    ring
  simpa [finiteUniformCoefficient, hvalue] using hlim

end AlternatingChains
