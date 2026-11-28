import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PeriodicGlobalStability

/-!
# Physical gap bridge

The periodic rigidity theorem is stated in the exponential variables `q_i`.
This file records the analytic bridge back to physical gaps `d_i` when
`q_i = exp (-kappa * d_i)`.  The lower exponential secant bound is separated
from the cycle algebra so that the latter can be reused for other kernels.
-/

namespace AlternatingChains

set_option maxHeartbeats 10000000

/-- On a bounded nonnegative gap interval, the exponential map has an explicit
    lower secant slope. -/
theorem exp_gap_lower_lipschitz
    (kappa d e dmax : ℝ)
    (hk : 0 ≤ kappa)
    (hdmax : d ≤ dmax) (hemax : e ≤ dmax) :
    kappa * Real.exp (-kappa * dmax) * |d - e| ≤
      |Real.exp (-kappa * d) - Real.exp (-kappa * e)| := by
  rcases le_total d e with hde | hed
  · have harg : -kappa * e ≤ -kappa * d := by
      nlinarith
    have hsign : 0 ≤ Real.exp (-kappa * d) - Real.exp (-kappa * e) := by
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr harg)
    rw [abs_of_nonpos (sub_nonpos.mpr hde), abs_of_nonneg hsign]
    have hx : 0 ≤ kappa * (e - d) := mul_nonneg hk (sub_nonneg.mpr hde)
    have hexp : kappa * (e - d) ≤
        Real.exp (kappa * (e - d)) - 1 := by
      have h := Real.add_one_le_exp (kappa * (e - d))
      linarith
    have hfactor : Real.exp (-kappa * d) - Real.exp (-kappa * e) =
        Real.exp (-kappa * e) *
          (Real.exp (kappa * (e - d)) - 1) := by
      have hrel : Real.exp (-kappa * d) =
          Real.exp (-kappa * e) * Real.exp (kappa * (e - d)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hrel]
      ring
    rw [hfactor]
    have hbase : Real.exp (-kappa * dmax) ≤ Real.exp (-kappa * e) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hmul : Real.exp (-kappa * dmax) * (kappa * (e - d)) ≤
        Real.exp (-kappa * e) * (Real.exp (kappa * (e - d)) - 1) := by
      have hleft : 0 ≤ kappa * (e - d) := hx
      have hright : 0 ≤ Real.exp (kappa * (e - d)) - 1 := by linarith
      calc
        Real.exp (-kappa * dmax) * (kappa * (e - d)) ≤
            Real.exp (-kappa * e) * (kappa * (e - d)) :=
          mul_le_mul_of_nonneg_right hbase hleft
        _ ≤ Real.exp (-kappa * e) *
            (Real.exp (kappa * (e - d)) - 1) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    nlinarith [hmul]
  · have harg : -kappa * d ≤ -kappa * e := by
      nlinarith
    have hsign : Real.exp (-kappa * d) - Real.exp (-kappa * e) ≤ 0 := by
      exact sub_nonpos.mpr (Real.exp_le_exp.mpr harg)
    rw [abs_of_nonneg (sub_nonneg.mpr hed), abs_of_nonpos hsign]
    have hx : 0 ≤ kappa * (d - e) := mul_nonneg hk (sub_nonneg.mpr hed)
    have hexp : kappa * (d - e) ≤
        Real.exp (kappa * (d - e)) - 1 := by
      have h := Real.add_one_le_exp (kappa * (d - e))
      linarith
    have hfactor : Real.exp (-kappa * e) - Real.exp (-kappa * d) =
        Real.exp (-kappa * d) *
          (Real.exp (kappa * (d - e)) - 1) := by
      have hrel : Real.exp (-kappa * e) =
          Real.exp (-kappa * d) * Real.exp (kappa * (d - e)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hrel]
      ring
    rw [show -(Real.exp (-kappa * d) - Real.exp (-kappa * e)) =
        Real.exp (-kappa * e) - Real.exp (-kappa * d) by ring]
    rw [hfactor]
    have hbase : Real.exp (-kappa * dmax) ≤ Real.exp (-kappa * d) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hmul : Real.exp (-kappa * dmax) * (kappa * (d - e)) ≤
        Real.exp (-kappa * d) * (Real.exp (kappa * (d - e)) - 1) := by
      have hleft : 0 ≤ kappa * (d - e) := hx
      have hright : 0 ≤ Real.exp (kappa * (d - e)) - 1 := by linarith
      calc
        Real.exp (-kappa * dmax) * (kappa * (d - e)) ≤
            Real.exp (-kappa * d) * (kappa * (d - e)) :=
          mul_le_mul_of_nonneg_right hbase hleft
        _ ≤ Real.exp (-kappa * d) *
            (Real.exp (kappa * (d - e)) - 1) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    nlinarith [hmul]

/-- The cycle rigidity estimate transfers to physical gap differences whenever
    the exponential gap map has the lower secant slope `slope`. -/
theorem finite_cycle_physical_gap_rigidity
    {G : Type*} [Fintype G] [AddCommGroup G]
    (a : G) (rho slope : ℝ) (d q t p : G → ℝ)
    (hrho : rho < 1) (hslope : 0 ≤ slope)
    (hq : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i ≤ rho)
    (ht : ∀ i, (1 + q i) * t i = 1 - q i)
    (hp : ∀ i, p i + q i * p (i + a) = 1 - q i)
    (hsecant : ∀ i,
      slope * |d i - d (i + a)| ≤ |q i - q (i + a)|) :
    (1 - rho) * slope^2 *
        (∑ i, (d i - d (i + a))^2) ≤
      (1 + rho)^5 * (∑ i, (t i - p i)) := by
  have hmain := finite_cycle_quantitative_rigidity_improved
    a rho q t p hrho hq hqr ht hp
  have hterm : ∀ i,
      slope^2 * (d i - d (i + a))^2 ≤
        (q i - q (i + a))^2 := by
    intro i
    have hs := hsecant i
    have hsq := sq_le_sq₀
      (mul_nonneg hslope (abs_nonneg _)) (abs_nonneg _) |>.2 hs
    simpa [sq_abs, mul_pow] using hsq
  have hsum : slope^2 * (∑ i, (d i - d (i + a))^2) ≤
      ∑ i, (q i - q (i + a))^2 := by
    calc
      slope^2 * (∑ i, (d i - d (i + a))^2) =
          ∑ i, slope^2 * (d i - d (i + a))^2 := by
            rw [Finset.mul_sum]
      _ ≤ ∑ i, (q i - q (i + a))^2 :=
        Finset.sum_le_sum (fun i hi ↦ hterm i)
  have hrho0 : 0 ≤ 1 - rho := by linarith
  have hleft := mul_le_mul_of_nonneg_left hsum hrho0
  calc
    (1 - rho) * slope^2 * (∑ i, (d i - d (i + a))^2) =
        (1 - rho) * (slope^2 * (∑ i, (d i - d (i + a))^2)) := by ring
    _ ≤ (1 - rho) * (∑ i, (q i - q (i + a))^2) := hleft
    _ ≤ (1 + rho)^5 * (∑ i, (t i - p i)) := hmain

/- If the gap factors are the exponential variables of the physical chain,
   the secant slope is explicit on any bounded gap interval. -/
theorem finite_cycle_exponential_gap_rigidity
    {G : Type*} [Fintype G] [AddCommGroup G]
    (a : G) (rho kappa dmax : ℝ) (d q t p : G → ℝ)
    (hrho : rho < 1) (hk : 0 ≤ kappa)
    (hdbound : ∀ i, d i ≤ dmax)
    (hqexp : ∀ i, q i = Real.exp (-kappa * d i))
    (hq : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i ≤ rho)
    (ht : ∀ i, (1 + q i) * t i = 1 - q i)
    (hp : ∀ i, p i + q i * p (i + a) = 1 - q i) :
    (1 - rho) * (kappa * Real.exp (-kappa * dmax))^2 *
        (∑ i, (d i - d (i + a))^2) ≤
      (1 + rho)^5 * (∑ i, (t i - p i)) := by
  apply finite_cycle_physical_gap_rigidity a rho
    (kappa * Real.exp (-kappa * dmax)) d q t p hrho
    (mul_nonneg hk (Real.exp_pos _).le) hq hqr ht hp
  intro i
  rw [hqexp i, hqexp (i + a)]
  exact exp_gap_lower_lipschitz kappa (d i) (d (i + a)) dmax hk
    (hdbound i) (hdbound (i + a))

end AlternatingChains
