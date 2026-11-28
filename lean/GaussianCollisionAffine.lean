import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Affine density reduction in the collision closure

Once the separated residual chain has a supporting-line lower bound, inserting
neutral coincident pairs is an algebraic operation.  This file proves the
resulting affine lower bound without assuming any Gaussian estimates.
-/

namespace AlternatingChains

theorem collision_affine_lower_bound
    (n m h s t e eSlope residualEnergy totalEnergy mu : ℝ)
    (hn : 0 < n)
    (hmean : m * s = n * h)
    (hresidual : m * (e + eSlope * (s - t)) ≤ residualEnergy)
    (htotal : totalEnergy = n - m + residualEnergy)
    (hmu : mu = e - t * eSlope) :
    n * (mu + h * eSlope + (1 - m / n) * (1 - mu)) ≤ totalEnergy := by
  have hn0 : 0 < n := hn
  have hscaled : m * eSlope * s = n * h * eSlope := by
    calc
      m * eSlope * s = (m * s) * eSlope := by ring
      _ = (n * h) * eSlope := by rw [hmean]
      _ = n * h * eSlope := by ring
  have hresidual' :
      n - m + m * (e + eSlope * (s - t)) ≤ totalEnergy := by
    rw [htotal]
    linarith
  rw [hmu]
  have htarget :
      n * (e - t * eSlope + h * eSlope + (1 - m / n) *
        (1 - (e - t * eSlope))) =
      n - m + m * (e + eSlope * (s - t)) := by
    field_simp [ne_of_gt hn]
    nlinarith [hscaled]
  rw [htarget]
  exact hresidual'

theorem collision_affine_at_tangent
    (n m h s t e eSlope residualEnergy totalEnergy : ℝ)
    (hn : 0 < n)
    (hmean : m * s = n * h)
    (hresidual : m * (e + eSlope * (s - t)) ≤ residualEnergy)
    (htotal : totalEnergy = n - m + residualEnergy)
    (htangent : e - t * eSlope = 1) :
    n * (1 + h * eSlope + (1 - m / n) * 0) ≤ totalEnergy := by
  have h := collision_affine_lower_bound n m h s t e eSlope residualEnergy
    totalEnergy (e - t * eSlope) hn hmean hresidual htotal rfl
  simpa [htangent] using h

end AlternatingChains
