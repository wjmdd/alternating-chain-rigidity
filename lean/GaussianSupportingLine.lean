import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supporting-line engine for the Gaussian collision-closure argument

The Gaussian ground-state manuscript reduces the separated-chain comparison to
two tangent inequalities.  This file formalizes that reduction independently
of the analytic estimates proving those tangents for `exp (-x^2)`.
-/

namespace AlternatingChains

open scoped BigOperators

theorem finite_supporting_line_lower_bound
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ℝ) (P : ℝ → ℝ)
    (s t pSlope rSlope pValue rValue rAtS hValue hSlope : ℝ)
    (hmean : ∑ i, d i = (Fintype.card ι : ℝ) * s)
    (hP : ∀ x : ℝ, pValue + pSlope * (x - t) ≤ P x)
    (hR : rValue + rSlope * (s - t) ≤ rAtS)
    (hdecomp : hValue = 2 * (∑ i, P (d i)) +
      2 * (Fintype.card ι : ℝ) * rAtS)
    (henergy : hSlope = 2 * pSlope + 2 * rSlope) :
    (Fintype.card ι : ℝ) *
        ((2 * pValue + 2 * rValue) + hSlope * (s - t)) ≤ hValue := by
  have hsum :
      (Fintype.card ι : ℝ) * (pValue + pSlope * (s - t)) ≤
        ∑ i, P (d i) := by
    have hterm : ∀ i, pValue + pSlope * (d i - t) ≤ P (d i) := by
      intro i
      exact hP (d i)
    have hsum' := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
      (fun i hi => hterm i)
    have hlinear :
        ∑ i, (pValue + pSlope * (d i - t)) =
          (Fintype.card ι : ℝ) * (pValue + pSlope * (s - t)) := by
      simp only [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      rw [hmean]
      ring
    rw [hlinear] at hsum'
    exact hsum'
  have hR' :
      (Fintype.card ι : ℝ) *
          (rValue + rSlope * (s - t)) ≤
        (Fintype.card ι : ℝ) * rAtS := by
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  rw [hdecomp, henergy]
  nlinarith [hsum, hR']

end AlternatingChains
