import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NewQuantitativeStability

/-!
# Exact quadratic forms and the sharp uniform four-cycle mode

The old quantitative estimate uses two termwise inequalities.  This file
records the exact quadratic-form identities behind the estimate and proves
the sharp spectral inequality at a uniform four-cycle.  The latter is the
linearized statement whose coefficient is

  `(1 - q) / ((1 + q)^3 * (1 + q^2))`.

The spectral statement is intentionally separated from the variable-coefficient
global problem.  It is a theorem about the uniform response operator, so its
scope is explicit in the hypotheses.
-/

namespace AlternatingChains

set_option maxHeartbeats 5000000

theorem four_cycle_uniform_response_sharp
    (q x0 x1 x2 x3 y0 y1 y2 y3 : ℝ)
    (hq : 0 ≤ q)
    (hsum : x0 + x1 + x2 + x3 = 0)
    (h0 : 2 * y0 = (1 + q) * (x0 + q * x1))
    (h1 : 2 * y1 = (1 + q) * (x1 + q * x2))
    (h2 : 2 * y2 = (1 + q) * (x2 + q * x3))
    (h3 : 2 * y3 = (1 + q) * (x3 + q * x0)) :
    4 * (y0^2 + y1^2 + y2^2 + y3^2) ≤
      (1 + q)^2 * (1 + q^2) * (x0^2 + x1^2 + x2^2 + x3^2) := by
  have hid :
      (1 + q^2) * (x0^2 + x1^2 + x2^2 + x3^2) -
          ((x0 + q * x1)^2 + (x1 + q * x2)^2 +
            (x2 + q * x3)^2 + (x3 + q * x0)^2) =
        q * ((x0 + x2)^2 + (x1 + x3)^2) -
          q * (x0 + x1 + x2 + x3)^2 := by
    ring
  have hzero : (x0 + x1 + x2 + x3)^2 = 0 := by
    rw [hsum]
    norm_num
  have hnon_sum : 0 ≤ (x0 + x2)^2 + (x1 + x3)^2 := by
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnon : 0 ≤ q * ((x0 + x2)^2 + (x1 + x3)^2) :=
    mul_nonneg hq hnon_sum
  have hspec :
      (x0 + q * x1)^2 + (x1 + q * x2)^2 +
          (x2 + q * x3)^2 + (x3 + q * x0)^2 ≤
        (1 + q^2) * (x0^2 + x1^2 + x2^2 + x3^2) := by
    nlinarith [hid, hzero, hnon]
  have hy :
      4 * (y0^2 + y1^2 + y2^2 + y3^2) =
        (1 + q)^2 *
          ((x0 + q * x1)^2 + (x1 + q * x2)^2 +
            (x2 + q * x3)^2 + (x3 + q * x0)^2) := by
    calc
      4 * (y0^2 + y1^2 + y2^2 + y3^2) =
          (2 * y0)^2 + (2 * y1)^2 + (2 * y2)^2 + (2 * y3)^2 := by ring
      _ = ((1 + q) * (x0 + q * x1))^2 +
          ((1 + q) * (x1 + q * x2))^2 +
          ((1 + q) * (x2 + q * x3))^2 +
          ((1 + q) * (x3 + q * x0))^2 := by
            rw [h0, h1, h2, h3]
      _ = _ := by ring
  calc
    4 * (y0^2 + y1^2 + y2^2 + y3^2) =
        (1 + q)^2 *
          ((x0 + q * x1)^2 + (x1 + q * x2)^2 +
            (x2 + q * x3)^2 + (x3 + q * x0)^2) := hy
    _ ≤ (1 + q)^2 * ((1 + q^2) *
          (x0^2 + x1^2 + x2^2 + x3^2)) := by
      exact mul_le_mul_of_nonneg_left hspec (sq_nonneg _)
    _ = (1 + q)^2 * (1 + q^2) *
          (x0^2 + x1^2 + x2^2 + x3^2) := by ring

theorem four_cycle_uniform_linearized_rigidity
    (q t x0 x1 x2 x3 y0 y1 y2 y3 : ℝ)
    (hq : 0 ≤ q) (hqt : q < 1)
    (ht : (1 + q) * t = 1 - q)
    (hsum : x0 + x1 + x2 + x3 = 0)
    (h0 : 2 * y0 = (1 + q) * (x0 + q * x1))
    (h1 : 2 * y1 = (1 + q) * (x1 + q * x2))
    (h2 : 2 * y2 = (1 + q) * (x2 + q * x3))
    (h3 : 2 * y3 = (1 + q) * (x3 + q * x0)) :
    4 * (1 - q) * (y0^2 + y1^2 + y2^2 + y3^2) ≤
      t * (1 + q)^3 * (1 + q^2) *
        (x0^2 + x1^2 + x2^2 + x3^2) := by
  have hsharp := four_cycle_uniform_response_sharp q x0 x1 x2 x3 y0 y1 y2 y3
    hq hsum h0 h1 h2 h3
  have hnon : 0 ≤ 1 - q := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsharp hnon
  calc
    4 * (1 - q) * (y0^2 + y1^2 + y2^2 + y3^2) =
        (1 - q) * (4 * (y0^2 + y1^2 + y2^2 + y3^2)) := by ring
    _ ≤ (1 - q) * ((1 + q)^2 * (1 + q^2) *
        (x0^2 + x1^2 + x2^2 + x3^2)) := by
      simpa [mul_assoc] using hmul
    _ = t * (1 + q)^3 * (1 + q^2) *
        (x0^2 + x1^2 + x2^2 + x3^2) := by
      rw [← ht]
      ring

theorem four_cycle_uniform_mode_attains_sharp
    (q a b : ℝ) :
    4 * (((1 + q) * (a + q * b) / 2)^2 +
      ((1 + q) * (b - q * a) / 2)^2 +
      ((1 + q) * (-a - q * b) / 2)^2 +
      ((1 + q) * (-b + q * a) / 2)^2) =
      (1 + q)^2 * (1 + q^2) *
        (a^2 + b^2 + (-a)^2 + (-b)^2) := by
  ring

theorem four_cycle_exact_quadratic_forms
    (q0 q1 q2 q3 t0 t1 t2 t3 p0 p1 p2 p3 r0 r1 r2 r3 : ℝ)
    (hq0 : -1 < q0) (hq1 : -1 < q1) (hq2 : -1 < q2) (hq3 : -1 < q3)
    (ht0 : (1 + q0) * t0 = 1 - q0)
    (ht1 : (1 + q1) * t1 = 1 - q1)
    (ht2 : (1 + q2) * t2 = 1 - q2)
    (ht3 : (1 + q3) * t3 = 1 - q3)
    (hp0 : p0 + q0 * p1 = 1 - q0)
    (hp1 : p1 + q1 * p2 = 1 - q1)
    (hp2 : p2 + q2 * p3 = 1 - q2)
    (hp3 : p3 + q3 * p0 = 1 - q3)
    (hr0 : r0 = t0 - p1) (hr1 : r1 = t1 - p2)
    (hr2 : r2 = t2 - p3) (hr3 : r3 = t3 - p0) :
    4 * ((t0 - p0) + (t1 - p1) + (t2 - p2) + (t3 - p3)) =
        (1 - q0^2) * r0^2 + (1 - q1^2) * r1^2 +
          (1 - q2^2) * r2^2 + (1 - q3^2) * r3^2 ∧
      4 * ((q0 - q1)^2 + (q1 - q2)^2 +
          (q2 - q3)^2 + (q3 - q0)^2) =
        ((1 + q0) * (1 + q1) * (r0 + q1 * r1))^2 +
          ((1 + q1) * (1 + q2) * (r1 + q2 * r2))^2 +
          ((1 + q2) * (1 + q3) * (r2 + q3 * r3))^2 +
          ((1 + q3) * (1 + q0) * (r3 + q0 * r0))^2 := by
  have hd0 : p0 - p1 = (1 + q0) * r0 := by
    rw [hr0]
    linear_combination hp0 - ht0
  have hd1 : p1 - p2 = (1 + q1) * r1 := by
    rw [hr1]
    linear_combination hp1 - ht1
  have hd2 : p2 - p3 = (1 + q2) * r2 := by
    rw [hr2]
    linear_combination hp2 - ht2
  have hd3 : p3 - p0 = (1 + q3) * r3 := by
    rw [hr3]
    linear_combination hp3 - ht3
  have hdt0 : t0 - t1 = r0 + q1 * r1 := by
    rw [hr0, hr1]
    linear_combination hp1 - ht1
  have hdt1 : t1 - t2 = r1 + q2 * r2 := by
    rw [hr1, hr2]
    linear_combination hp2 - ht2
  have hdt2 : t2 - t3 = r2 + q3 * r3 := by
    rw [hr2, hr3]
    linear_combination hp3 - ht3
  have hdt3 : t3 - t0 = r3 + q0 * r0 := by
    rw [hr3, hr0]
    linear_combination hp0 - ht0
  have hterm0 : t0 * (p0 - p1)^2 = (1 - q0^2) * r0^2 := by
    calc
      t0 * (p0 - p1)^2 = t0 * ((1 + q0) * r0)^2 := by rw [hd0]
      _ = ((1 + q0) * t0) * (1 + q0) * r0^2 := by ring
      _ = (1 - q0) * (1 + q0) * r0^2 := by rw [ht0]
      _ = (1 - q0^2) * r0^2 := by ring
  have hterm1 : t1 * (p1 - p2)^2 = (1 - q1^2) * r1^2 := by
    calc
      t1 * (p1 - p2)^2 = t1 * ((1 + q1) * r1)^2 := by rw [hd1]
      _ = ((1 + q1) * t1) * (1 + q1) * r1^2 := by ring
      _ = (1 - q1) * (1 + q1) * r1^2 := by rw [ht1]
      _ = (1 - q1^2) * r1^2 := by ring
  have hterm2 : t2 * (p2 - p3)^2 = (1 - q2^2) * r2^2 := by
    calc
      t2 * (p2 - p3)^2 = t2 * ((1 + q2) * r2)^2 := by rw [hd2]
      _ = ((1 + q2) * t2) * (1 + q2) * r2^2 := by ring
      _ = (1 - q2) * (1 + q2) * r2^2 := by rw [ht2]
      _ = (1 - q2^2) * r2^2 := by ring
  have hterm3 : t3 * (p3 - p0)^2 = (1 - q3^2) * r3^2 := by
    calc
      t3 * (p3 - p0)^2 = t3 * ((1 + q3) * r3)^2 := by rw [hd3]
      _ = ((1 + q3) * t3) * (1 + q3) * r3^2 := by ring
      _ = (1 - q3) * (1 + q3) * r3^2 := by rw [ht3]
      _ = (1 - q3^2) * r3^2 := by ring
  have hid := four_cycle_identity q0 q1 q2 q3 t0 t1 t2 t3 p0 p1 p2 p3
    hq0 hq1 hq2 hq3 ht0 ht1 ht2 ht3 hp0 hp1 hp2 hp3
  have henergy :
      4 * ((t0 - p0) + (t1 - p1) + (t2 - p2) + (t3 - p3)) =
        (1 - q0^2) * r0^2 + (1 - q1^2) * r1^2 +
          (1 - q2^2) * r2^2 + (1 - q3^2) * r3^2 := by
    calc
      4 * ((t0 - p0) + (t1 - p1) + (t2 - p2) + (t3 - p3)) =
          t0 * (p0 - p1)^2 + t1 * (p1 - p2)^2 +
            t2 * (p2 - p3)^2 + t3 * (p3 - p0)^2 := by
              nlinarith [hid]
      _ = _ := by rw [hterm0, hterm1, hterm2, hterm3]
  have hrel0 : ((1 + q0) * (1 + q1)) * (t0 - t1) = 2 * (q1 - q0) := by
    calc
      ((1 + q0) * (1 + q1)) * (t0 - t1) =
          (1 + q1) * ((1 + q0) * t0) -
            (1 + q0) * ((1 + q1) * t1) := by ring
      _ = (1 + q1) * (1 - q0) - (1 + q0) * (1 - q1) := by rw [ht0, ht1]
      _ = 2 * (q1 - q0) := by ring
  have hrel1 : ((1 + q1) * (1 + q2)) * (t1 - t2) = 2 * (q2 - q1) := by
    calc
      ((1 + q1) * (1 + q2)) * (t1 - t2) =
          (1 + q2) * ((1 + q1) * t1) -
            (1 + q1) * ((1 + q2) * t2) := by ring
      _ = (1 + q2) * (1 - q1) - (1 + q1) * (1 - q2) := by rw [ht1, ht2]
      _ = 2 * (q2 - q1) := by ring
  have hrel2 : ((1 + q2) * (1 + q3)) * (t2 - t3) = 2 * (q3 - q2) := by
    calc
      ((1 + q2) * (1 + q3)) * (t2 - t3) =
          (1 + q3) * ((1 + q2) * t2) -
            (1 + q2) * ((1 + q3) * t3) := by ring
      _ = (1 + q3) * (1 - q2) - (1 + q2) * (1 - q3) := by rw [ht2, ht3]
      _ = 2 * (q3 - q2) := by ring
  have hrel3 : ((1 + q3) * (1 + q0)) * (t3 - t0) = 2 * (q0 - q3) := by
    calc
      ((1 + q3) * (1 + q0)) * (t3 - t0) =
          (1 + q0) * ((1 + q3) * t3) -
            (1 + q3) * ((1 + q0) * t0) := by ring
      _ = (1 + q0) * (1 - q3) - (1 + q3) * (1 - q0) := by rw [ht3, ht0]
      _ = 2 * (q0 - q3) := by ring
  have hs0 : 4 * (q0 - q1)^2 =
      ((1 + q0) * (1 + q1) * (r0 + q1 * r1))^2 := by
    calc
      4 * (q0 - q1)^2 = (2 * (q1 - q0))^2 := by ring
      _ = (((1 + q0) * (1 + q1)) * (t0 - t1))^2 := by rw [hrel0]
      _ = ((1 + q0) * (1 + q1) * (r0 + q1 * r1))^2 := by rw [hdt0]
  have hs1 : 4 * (q1 - q2)^2 =
      ((1 + q1) * (1 + q2) * (r1 + q2 * r2))^2 := by
    calc
      4 * (q1 - q2)^2 = (2 * (q2 - q1))^2 := by ring
      _ = (((1 + q1) * (1 + q2)) * (t1 - t2))^2 := by rw [hrel1]
      _ = ((1 + q1) * (1 + q2) * (r1 + q2 * r2))^2 := by rw [hdt1]
  have hs2 : 4 * (q2 - q3)^2 =
      ((1 + q2) * (1 + q3) * (r2 + q3 * r3))^2 := by
    calc
      4 * (q2 - q3)^2 = (2 * (q3 - q2))^2 := by ring
      _ = (((1 + q2) * (1 + q3)) * (t2 - t3))^2 := by rw [hrel2]
      _ = ((1 + q2) * (1 + q3) * (r2 + q3 * r3))^2 := by rw [hdt2]
  have hs3 : 4 * (q3 - q0)^2 =
      ((1 + q3) * (1 + q0) * (r3 + q0 * r0))^2 := by
    calc
      4 * (q3 - q0)^2 = (2 * (q0 - q3))^2 := by ring
      _ = (((1 + q3) * (1 + q0)) * (t3 - t0))^2 := by rw [hrel3]
      _ = ((1 + q3) * (1 + q0) * (r3 + q0 * r0))^2 := by rw [hdt3]
  constructor
  · exact henergy
  · calc
      4 * ((q0 - q1)^2 + (q1 - q2)^2 +
          (q2 - q3)^2 + (q3 - q0)^2) =
          4 * (q0 - q1)^2 + 4 * (q1 - q2)^2 +
            4 * (q2 - q3)^2 + 4 * (q3 - q0)^2 := by ring
      _ = _ := by rw [hs0, hs1, hs2, hs3]

end AlternatingChains
