import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp uniform six-cycle response

For a uniform response operator on a six-cycle, the zero-sum subspace has
largest nontrivial Fourier multiplier `1 + q + q^2`.  The proof below avoids
complex numbers.  It uses an explicit real sum-of-squares identity for the
zero-mean six-cycle quadratic form.
-/

namespace AlternatingChains

set_option maxHeartbeats 5000000

theorem six_cycle_uniform_response_sharp
    (q x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : ℝ)
    (hq : 0 ≤ q)
    (hsum : x0 + x1 + x2 + x3 + x4 + x5 = 0)
    (h0 : 2 * y0 = (1 + q) * (x0 + q * x1))
    (h1 : 2 * y1 = (1 + q) * (x1 + q * x2))
    (h2 : 2 * y2 = (1 + q) * (x2 + q * x3))
    (h3 : 2 * y3 = (1 + q) * (x3 + q * x4))
    (h4 : 2 * y4 = (1 + q) * (x4 + q * x5))
    (h5 : 2 * y5 = (1 + q) * (x5 + q * x0)) :
    4 * (y0^2 + y1^2 + y2^2 + y3^2 + y4^2 + y5^2) ≤
      (1 + q)^2 * (1 + q + q^2) *
        (x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2) := by
  have hquad :
      (x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2) -
          2 * (x0 * x1 + x1 * x2 + x2 * x3 +
            x3 * x4 + x4 * x5 + x5 * x0) =
        (2 * x0 - x1 - x2 + 2 * x3 - x4 - x5)^2 / 6 +
          (x1 - x2 + x4 - x5)^2 / 2 +
          (x0 - x1 + x2 - x3 + x4 - x5)^2 / 2 -
          (x0 + x1 + x2 + x3 + x4 + x5)^2 / 6 := by
    ring
  have hzero : (x0 + x1 + x2 + x3 + x4 + x5)^2 = 0 := by
    rw [hsum]
    norm_num
  have hD :
      0 ≤ (x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2) -
        2 * (x0 * x1 + x1 * x2 + x2 * x3 +
          x3 * x4 + x4 * x5 + x5 * x0) := by
    rw [hquad, hzero]
    nlinarith [sq_nonneg (2 * x0 - x1 - x2 + 2 * x3 - x4 - x5),
      sq_nonneg (x1 - x2 + x4 - x5),
      sq_nonneg (x0 - x1 + x2 - x3 + x4 - x5)]
  have hspec :
      (x0 + q * x1)^2 + (x1 + q * x2)^2 +
          (x2 + q * x3)^2 + (x3 + q * x4)^2 +
          (x4 + q * x5)^2 + (x5 + q * x0)^2 ≤
        (1 + q + q^2) *
          (x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2) := by
    have hrel :
        (1 + q + q^2) *
            (x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2) -
          ((x0 + q * x1)^2 + (x1 + q * x2)^2 +
            (x2 + q * x3)^2 + (x3 + q * x4)^2 +
            (x4 + q * x5)^2 + (x5 + q * x0)^2) =
          q * ((x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2) -
            2 * (x0 * x1 + x1 * x2 + x2 * x3 +
              x3 * x4 + x4 * x5 + x5 * x0)) := by
      ring
    have hnon : 0 ≤ q * ((x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2) -
        2 * (x0 * x1 + x1 * x2 + x2 * x3 +
          x3 * x4 + x4 * x5 + x5 * x0)) :=
      mul_nonneg hq hD
    nlinarith [hrel, hnon]
  have hy :
      4 * (y0^2 + y1^2 + y2^2 + y3^2 + y4^2 + y5^2) =
        (1 + q)^2 *
          ((x0 + q * x1)^2 + (x1 + q * x2)^2 +
            (x2 + q * x3)^2 + (x3 + q * x4)^2 +
            (x4 + q * x5)^2 + (x5 + q * x0)^2) := by
    calc
      4 * (y0^2 + y1^2 + y2^2 + y3^2 + y4^2 + y5^2) =
          (2 * y0)^2 + (2 * y1)^2 + (2 * y2)^2 +
            (2 * y3)^2 + (2 * y4)^2 + (2 * y5)^2 := by ring
      _ = ((1 + q) * (x0 + q * x1))^2 +
          ((1 + q) * (x1 + q * x2))^2 +
          ((1 + q) * (x2 + q * x3))^2 +
          ((1 + q) * (x3 + q * x4))^2 +
          ((1 + q) * (x4 + q * x5))^2 +
          ((1 + q) * (x5 + q * x0))^2 := by
            rw [h0, h1, h2, h3, h4, h5]
      _ = _ := by ring
  calc
    4 * (y0^2 + y1^2 + y2^2 + y3^2 + y4^2 + y5^2) =
        (1 + q)^2 *
          ((x0 + q * x1)^2 + (x1 + q * x2)^2 +
            (x2 + q * x3)^2 + (x3 + q * x4)^2 +
            (x4 + q * x5)^2 + (x5 + q * x0)^2) := hy
    _ ≤ (1 + q)^2 * ((1 + q + q^2) *
          (x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2)) := by
      exact mul_le_mul_of_nonneg_left hspec (sq_nonneg _)
    _ = (1 + q)^2 * (1 + q + q^2) *
          (x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2) := by ring

theorem six_cycle_uniform_linearized_rigidity
    (q t x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : ℝ)
    (hq : 0 ≤ q) (hqt : q < 1)
    (ht : (1 + q) * t = 1 - q)
    (hsum : x0 + x1 + x2 + x3 + x4 + x5 = 0)
    (h0 : 2 * y0 = (1 + q) * (x0 + q * x1))
    (h1 : 2 * y1 = (1 + q) * (x1 + q * x2))
    (h2 : 2 * y2 = (1 + q) * (x2 + q * x3))
    (h3 : 2 * y3 = (1 + q) * (x3 + q * x4))
    (h4 : 2 * y4 = (1 + q) * (x4 + q * x5))
    (h5 : 2 * y5 = (1 + q) * (x5 + q * x0)) :
    4 * (1 - q) * (y0^2 + y1^2 + y2^2 + y3^2 + y4^2 + y5^2) ≤
      t * (1 + q)^3 * (1 + q + q^2) *
        (x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2) := by
  have hsharp := six_cycle_uniform_response_sharp q x0 x1 x2 x3 x4 x5
    y0 y1 y2 y3 y4 y5 hq hsum h0 h1 h2 h3 h4 h5
  have hnon : 0 ≤ 1 - q := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsharp hnon
  calc
    4 * (1 - q) * (y0^2 + y1^2 + y2^2 + y3^2 + y4^2 + y5^2) =
        (1 - q) * (4 * (y0^2 + y1^2 + y2^2 + y3^2 + y4^2 + y5^2)) := by ring
    _ ≤ (1 - q) * ((1 + q)^2 * (1 + q + q^2) *
        (x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2)) := by
      simpa [mul_assoc] using hmul
    _ = t * (1 + q)^3 * (1 + q + q^2) *
        (x0^2 + x1^2 + x2^2 + x3^2 + x4^2 + x5^2) := by
      rw [← ht]
      ring

theorem six_cycle_uniform_mode_attains_sharp
    (q : ℝ) :
    4 * (((1 + q) * (2 + q) / 2)^2 +
      ((1 + q) * (1 - q) / 2)^2 +
      ((1 + q) * (-1 - 2 * q) / 2)^2 +
      ((1 + q) * (-2 - q) / 2)^2 +
      ((1 + q) * (-1 + q) / 2)^2 +
      ((1 + q) * (1 + 2 * q) / 2)^2) =
      (1 + q)^2 * (1 + q + q^2) *
        (2^2 + 1^2 + (-1)^2 + (-2)^2 + (-1)^2 + 1^2) := by
  ring

end AlternatingChains
