import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import PeriodicCycleCore

/-!
# A finite-cycle uniform mode identity

The four- and six-site sharp lemmas are instances of one algebraic fact.  A
real cyclic mode satisfying the second-neighbour relation

`x (i - a) + x (i + a) = 2 c x i`

has response multiplier `1 + 2 q c + q^2`.  The theorem below isolates this
identity from the construction of trigonometric modes.  It is the finite
real form of the circulant Fourier calculation used to predict the sharp
coefficient for every period.
-/

namespace AlternatingChains

open scoped BigOperators

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem finite_cycle_uniform_mode_quadratic
    (a : G) (q c : ℝ) (x : G → ℝ)
    (hmode : ∀ i, x (i - a) + x (i + a) = 2 * c * x i) :
    (∑ i, (x i + q * x (i + a))^2) =
      (1 + 2 * q * c + q^2) * ∑ i, (x i)^2 := by
  classical
  have hshift : ∑ i, (x (i + a))^2 = ∑ i, (x i)^2 := by
    simpa using finite_cycle_sum_shift a (fun i ↦ (x i)^2)
  have hback : ∑ i, x i * x (i - a) = ∑ i, x i * x (i + a) := by
    have h := finite_cycle_sum_shift a (fun i ↦ x i * x (i - a))
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_comm] using h.symm
  have hcross : ∑ i, x i * x (i + a) = c * ∑ i, (x i)^2 := by
    have hsum :
        ∑ i, x i * (x (i - a) + x (i + a)) =
          ∑ i, x i * (2 * c * x i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hmode i]
    have hsum' :
        (∑ i, x i * x (i - a)) + ∑ i, x i * x (i + a) =
          ∑ i, x i * (2 * c * x i) := by
      calc
        (∑ i, x i * x (i - a)) + ∑ i, x i * x (i + a) =
            ∑ i, x i * (x (i - a) + x (i + a)) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = ∑ i, x i * (2 * c * x i) := hsum
    have hleft :
        (∑ i, x i * x (i - a)) + ∑ i, x i * x (i + a) =
          2 * ∑ i, x i * x (i + a) := by rw [hback]; ring
    have hright : ∑ i, x i * (2 * c * x i) =
        2 * c * ∑ i, (x i)^2 := by
      calc
        ∑ i, x i * (2 * c * x i) =
            ∑ i, (2 * c) * (x i)^2 := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = 2 * c * ∑ i, (x i)^2 := by rw [Finset.mul_sum]
    rw [hleft, hright] at hsum'
    nlinarith
  calc
    ∑ i, (x i + q * x (i + a))^2 =
        ∑ i, ((x i)^2 + 2 * q * (x i * x (i + a)) +
          q^2 * (x (i + a))^2) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
    _ = ∑ i, (x i)^2 + 2 * q * ∑ i, x i * x (i + a) +
          q^2 * ∑ i, (x (i + a))^2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = (1 + 2 * q * c + q^2) * ∑ i, (x i)^2 := by
      rw [hcross, hshift]
      ring

theorem finite_cycle_uniform_mode_linearized_exact
    (a : G) (q c t : ℝ) (x y : G → ℝ)
    (ht : (1 + q) * t = 1 - q)
    (hmode : ∀ i, x (i - a) + x (i + a) = 2 * c * x i)
    (hresponse : ∀ i, 2 * y i = (1 + q) * (x i + q * x (i + a))) :
    4 * (1 - q) * ∑ i, (y i)^2 =
      t * (1 + q)^3 * (1 + 2 * q * c + q^2) * ∑ i, (x i)^2 := by
  have hquad := finite_cycle_uniform_mode_quadratic a q c x hmode
  have hy : 4 * ∑ i, (y i)^2 =
      (1 + q)^2 * ∑ i, (x i + q * x (i + a))^2 := by
    calc
      4 * ∑ i, (y i)^2 = ∑ i, 4 * (y i)^2 := by
        rw [Finset.mul_sum]
      _ = ∑ i, (2 * y i)^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ i, ((1 + q) * (x i + q * x (i + a)))^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hresponse i]
      _ = (1 + q)^2 * ∑ i, (x i + q * x (i + a))^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  calc
    4 * (1 - q) * ∑ i, (y i)^2 =
        (1 - q) * (4 * ∑ i, (y i)^2) := by ring
    _ = (1 - q) * (1 + q)^2 *
          ∑ i, (x i + q * x (i + a))^2 := by
            rw [hy]
            ring
    _ = (1 - q) * (1 + q)^2 *
          ((1 + 2 * q * c + q^2) * ∑ i, (x i)^2) := by rw [hquad]
    _ = t * (1 + q)^3 * (1 + 2 * q * c + q^2) *
          ∑ i, (x i)^2 := by
      rw [← ht]
      ring

end AlternatingChains
