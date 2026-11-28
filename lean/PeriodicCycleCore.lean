import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic cycle identities

The index set is any finite additive group and `a` is the cyclic step.  The
same statements therefore apply to `ZMod n` for every positive period.  The
proofs use only reindexing by the translation equivalence `Equiv.addRight a`.
-/

namespace AlternatingChains

set_option maxHeartbeats 10000000

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem finite_cycle_sum_shift (a : G) (f : G → ℝ) :
    (∑ i, f (i + a)) = ∑ i, f i := by
  simpa using
    (Fintype.sum_equiv (Equiv.addRight a) (fun i ↦ f (i + a)) f (fun i ↦ rfl))

theorem finite_cycle_identity
    (a : G) (q t p : G → ℝ)
    (hq : ∀ i, -1 < q i)
    (ht : ∀ i, (1 + q i) * t i = 1 - q i)
    (hp : ∀ i, p i + q i * p (i + a) = 1 - q i) :
    4 * (∑ i, (t i - p i)) =
      ∑ i, t i * (p i - p (i + a))^2 := by
  classical
  have hpair : ∀ i, p i + p (i + a) =
      t i * (2 - (p i - p (i + a))) := by
    intro i
    have hfactor : (1 + q i) *
        (p i + p (i + a) - t i * (2 - (p i - p (i + a)))) = 0 := by
      calc
        (1 + q i) *
            (p i + p (i + a) - t i * (2 - (p i - p (i + a)))) =
            (1 + q i) * (1 + t i) *
                (p i + q i * p (i + a) - (1 - q i)) -
              (1 + q i) * (1 + p (i + a)) *
                ((1 + q i) * t i - (1 - q i)) := by ring
        _ = 0 := by rw [hp i, ht i]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (by linarith [hq i]))
  have hpair_sum :
      ∑ i, (p i + p (i + a)) =
        ∑ i, t i * (2 - (p i - p (i + a))) := by
    exact Finset.sum_congr rfl (fun i _ ↦ hpair i)
  have hsum :
      2 * (∑ i, (t i - p i)) =
        ∑ i, t i * (p i - p (i + a)) := by
    calc
      2 * (∑ i, (t i - p i)) =
          2 * (∑ i, t i) -
            ((∑ i, p i) + ∑ i, p (i + a)) := by
              simp only [Finset.sum_sub_distrib]
              rw [finite_cycle_sum_shift a p]
              ring
      _ = 2 * (∑ i, t i) - ∑ i, (p i + p (i + a)) := by
            simp only [Finset.sum_add_distrib]
      _ = 2 * (∑ i, t i) -
            ∑ i, t i * (2 - (p i - p (i + a))) := by rw [hpair_sum]
      _ = ∑ i, t i * (p i - p (i + a)) := by
        have hexpand :
            ∑ i, t i * (2 - (p i - p (i + a))) =
              2 * (∑ i, t i) - ∑ i, t i * (p i - p (i + a)) := by
          calc
            ∑ i, t i * (2 - (p i - p (i + a))) =
                ∑ i, (2 * t i - t i * (p i - p (i + a))) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
            _ = (∑ i, 2 * t i) - ∑ i, t i * (p i - p (i + a)) := by
                  rw [Finset.sum_sub_distrib]
            _ = 2 * (∑ i, t i) - ∑ i, t i * (p i - p (i + a)) := by
                  rw [Finset.mul_sum]
        rw [hexpand]
        ring
  have htel :
      ∑ i, t i * (p i - p (i + a)) *
          (2 - (p i - p (i + a))) = 0 := by
    calc
      ∑ i, t i * (p i - p (i + a)) *
          (2 - (p i - p (i + a))) =
          ∑ i, (p i^2 - p (i + a)^2) := by
            apply Finset.sum_congr rfl
            intro i hi
            calc
              t i * (p i - p (i + a)) *
                  (2 - (p i - p (i + a))) =
                  (p i - p (i + a)) *
                    (t i * (2 - (p i - p (i + a)))) := by ring
              _ = (p i - p (i + a)) * (p i + p (i + a)) := by
                rw [← hpair i]
              _ = p i^2 - p (i + a)^2 := by ring
      _ = 0 := by
        simp only [Finset.sum_sub_distrib]
        rw [finite_cycle_sum_shift a (fun i ↦ p i^2)]
        ring
  have hsquare :
      2 * (∑ i, t i * (p i - p (i + a))) =
        ∑ i, t i * (p i - p (i + a))^2 := by
    calc
      2 * (∑ i, t i * (p i - p (i + a))) =
          ∑ i, (t i * (p i - p (i + a)) *
              (2 - (p i - p (i + a))) +
            t i * (p i - p (i + a))^2) := by
              calc
                2 * (∑ i, t i * (p i - p (i + a))) =
                    ∑ i, 2 * (t i * (p i - p (i + a))) := by
                      rw [Finset.mul_sum]
                _ = ∑ i, (t i * (p i - p (i + a)) *
                    (2 - (p i - p (i + a))) +
                  t i * (p i - p (i + a))^2) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    ring
      _ = (∑ i, t i * (p i - p (i + a)) *
            (2 - (p i - p (i + a)))) +
          ∑ i, t i * (p i - p (i + a))^2 := by
            rw [Finset.sum_add_distrib]
      _ = ∑ i, t i * (p i - p (i + a))^2 := by rw [htel]; ring
  linear_combination 2 * hsum + hsquare

theorem finite_cycle_response_operator_bound
    (a : G) (rho : ℝ) (q r : G → ℝ)
    (hrho : 0 ≤ rho)
    (hq : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i ≤ rho) :
    ∑ i, (r i + q (i + a) * r (i + a))^2 ≤
      (1 + rho)^2 * ∑ i, (r i)^2 := by
  classical
  have hcross : ∀ i,
      2 * q (i + a) * r i * r (i + a) ≤
        rho * (r i^2 + r (i + a)^2) := by
    intro i
    have hs : 0 ≤ q (i + a) * (r i - r (i + a))^2 :=
      mul_nonneg (hq (i + a)) (sq_nonneg _)
    have hsum : 0 ≤ r i^2 + r (i + a)^2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hp : 0 ≤ (rho - q (i + a)) *
        (r i^2 + r (i + a)^2) :=
      mul_nonneg (sub_nonneg.mpr (hqr (i + a))) hsum
    nlinarith
  have hq_sq : ∀ i, q (i + a)^2 ≤ rho^2 := by
    intro i
    have hp := mul_nonneg (sub_nonneg.mpr (hqr (i + a)))
      (by linarith [hrho, hq (i + a)] : 0 ≤ rho + q (i + a))
    nlinarith
  have hcross_sum :
      ∑ i, 2 * q (i + a) * r i * r (i + a) ≤
        ∑ i, rho * (r i^2 + r (i + a)^2) := by
    exact Finset.sum_le_sum (fun i hi ↦ hcross i)
  have hq_sum :
      ∑ i, q (i + a)^2 * r (i + a)^2 ≤
        ∑ i, rho^2 * r (i + a)^2 := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (hq_sq i) (sq_nonneg _)
  have hshift : ∑ i, r (i + a)^2 = ∑ i, r i^2 := by
    simpa using finite_cycle_sum_shift a (fun i ↦ r i^2)
  have hcross_sum' :
      ∑ i, 2 * q (i + a) * r i * r (i + a) ≤
        2 * rho * ∑ i, r i^2 := by
    calc
      ∑ i, 2 * q (i + a) * r i * r (i + a) ≤
          ∑ i, rho * (r i^2 + r (i + a)^2) := hcross_sum
      _ = 2 * rho * ∑ i, r i^2 := by
        calc
          ∑ i, rho * (r i^2 + r (i + a)^2) =
              ∑ i, (rho * r i^2 + rho * r (i + a)^2) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
          _ = rho * ∑ i, r i^2 + rho * ∑ i, r (i + a)^2 := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ = 2 * rho * ∑ i, r i^2 := by rw [hshift]; ring
  have hq_sum' :
      ∑ i, q (i + a)^2 * r (i + a)^2 ≤
        rho^2 * ∑ i, r i^2 := by
    calc
      ∑ i, q (i + a)^2 * r (i + a)^2 ≤
          ∑ i, rho^2 * r (i + a)^2 := hq_sum
      _ = rho^2 * ∑ i, r (i + a)^2 := by
            rw [Finset.mul_sum]
      _ = rho^2 * ∑ i, r i^2 := by rw [hshift]
  calc
    ∑ i, (r i + q (i + a) * r (i + a))^2 =
        ∑ i, (r i^2 + 2 * q (i + a) * r i * r (i + a) +
          q (i + a)^2 * r (i + a)^2) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
    _ ≤ (∑ i, r i^2) +
        2 * rho * ∑ i, r i^2 + rho^2 * ∑ i, r i^2 := by
          have hfirst :
              (∑ i, r i^2) +
                  ∑ i, 2 * q (i + a) * r i * r (i + a) ≤
                (∑ i, r i^2) + 2 * rho * ∑ i, r i^2 :=
            by simpa [add_assoc] using
              (add_le_add_left hcross_sum' (∑ i, r i^2))
          have hsecond := add_le_add hfirst hq_sum'
          simpa [Finset.sum_add_distrib, add_assoc] using hsecond
    _ = (1 + rho)^2 * ∑ i, r i^2 := by
      ring

end AlternatingChains
