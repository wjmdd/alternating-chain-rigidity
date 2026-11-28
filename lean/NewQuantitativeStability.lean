import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quantitative rigidity estimate for the alternating exponential chain

The repository already contains the qualitative identity

  `∑ (tᵢ - pᵢ) = (1/4) ∑ tᵢ (pᵢ - pᵢ₊₁)^2`.

This file proves that identity for a four-cycle and derives a new coercive
bound from it.  The bound controls the energy excess by the squared discrete
variation of the exponential gap factors `qᵢ`.
-/

namespace AlternatingChains

set_option maxHeartbeats 10000000

theorem four_cycle_identity
    (q0 q1 q2 q3 t0 t1 t2 t3 p0 p1 p2 p3 : ℝ)
    (hq0 : -1 < q0) (hq1 : -1 < q1) (hq2 : -1 < q2) (hq3 : -1 < q3)
    (ht0 : (1 + q0) * t0 = 1 - q0)
    (ht1 : (1 + q1) * t1 = 1 - q1)
    (ht2 : (1 + q2) * t2 = 1 - q2)
    (ht3 : (1 + q3) * t3 = 1 - q3)
    (hp0 : p0 + q0 * p1 = 1 - q0)
    (hp1 : p1 + q1 * p2 = 1 - q1)
    (hp2 : p2 + q2 * p3 = 1 - q2)
    (hp3 : p3 + q3 * p0 = 1 - q3) :
    (t0 - p0) + (t1 - p1) + (t2 - p2) + (t3 - p3) =
      (t0 * (p0 - p1)^2 + t1 * (p1 - p2)^2 +
        t2 * (p2 - p3)^2 + t3 * (p3 - p0)^2) / 4 := by
  have e0 : p0 + q0 * p1 - (1 - q0) = 0 := by linarith
  have e1 : p1 + q1 * p2 - (1 - q1) = 0 := by linarith
  have e2 : p2 + q2 * p3 - (1 - q2) = 0 := by linarith
  have e3 : p3 + q3 * p0 - (1 - q3) = 0 := by linarith
  have f0 : (1 + q0) * t0 - (1 - q0) = 0 := by linarith
  have f1 : (1 + q1) * t1 - (1 - q1) = 0 := by linarith
  have f2 : (1 + q2) * t2 - (1 - q2) = 0 := by linarith
  have f3 : (1 + q3) * t3 - (1 - q3) = 0 := by linarith
  have hpair0 : p0 + p1 = t0 * (2 - (p0 - p1)) := by
    have hfactor : (1 + q0) * (p0 + p1 - t0 * (2 - (p0 - p1))) = 0 := by
      calc
        (1 + q0) * (p0 + p1 - t0 * (2 - (p0 - p1))) =
            (1 + q0) * (1 + t0) *
                (p0 + q0 * p1 - (1 - q0)) -
              (1 + q0) * (1 + p1) *
                ((1 + q0) * t0 - (1 - q0)) := by ring
        _ = 0 := by rw [e0, f0]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (by linarith))
  have hpair1 : p1 + p2 = t1 * (2 - (p1 - p2)) := by
    have hfactor : (1 + q1) * (p1 + p2 - t1 * (2 - (p1 - p2))) = 0 := by
      calc
        (1 + q1) * (p1 + p2 - t1 * (2 - (p1 - p2))) =
            (1 + q1) * (1 + t1) *
                (p1 + q1 * p2 - (1 - q1)) -
              (1 + q1) * (1 + p2) *
                ((1 + q1) * t1 - (1 - q1)) := by ring
        _ = 0 := by rw [e1, f1]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (by linarith))
  have hpair2 : p2 + p3 = t2 * (2 - (p2 - p3)) := by
    have hfactor : (1 + q2) * (p2 + p3 - t2 * (2 - (p2 - p3))) = 0 := by
      calc
        (1 + q2) * (p2 + p3 - t2 * (2 - (p2 - p3))) =
            (1 + q2) * (1 + t2) *
                (p2 + q2 * p3 - (1 - q2)) -
              (1 + q2) * (1 + p3) *
                ((1 + q2) * t2 - (1 - q2)) := by ring
        _ = 0 := by rw [e2, f2]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (by linarith))
  have hpair3 : p3 + p0 = t3 * (2 - (p3 - p0)) := by
    have hfactor : (1 + q3) * (p3 + p0 - t3 * (2 - (p3 - p0))) = 0 := by
      calc
        (1 + q3) * (p3 + p0 - t3 * (2 - (p3 - p0))) =
            (1 + q3) * (1 + t3) *
                (p3 + q3 * p0 - (1 - q3)) -
              (1 + q3) * (1 + p0) *
                ((1 + q3) * t3 - (1 - q3)) := by ring
        _ = 0 := by rw [e3, f3]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (by linarith))
  have hpair_sum :
      (p0 + p1) + (p1 + p2) + (p2 + p3) + (p3 + p0) =
        t0 * (2 - (p0 - p1)) + t1 * (2 - (p1 - p2)) +
          t2 * (2 - (p2 - p3)) + t3 * (2 - (p3 - p0)) := by
    linear_combination hpair0 + hpair1 + hpair2 + hpair3
  have hsum :
      2 * ((t0 - p0) + (t1 - p1) + (t2 - p2) + (t3 - p3)) =
        t0 * (p0 - p1) + t1 * (p1 - p2) +
          t2 * (p2 - p3) + t3 * (p3 - p0) := by
    calc
      2 * ((t0 - p0) + (t1 - p1) + (t2 - p2) + (t3 - p3)) =
          2 * (t0 + t1 + t2 + t3) -
            ((p0 + p1) + (p1 + p2) + (p2 + p3) + (p3 + p0)) := by ring
      _ = 2 * (t0 + t1 + t2 + t3) -
            (t0 * (2 - (p0 - p1)) + t1 * (2 - (p1 - p2)) +
              t2 * (2 - (p2 - p3)) + t3 * (2 - (p3 - p0))) := by
            rw [hpair_sum]
      _ = t0 * (p0 - p1) + t1 * (p1 - p2) +
            t2 * (p2 - p3) + t3 * (p3 - p0) := by ring
  have htel0 : p0^2 - p1^2 = t0 * (p0 - p1) * (2 - (p0 - p1)) := by
    calc
      p0^2 - p1^2 = (p0 - p1) * (p0 + p1) := by ring
      _ = (p0 - p1) * (t0 * (2 - (p0 - p1))) := by rw [hpair0]
      _ = t0 * (p0 - p1) * (2 - (p0 - p1)) := by ring
  have htel1 : p1^2 - p2^2 = t1 * (p1 - p2) * (2 - (p1 - p2)) := by
    calc
      p1^2 - p2^2 = (p1 - p2) * (p1 + p2) := by ring
      _ = (p1 - p2) * (t1 * (2 - (p1 - p2))) := by rw [hpair1]
      _ = t1 * (p1 - p2) * (2 - (p1 - p2)) := by ring
  have htel2 : p2^2 - p3^2 = t2 * (p2 - p3) * (2 - (p2 - p3)) := by
    calc
      p2^2 - p3^2 = (p2 - p3) * (p2 + p3) := by ring
      _ = (p2 - p3) * (t2 * (2 - (p2 - p3))) := by rw [hpair2]
      _ = t2 * (p2 - p3) * (2 - (p2 - p3)) := by ring
  have htel3 : p3^2 - p0^2 = t3 * (p3 - p0) * (2 - (p3 - p0)) := by
    calc
      p3^2 - p0^2 = (p3 - p0) * (p3 + p0) := by ring
      _ = (p3 - p0) * (t3 * (2 - (p3 - p0))) := by rw [hpair3]
      _ = t3 * (p3 - p0) * (2 - (p3 - p0)) := by ring
  have htel :
      t0 * (p0 - p1) * (2 - (p0 - p1)) +
        t1 * (p1 - p2) * (2 - (p1 - p2)) +
        t2 * (p2 - p3) * (2 - (p2 - p3)) +
        t3 * (p3 - p0) * (2 - (p3 - p0)) = 0 := by
    calc
      _ = (p0^2 - p1^2) + (p1^2 - p2^2) +
            (p2^2 - p3^2) + (p3^2 - p0^2) := by rw [← htel0, ← htel1, ← htel2, ← htel3]
      _ = 0 := by ring
  have hsquare :
      2 * (t0 * (p0 - p1) + t1 * (p1 - p2) +
        t2 * (p2 - p3) + t3 * (p3 - p0)) =
          t0 * (p0 - p1)^2 + t1 * (p1 - p2)^2 +
            t2 * (p2 - p3)^2 + t3 * (p3 - p0)^2 := by
    calc
      2 * (t0 * (p0 - p1) + t1 * (p1 - p2) +
        t2 * (p2 - p3) + t3 * (p3 - p0)) =
          (t0 * (p0 - p1) * (2 - (p0 - p1)) +
            t1 * (p1 - p2) * (2 - (p1 - p2)) +
            t2 * (p2 - p3) * (2 - (p2 - p3)) +
            t3 * (p3 - p0) * (2 - (p3 - p0))) +
            (t0 * (p0 - p1)^2 + t1 * (p1 - p2)^2 +
              t2 * (p2 - p3)^2 + t3 * (p3 - p0)^2) := by ring
      _ = _ := by rw [htel]; ring
  linear_combination (1 / 2 : ℝ) * hsum + (1 / 4 : ℝ) * hsquare

end AlternatingChains

namespace AlternatingChains

set_option maxHeartbeats 10000000

/-!
The next theorem is the new quantitative property.  The four `qᵢ` are the
exponential gap factors, while the `pᵢ` are the cyclic alternating resolvent
values.  The conclusion is written without division.  Since the multiplier
on the energy excess is positive, it is equivalent to

  `energy excess ≥ (1 - ρ) / (2 (1 + ρ)^5 (1 + ρ^2)) * ∑ (qᵢ-qᵢ₊₁)^2`.
-/

theorem four_cycle_quantitative_rigidity
    (rho q0 q1 q2 q3 t0 t1 t2 t3 p0 p1 p2 p3 : ℝ)
    (hrho : rho < 1)
    (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (hq0r : q0 ≤ rho) (hq1r : q1 ≤ rho) (hq2r : q2 ≤ rho) (hq3r : q3 ≤ rho)
    (ht0 : (1 + q0) * t0 = 1 - q0)
    (ht1 : (1 + q1) * t1 = 1 - q1)
    (ht2 : (1 + q2) * t2 = 1 - q2)
    (ht3 : (1 + q3) * t3 = 1 - q3)
    (hp0 : p0 + q0 * p1 = 1 - q0)
    (hp1 : p1 + q1 * p2 = 1 - q1)
    (hp2 : p2 + q2 * p3 = 1 - q2)
    (hp3 : p3 + q3 * p0 = 1 - q3) :
    (1 - rho) * ((q0 - q1)^2 + (q1 - q2)^2 +
        (q2 - q3)^2 + (q3 - q0)^2) ≤
      2 * (1 + rho) * ((1 + rho)^2)^2 * (1 + rho^2) *
        ((t0 - p0) + (t1 - p1) + (t2 - p2) + (t3 - p3)) := by
  have hq0m : -1 < q0 := by linarith
  have hq1m : -1 < q1 := by linarith
  have hq2m : -1 < q2 := by linarith
  have hq3m : -1 < q3 := by linarith
  have hrho0 : 0 ≤ rho := by linarith [hq0, hq0r]
  have hid := four_cycle_identity q0 q1 q2 q3 t0 t1 t2 t3 p0 p1 p2 p3
    hq0m hq1m hq2m hq3m ht0 ht1 ht2 ht3 hp0 hp1 hp2 hp3
  let r0 : ℝ := t0 - p1
  let r1 : ℝ := t1 - p2
  let r2 : ℝ := t2 - p3
  let r3 : ℝ := t3 - p0
  have hr0 : p0 - p1 = (1 + q0) * r0 := by
    dsimp [r0]
    linear_combination hp0 - ht0
  have hr1 : p1 - p2 = (1 + q1) * r1 := by
    dsimp [r1]
    linear_combination hp1 - ht1
  have hr2 : p2 - p3 = (1 + q2) * r2 := by
    dsimp [r2]
    linear_combination hp2 - ht2
  have hr3 : p3 - p0 = (1 + q3) * r3 := by
    dsimp [r3]
    linear_combination hp3 - ht3
  have hdt0 : t0 - t1 = r0 + q1 * r1 := by
    dsimp [r0, r1]
    linear_combination hp1 - ht1
  have hdt1 : t1 - t2 = r1 + q2 * r2 := by
    dsimp [r1, r2]
    linear_combination hp2 - ht2
  have hdt2 : t2 - t3 = r2 + q3 * r3 := by
    dsimp [r2, r3]
    linear_combination hp3 - ht3
  have hdt3 : t3 - t0 = r3 + q0 * r0 := by
    dsimp [r3, r0]
    linear_combination hp0 - ht0
  have hq_sq_le : ∀ q : ℝ, 0 ≤ q → q ≤ rho → q^2 ≤ rho^2 := by
    intro q hq hqr
    have hprod : 0 ≤ (rho - q) * (rho + q) := by
      exact mul_nonneg (sub_nonneg.mpr hqr) (by linarith)
    nlinarith
  have hdt0b : (t0 - t1)^2 ≤ 2 * r0^2 + 2 * rho^2 * r1^2 := by
    have hq : q1^2 ≤ rho^2 := hq_sq_le q1 hq1 hq1r
    have hsq := sq_nonneg (r0 - q1 * r1)
    have hprod : 0 ≤ 2 * (rho^2 - q1^2) * r1^2 := by
      exact mul_nonneg (mul_nonneg (by norm_num) (by nlinarith)) (sq_nonneg r1)
    rw [hdt0]
    nlinarith
  have hdt1b : (t1 - t2)^2 ≤ 2 * r1^2 + 2 * rho^2 * r2^2 := by
    have hq : q2^2 ≤ rho^2 := hq_sq_le q2 hq2 hq2r
    have hsq := sq_nonneg (r1 - q2 * r2)
    have hprod : 0 ≤ 2 * (rho^2 - q2^2) * r2^2 := by
      exact mul_nonneg (mul_nonneg (by norm_num) (by nlinarith)) (sq_nonneg r2)
    rw [hdt1]
    nlinarith
  have hdt2b : (t2 - t3)^2 ≤ 2 * r2^2 + 2 * rho^2 * r3^2 := by
    have hq : q3^2 ≤ rho^2 := hq_sq_le q3 hq3 hq3r
    have hsq := sq_nonneg (r2 - q3 * r3)
    have hprod : 0 ≤ 2 * (rho^2 - q3^2) * r3^2 := by
      exact mul_nonneg (mul_nonneg (by norm_num) (by nlinarith)) (sq_nonneg r3)
    rw [hdt2]
    nlinarith
  have hdt3b : (t3 - t0)^2 ≤ 2 * r3^2 + 2 * rho^2 * r0^2 := by
    have hq : q0^2 ≤ rho^2 := hq_sq_le q0 hq0 hq0r
    have hsq := sq_nonneg (r3 - q0 * r0)
    have hprod : 0 ≤ 2 * (rho^2 - q0^2) * r0^2 := by
      exact mul_nonneg (mul_nonneg (by norm_num) (by nlinarith)) (sq_nonneg r0)
    rw [hdt3]
    nlinarith
  have hdt_sum :
      (t0 - t1)^2 + (t1 - t2)^2 + (t2 - t3)^2 + (t3 - t0)^2 ≤
        2 * (1 + rho^2) * (r0^2 + r1^2 + r2^2 + r3^2) := by
    nlinarith [hdt0b, hdt1b, hdt2b, hdt3b]
  have hd_term : ∀ (q r d : ℝ), 0 ≤ q → d = (1 + q) * r → r^2 ≤ d^2 := by
    intro q r d hq hd
    rw [hd]
    have hfac : 1 ≤ (1 + q)^2 := by nlinarith
    have hprod : 0 ≤ ((1 + q)^2 - 1) * r^2 :=
      mul_nonneg (by nlinarith) (sq_nonneg r)
    nlinarith
  have hrd0 := hd_term q0 r0 (p0 - p1) hq0 hr0
  have hrd1 := hd_term q1 r1 (p1 - p2) hq1 hr1
  have hrd2 := hd_term q2 r2 (p2 - p3) hq2 hr2
  have hrd3 := hd_term q3 r3 (p3 - p0) hq3 hr3
  have hrd_sum : r0^2 + r1^2 + r2^2 + r3^2 ≤
      (p0 - p1)^2 + (p1 - p2)^2 + (p2 - p3)^2 + (p3 - p0)^2 := by
    linarith only [hrd0, hrd1, hrd2, hrd3]
  have hdiff_term : ∀ (qa qb ta tb : ℝ), 0 ≤ qa → qa ≤ rho →
      0 ≤ qb → qb ≤ rho → (1 + qa) * ta = 1 - qa →
      (1 + qb) * tb = 1 - qb →
      (2 * (qb - qa))^2 ≤ ((1 + rho)^2)^2 * (ta - tb)^2 := by
    intro qa qb ta tb hqa hqar hqb hqbr hta htb
    have hrel : ((1 + qa) * (1 + qb)) * (ta - tb) = 2 * (qb - qa) := by
      calc
        ((1 + qa) * (1 + qb)) * (ta - tb) =
            (1 + qb) * ((1 + qa) * ta) - (1 + qa) * ((1 + qb) * tb) := by ring
        _ = (1 + qb) * (1 - qa) - (1 + qa) * (1 - qb) := by rw [hta, htb]
        _ = 2 * (qb - qa) := by ring
    have hqa' : 0 ≤ 1 + qa := by linarith
    have hqb' : 0 ≤ 1 + qb := by linarith
    have hrho' : 0 ≤ 1 + rho := by linarith
    have hprod_le : (1 + qa) * (1 + qb) ≤ (1 + rho) * (1 + rho) := by
      calc
        (1 + qa) * (1 + qb) ≤ (1 + rho) * (1 + qb) :=
          mul_le_mul_of_nonneg_right (by linarith) hqb'
        _ ≤ (1 + rho) * (1 + rho) :=
          mul_le_mul_of_nonneg_left (by linarith) hrho'
    have hsq_le : ((1 + qa) * (1 + qb))^2 ≤ ((1 + rho)^2)^2 := by
      have hleft : 0 ≤ (1 + qa) * (1 + qb) := mul_nonneg hqa' hqb'
      have hright : 0 ≤ (1 + rho)^2 := sq_nonneg _
      apply (sq_le_sq₀ hleft hright).2
      simpa [pow_two] using hprod_le
    calc
      (2 * (qb - qa))^2 = (((1 + qa) * (1 + qb)) * (ta - tb))^2 := by rw [hrel]
      _ = ((1 + qa) * (1 + qb))^2 * (ta - tb)^2 := by ring
      _ ≤ ((1 + rho)^2)^2 * (ta - tb)^2 :=
        mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  have hdiff0 := hdiff_term q0 q1 t0 t1 hq0 hq0r hq1 hq1r ht0 ht1
  have hdiff1 := hdiff_term q1 q2 t1 t2 hq1 hq1r hq2 hq2r ht1 ht2
  have hdiff2 := hdiff_term q2 q3 t2 t3 hq2 hq2r hq3 hq3r ht2 ht3
  have hdiff3 := hdiff_term q3 q0 t3 t0 hq3 hq3r hq0 hq0r ht3 ht0
  have hdiff_sum :
      4 * ((q0 - q1)^2 + (q1 - q2)^2 + (q2 - q3)^2 + (q3 - q0)^2) ≤
        ((1 + rho)^2)^2 * ((t0 - t1)^2 + (t1 - t2)^2 +
          (t2 - t3)^2 + (t3 - t0)^2) := by
    nlinarith only [hdiff0, hdiff1, hdiff2, hdiff3]
  have hqD :
      4 * ((q0 - q1)^2 + (q1 - q2)^2 + (q2 - q3)^2 + (q3 - q0)^2) ≤
        ((1 + rho)^2)^2 * (2 * (1 + rho^2)) *
          ((p0 - p1)^2 + (p1 - p2)^2 + (p2 - p3)^2 + (p3 - p0)^2) := by
    calc
      4 * ((q0 - q1)^2 + (q1 - q2)^2 + (q2 - q3)^2 + (q3 - q0)^2) ≤
          ((1 + rho)^2)^2 * ((t0 - t1)^2 + (t1 - t2)^2 +
            (t2 - t3)^2 + (t3 - t0)^2) := hdiff_sum
      _ ≤ ((1 + rho)^2)^2 * (2 * (1 + rho^2)) *
          (r0^2 + r1^2 + r2^2 + r3^2) := by
        simpa [mul_assoc] using
          (mul_le_mul_of_nonneg_left hdt_sum (by positivity))
      _ ≤ ((1 + rho)^2)^2 * (2 * (1 + rho^2)) *
          ((p0 - p1)^2 + (p1 - p2)^2 + (p2 - p3)^2 + (p3 - p0)^2) := by
        have hcoef : 0 ≤ ((1 + rho)^2)^2 * (2 * (1 + rho^2)) := by positivity
        simpa [mul_assoc] using
          (mul_le_mul_of_nonneg_left hrd_sum hcoef)
  have ht_lower : ∀ (q t : ℝ), 0 ≤ q → q ≤ rho →
      (1 + q) * t = 1 - q → 1 - rho ≤ (1 + rho) * t := by
    intro q t hq hqr ht
    have hfactor : (1 + q) * ((1 + rho) * t - (1 - rho)) = 2 * (rho - q) := by
      calc
        (1 + q) * ((1 + rho) * t - (1 - rho)) =
            (1 + rho) * ((1 + q) * t) - (1 + q) * (1 - rho) := by ring
        _ = (1 + rho) * (1 - q) - (1 + q) * (1 - rho) := by rw [ht]
        _ = 2 * (rho - q) := by ring
    apply le_of_not_gt
    intro hneg
    have hneg' : (1 + rho) * t - (1 - rho) < 0 := sub_neg.mpr hneg
    have hmul : (1 + q) * ((1 + rho) * t - (1 - rho)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hneg'
    rw [hfactor] at hmul
    linarith
  have htl0 := ht_lower q0 t0 hq0 hq0r ht0
  have htl1 := ht_lower q1 t1 hq1 hq1r ht1
  have htl2 := ht_lower q2 t2 hq2 hq2r ht2
  have htl3 := ht_lower q3 t3 hq3 hq3r ht3
  have hTlow :
      (1 - rho) * ((p0 - p1)^2 + (p1 - p2)^2 +
        (p2 - p3)^2 + (p3 - p0)^2) ≤
        (1 + rho) * (t0 * (p0 - p1)^2 + t1 * (p1 - p2)^2 +
          t2 * (p2 - p3)^2 + t3 * (p3 - p0)^2) := by
    have h0 := mul_le_mul_of_nonneg_right htl0 (sq_nonneg (p0 - p1))
    have h1 := mul_le_mul_of_nonneg_right htl1 (sq_nonneg (p1 - p2))
    have h2 := mul_le_mul_of_nonneg_right htl2 (sq_nonneg (p2 - p3))
    have h3 := mul_le_mul_of_nonneg_right htl3 (sq_nonneg (p3 - p0))
    nlinarith only [h0, h1, h2, h3]
  have hQmul :
      4 * (1 - rho) * ((q0 - q1)^2 + (q1 - q2)^2 +
        (q2 - q3)^2 + (q3 - q0)^2) ≤
        (1 - rho) * (((1 + rho)^2)^2 * (2 * (1 + rho^2))) *
          ((p0 - p1)^2 + (p1 - p2)^2 + (p2 - p3)^2 + (p3 - p0)^2) :=
    by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (mul_le_mul_of_nonneg_left hqD (by linarith : 0 ≤ 1 - rho))
  have hDmul :
      (1 - rho) * (((1 + rho)^2)^2 * (2 * (1 + rho^2))) *
          ((p0 - p1)^2 + (p1 - p2)^2 + (p2 - p3)^2 + (p3 - p0)^2) ≤
        (1 + rho) * (((1 + rho)^2)^2 * (2 * (1 + rho^2))) *
          (t0 * (p0 - p1)^2 + t1 * (p1 - p2)^2 +
            t2 * (p2 - p3)^2 + t3 * (p3 - p0)^2) := by
    have h := mul_le_mul_of_nonneg_left hTlow (by positivity :
      0 ≤ ((1 + rho)^2)^2 * (2 * (1 + rho^2)))
    nlinarith [h]
  calc
    (1 - rho) * ((q0 - q1)^2 + (q1 - q2)^2 +
        (q2 - q3)^2 + (q3 - q0)^2) ≤
        (((1 + rho)^2)^2 * (2 * (1 + rho^2))) *
          (1 + rho) * (t0 * (p0 - p1)^2 + t1 * (p1 - p2)^2 +
            t2 * (p2 - p3)^2 + t3 * (p3 - p0)^2) / 4 := by
      calc
        (1 - rho) * ((q0 - q1)^2 + (q1 - q2)^2 +
            (q2 - q3)^2 + (q3 - q0)^2) =
            (4 * (1 - rho) * ((q0 - q1)^2 + (q1 - q2)^2 +
              (q2 - q3)^2 + (q3 - q0)^2)) / 4 := by ring
        _ ≤ ((1 - rho) * (((1 + rho)^2)^2 * (2 * (1 + rho^2))) *
            ((p0 - p1)^2 + (p1 - p2)^2 + (p2 - p3)^2 + (p3 - p0)^2)) / 4 :=
          div_le_div_of_nonneg_right hQmul (by norm_num)
        _ ≤ ((1 + rho) * (((1 + rho)^2)^2 * (2 * (1 + rho^2))) *
            (t0 * (p0 - p1)^2 + t1 * (p1 - p2)^2 +
              t2 * (p2 - p3)^2 + t3 * (p3 - p0)^2)) / 4 :=
          div_le_div_of_nonneg_right hDmul (by norm_num)
        _ = (((1 + rho)^2)^2 * (2 * (1 + rho^2))) *
            (1 + rho) * (t0 * (p0 - p1)^2 + t1 * (p1 - p2)^2 +
              t2 * (p2 - p3)^2 + t3 * (p3 - p0)^2) / 4 := by ring
    _ = 2 * (1 + rho) * ((1 + rho)^2)^2 * (1 + rho^2) *
        ((t0 - p0) + (t1 - p1) + (t2 - p2) + (t3 - p3)) := by
      rw [hid]
      ring

end AlternatingChains
