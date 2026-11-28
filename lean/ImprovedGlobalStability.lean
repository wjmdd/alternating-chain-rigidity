import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SharpLocalStability

/-!
# A strictly improved global four-cycle estimate

The exact quadratic forms allow a better global estimate than the first
termwise proof.  The response operator is bounded by `(1 + rho)^2` after
summing the four cyclic terms, which removes the old factor
`2 * (1 + rho^2)`.
-/

namespace AlternatingChains

set_option maxHeartbeats 5000000

theorem four_cycle_response_operator_bound
    (rho q0 q1 q2 q3 r0 r1 r2 r3 : ℝ)
    (hrho : 0 ≤ rho)
    (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (hq0r : q0 ≤ rho) (hq1r : q1 ≤ rho)
    (hq2r : q2 ≤ rho) (hq3r : q3 ≤ rho) :
    (r0 + q1 * r1)^2 + (r1 + q2 * r2)^2 +
        (r2 + q3 * r3)^2 + (r3 + q0 * r0)^2 ≤
      (1 + rho)^2 * (r0^2 + r1^2 + r2^2 + r3^2) := by
  have hcross0 : 2 * q1 * r0 * r1 ≤ rho * (r0^2 + r1^2) := by
    have hs : 0 ≤ q1 * (r0 - r1)^2 := mul_nonneg hq1 (sq_nonneg _)
    have hsum : 0 ≤ r0^2 + r1^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hp : 0 ≤ (rho - q1) * (r0^2 + r1^2) :=
      mul_nonneg (sub_nonneg.mpr hq1r) hsum
    nlinarith
  have hcross1 : 2 * q2 * r1 * r2 ≤ rho * (r1^2 + r2^2) := by
    have hs : 0 ≤ q2 * (r1 - r2)^2 := mul_nonneg hq2 (sq_nonneg _)
    have hsum : 0 ≤ r1^2 + r2^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hp : 0 ≤ (rho - q2) * (r1^2 + r2^2) :=
      mul_nonneg (sub_nonneg.mpr hq2r) hsum
    nlinarith
  have hcross2 : 2 * q3 * r2 * r3 ≤ rho * (r2^2 + r3^2) := by
    have hs : 0 ≤ q3 * (r2 - r3)^2 := mul_nonneg hq3 (sq_nonneg _)
    have hsum : 0 ≤ r2^2 + r3^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hp : 0 ≤ (rho - q3) * (r2^2 + r3^2) :=
      mul_nonneg (sub_nonneg.mpr hq3r) hsum
    nlinarith
  have hcross3 : 2 * q0 * r3 * r0 ≤ rho * (r3^2 + r0^2) := by
    have hs : 0 ≤ q0 * (r3 - r0)^2 := mul_nonneg hq0 (sq_nonneg _)
    have hsum : 0 ≤ r3^2 + r0^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hp : 0 ≤ (rho - q0) * (r3^2 + r0^2) :=
      mul_nonneg (sub_nonneg.mpr hq0r) hsum
    nlinarith
  have hq0sq : q0^2 ≤ rho^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hq0r) (by linarith : 0 ≤ rho + q0)
    nlinarith
  have hq1sq : q1^2 ≤ rho^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hq1r) (by linarith : 0 ≤ rho + q1)
    nlinarith
  have hq2sq : q2^2 ≤ rho^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hq2r) (by linarith : 0 ≤ rho + q2)
    nlinarith
  have hq3sq : q3^2 ≤ rho^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hq3r) (by linarith : 0 ≤ rho + q3)
    nlinarith
  have hq0term : q0^2 * r0^2 ≤ rho^2 * r0^2 :=
    mul_le_mul_of_nonneg_right hq0sq (sq_nonneg _)
  have hq1term : q1^2 * r1^2 ≤ rho^2 * r1^2 :=
    mul_le_mul_of_nonneg_right hq1sq (sq_nonneg _)
  have hq2term : q2^2 * r2^2 ≤ rho^2 * r2^2 :=
    mul_le_mul_of_nonneg_right hq2sq (sq_nonneg _)
  have hq3term : q3^2 * r3^2 ≤ rho^2 * r3^2 :=
    mul_le_mul_of_nonneg_right hq3sq (sq_nonneg _)
  have hcross_sum :
      2 * (q1 * r0 * r1 + q2 * r1 * r2 + q3 * r2 * r3 + q0 * r3 * r0) ≤
        2 * rho * (r0^2 + r1^2 + r2^2 + r3^2) := by
    nlinarith only [hcross0, hcross1, hcross2, hcross3]
  have hq_sum :
      q1^2 * r1^2 + q2^2 * r2^2 + q3^2 * r3^2 + q0^2 * r0^2 ≤
        rho^2 * (r0^2 + r1^2 + r2^2 + r3^2) := by
    nlinarith only [hq0term, hq1term, hq2term, hq3term]
  calc
    (r0 + q1 * r1)^2 + (r1 + q2 * r2)^2 +
        (r2 + q3 * r3)^2 + (r3 + q0 * r0)^2 =
      (r0^2 + r1^2 + r2^2 + r3^2) +
        2 * (q1 * r0 * r1 + q2 * r1 * r2 + q3 * r2 * r3 + q0 * r3 * r0) +
        (q1^2 * r1^2 + q2^2 * r2^2 + q3^2 * r3^2 + q0^2 * r0^2) := by ring
    _ ≤ (r0^2 + r1^2 + r2^2 + r3^2) +
        2 * rho * (r0^2 + r1^2 + r2^2 + r3^2) +
        rho^2 * (r0^2 + r1^2 + r2^2 + r3^2) := by
      nlinarith only [hcross_sum, hq_sum]
    _ = (1 + rho)^2 * (r0^2 + r1^2 + r2^2 + r3^2) := by ring

theorem four_cycle_quantitative_rigidity_improved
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
      (1 + rho)^5 *
        ((t0 - p0) + (t1 - p1) + (t2 - p2) + (t3 - p3)) := by
  have hq0m : -1 < q0 := by linarith
  have hq1m : -1 < q1 := by linarith
  have hq2m : -1 < q2 := by linarith
  have hq3m : -1 < q3 := by linarith
  have hrho0 : 0 ≤ rho := by linarith [hq0, hq0r]
  let r0 : ℝ := t0 - p1
  let r1 : ℝ := t1 - p2
  let r2 : ℝ := t2 - p3
  let r3 : ℝ := t3 - p0
  have hforms := four_cycle_exact_quadratic_forms
    q0 q1 q2 q3 t0 t1 t2 t3 p0 p1 p2 p3 r0 r1 r2 r3
    hq0m hq1m hq2m hq3m ht0 ht1 ht2 ht3 hp0 hp1 hp2 hp3
    (by rfl) (by rfl) (by rfl) (by rfl)
  have hresponse := four_cycle_response_operator_bound rho q0 q1 q2 q3 r0 r1 r2 r3
    hrho0 hq0 hq1 hq2 hq3 hq0r hq1r hq2r hq3r
  have hcoeff_sq : ∀ qa qb : ℝ, 0 ≤ qa → qa ≤ rho →
      0 ≤ qb → qb ≤ rho →
      ((1 + qa) * (1 + qb))^2 ≤ ((1 + rho)^2)^2 := by
    intro qa qb hqa hqar hqb hqbr
    have hqa' : 0 ≤ 1 + qa := by linarith
    have hqb' : 0 ≤ 1 + qb := by linarith
    have hrho' : 0 ≤ 1 + rho := by linarith
    have hprod_le : (1 + qa) * (1 + qb) ≤ (1 + rho) * (1 + rho) := by
      calc
        (1 + qa) * (1 + qb) ≤ (1 + rho) * (1 + qb) :=
          mul_le_mul_of_nonneg_right (by linarith) hqb'
        _ ≤ (1 + rho) * (1 + rho) :=
          mul_le_mul_of_nonneg_left (by linarith) hrho'
    have hleft : 0 ≤ (1 + qa) * (1 + qb) := mul_nonneg hqa' hqb'
    have hright : 0 ≤ (1 + rho)^2 := sq_nonneg _
    apply (sq_le_sq₀ hleft hright).2
    simpa [pow_two] using hprod_le
  have hv0 := mul_le_mul_of_nonneg_right
    (hcoeff_sq q0 q1 hq0 hq0r hq1 hq1r)
    (sq_nonneg (r0 + q1 * r1))
  have hv1 := mul_le_mul_of_nonneg_right
    (hcoeff_sq q1 q2 hq1 hq1r hq2 hq2r)
    (sq_nonneg (r1 + q2 * r2))
  have hv2 := mul_le_mul_of_nonneg_right
    (hcoeff_sq q2 q3 hq2 hq2r hq3 hq3r)
    (sq_nonneg (r2 + q3 * r3))
  have hv3 := mul_le_mul_of_nonneg_right
    (hcoeff_sq q3 q0 hq3 hq3r hq0 hq0r)
    (sq_nonneg (r3 + q0 * r0))
  have hv0' : ((1 + q0) * (1 + q1) * (r0 + q1 * r1))^2 ≤
      ((1 + rho)^2)^2 * (r0 + q1 * r1)^2 := by
    simpa [mul_pow] using hv0
  have hv1' : ((1 + q1) * (1 + q2) * (r1 + q2 * r2))^2 ≤
      ((1 + rho)^2)^2 * (r1 + q2 * r2)^2 := by
    simpa [mul_pow] using hv1
  have hv2' : ((1 + q2) * (1 + q3) * (r2 + q3 * r3))^2 ≤
      ((1 + rho)^2)^2 * (r2 + q3 * r3)^2 := by
    simpa [mul_pow] using hv2
  have hv3' : ((1 + q3) * (1 + q0) * (r3 + q0 * r0))^2 ≤
      ((1 + rho)^2)^2 * (r3 + q0 * r0)^2 := by
    simpa [mul_pow] using hv3
  have hVbound :
      4 * ((q0 - q1)^2 + (q1 - q2)^2 +
        (q2 - q3)^2 + (q3 - q0)^2) ≤
      ((1 + rho)^2)^2 *
        ((r0 + q1 * r1)^2 + (r1 + q2 * r2)^2 +
          (r2 + q3 * r3)^2 + (r3 + q0 * r0)^2) := by
    calc
      4 * ((q0 - q1)^2 + (q1 - q2)^2 +
          (q2 - q3)^2 + (q3 - q0)^2) =
          ((1 + q0) * (1 + q1) * (r0 + q1 * r1))^2 +
            ((1 + q1) * (1 + q2) * (r1 + q2 * r2))^2 +
            ((1 + q2) * (1 + q3) * (r2 + q3 * r3))^2 +
            ((1 + q3) * (1 + q0) * (r3 + q0 * r0))^2 := hforms.2
      _ ≤ ((1 + rho)^2)^2 * (r0 + q1 * r1)^2 +
          ((1 + rho)^2)^2 * (r1 + q2 * r2)^2 +
          ((1 + rho)^2)^2 * (r2 + q3 * r3)^2 +
          ((1 + rho)^2)^2 * (r3 + q0 * r0)^2 := by
            nlinarith only [hv0', hv1', hv2', hv3']
      _ = _ := by ring
  have hVbound2 :
      4 * ((q0 - q1)^2 + (q1 - q2)^2 +
        (q2 - q3)^2 + (q3 - q0)^2) ≤
      ((1 + rho)^2)^2 * (1 + rho)^2 *
        (r0^2 + r1^2 + r2^2 + r3^2) := by
    calc
      _ ≤ ((1 + rho)^2)^2 *
          ((r0 + q1 * r1)^2 + (r1 + q2 * r2)^2 +
            (r2 + q3 * r3)^2 + (r3 + q0 * r0)^2) := hVbound
      _ ≤ _ := by
        simpa [mul_assoc] using
          (mul_le_mul_of_nonneg_left hresponse (sq_nonneg ((1 + rho)^2)))
  have hweight0 : 1 - rho^2 ≤ 1 - q0^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hq0r) (by linarith : 0 ≤ rho + q0)
    have hid : (1 - q0^2) - (1 - rho^2) = (rho - q0) * (rho + q0) := by ring
    nlinarith only [hp, hid]
  have hweight1 : 1 - rho^2 ≤ 1 - q1^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hq1r) (by linarith : 0 ≤ rho + q1)
    have hid : (1 - q1^2) - (1 - rho^2) = (rho - q1) * (rho + q1) := by ring
    nlinarith only [hp, hid]
  have hweight2 : 1 - rho^2 ≤ 1 - q2^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hq2r) (by linarith : 0 ≤ rho + q2)
    have hid : (1 - q2^2) - (1 - rho^2) = (rho - q2) * (rho + q2) := by ring
    nlinarith only [hp, hid]
  have hweight3 : 1 - rho^2 ≤ 1 - q3^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hq3r) (by linarith : 0 ≤ rho + q3)
    have hid : (1 - q3^2) - (1 - rho^2) = (rho - q3) * (rho + q3) := by ring
    nlinarith only [hp, hid]
  have hGbound :
      (1 - rho^2) * (r0^2 + r1^2 + r2^2 + r3^2) ≤
        4 * ((t0 - p0) + (t1 - p1) + (t2 - p2) + (t3 - p3)) := by
    have hg0 := mul_le_mul_of_nonneg_right hweight0 (sq_nonneg r0)
    have hg1 := mul_le_mul_of_nonneg_right hweight1 (sq_nonneg r1)
    have hg2 := mul_le_mul_of_nonneg_right hweight2 (sq_nonneg r2)
    have hg3 := mul_le_mul_of_nonneg_right hweight3 (sq_nonneg r3)
    calc
      (1 - rho^2) * (r0^2 + r1^2 + r2^2 + r3^2) =
          (1 - rho^2) * r0^2 + (1 - rho^2) * r1^2 +
            (1 - rho^2) * r2^2 + (1 - rho^2) * r3^2 := by ring
      _ ≤ (1 - q0^2) * r0^2 + (1 - q1^2) * r1^2 +
          (1 - q2^2) * r2^2 + (1 - q3^2) * r3^2 := by
            simpa [add_assoc] using (add_le_add (add_le_add hg0 hg1) (add_le_add hg2 hg3))
      _ = 4 * ((t0 - p0) + (t1 - p1) + (t2 - p2) + (t3 - p3)) := by
        rw [← hforms.1]
  have hleft :
      (1 - rho) * (4 * ((q0 - q1)^2 + (q1 - q2)^2 +
        (q2 - q3)^2 + (q3 - q0)^2)) ≤
        (1 - rho) * (((1 + rho)^2)^2 * (1 + rho)^2 *
          (r0^2 + r1^2 + r2^2 + r3^2)) :=
    mul_le_mul_of_nonneg_left hVbound2 (by linarith)
  have hright :
      (1 + rho)^5 * ((1 - rho^2) *
        (r0^2 + r1^2 + r2^2 + r3^2)) ≤
      (1 + rho)^5 *
        (4 * ((t0 - p0) + (t1 - p1) + (t2 - p2) + (t3 - p3))) :=
    mul_le_mul_of_nonneg_left hGbound (by positivity)
  have hmiddle_eq :
      (1 - rho) * (((1 + rho)^2)^2 * (1 + rho)^2 *
        (r0^2 + r1^2 + r2^2 + r3^2)) =
      (1 + rho)^5 * ((1 - rho^2) *
        (r0^2 + r1^2 + r2^2 + r3^2)) := by
    ring
  calc
    (1 - rho) * ((q0 - q1)^2 + (q1 - q2)^2 +
        (q2 - q3)^2 + (q3 - q0)^2) =
        ((1 - rho) * (4 * ((q0 - q1)^2 + (q1 - q2)^2 +
          (q2 - q3)^2 + (q3 - q0)^2)) / 4) := by ring
    _ ≤ ((1 - rho) * (((1 + rho)^2)^2 * (1 + rho)^2 *
        (r0^2 + r1^2 + r2^2 + r3^2))) / 4 := by
      exact div_le_div_of_nonneg_right hleft (by norm_num)
    _ = ((1 + rho)^5 * ((1 - rho^2) *
        (r0^2 + r1^2 + r2^2 + r3^2))) / 4 := by rw [hmiddle_eq]
    _ ≤ ((1 + rho)^5 *
        (4 * ((t0 - p0) + (t1 - p1) + (t2 - p2) + (t3 - p3)))) / 4 := by
      exact div_le_div_of_nonneg_right hright (by norm_num)
    _ = (1 + rho)^5 *
        ((t0 - p0) + (t1 - p1) + (t2 - p2) + (t3 - p3)) := by ring

end AlternatingChains
