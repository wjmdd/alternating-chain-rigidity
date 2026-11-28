import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certified short-pair curvature for the Gaussian kernel

The Gaussian ground-state argument excludes a shortest gap at most one half by
showing that the pair-separation direction has strictly negative curvature.
This file formalizes the one-dimensional kernel calculation used in that
argument.  Periodic image corrections and the interactions with the remaining
sites are separate estimates.
-/

namespace AlternatingChains

noncomputable def gaussianPotential (x : ℝ) : ℝ := Real.exp (-x^2)

private lemma square_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
  have h := (hasDerivAt_id x).mul (hasDerivAt_id x)
  convert h using 1
  · funext y
    simp [pow_two]
  · simp
    ring

private lemma neg_square_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => -y^2) (-2*x) x := by
  simpa using (square_hasDerivAt x).neg

private lemma exp_neg_square_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y^2))
      (-2*x * Real.exp (-x^2)) x := by
  convert (Real.hasDerivAt_exp (-x^2)).comp x (neg_square_hasDerivAt x) using 1
  · simp
    ring

theorem gaussian_potential_hasDerivAt (x : ℝ) :
    HasDerivAt gaussianPotential (-2*x * Real.exp (-x^2)) x := by
  exact exp_neg_square_hasDerivAt x

theorem gaussian_second_derivative (x : ℝ) :
    deriv (deriv gaussianPotential) x =
      (4*x^2 - 2) * Real.exp (-x^2) := by
  have hfirst : HasDerivAt (fun y : ℝ => -2*y * Real.exp (-y^2))
      ((4*x^2 - 2) * Real.exp (-x^2)) x := by
    have hlin : HasDerivAt (fun y : ℝ => -2*y) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2)
    convert hlin.mul (exp_neg_square_hasDerivAt x) using 1
    ring
  have heq : deriv gaussianPotential =
      (fun y : ℝ => -2*y * Real.exp (-y^2)) := by
    funext y
    exact (gaussian_potential_hasDerivAt y).deriv
  rw [heq]
  exact hfirst.deriv

theorem gaussian_short_pair_curvature
    (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ (1/2 : ℝ)) :
    2 * deriv (deriv gaussianPotential) d ≤ -(3/2 : ℝ) := by
  rw [gaussian_second_derivative]
  have hd2 : d^2 ≤ (1/4 : ℝ) := by
    nlinarith [sq_nonneg (d - (1/2 : ℝ))]
  have hexp_quarter : (3/4 : ℝ) ≤ Real.exp (-(1/4 : ℝ)) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (le_div_iff₀ (Real.exp_pos (1/4 : ℝ))).2
    have hupper := Real.exp_bound_div_one_sub_of_interval
      (x := (1/4 : ℝ)) (by norm_num) (by norm_num)
    nlinarith
  have hexp : (3/4 : ℝ) ≤ Real.exp (-d^2) := by
    apply le_trans hexp_quarter
    apply Real.exp_le_exp.mpr
    nlinarith
  have hcoef : (1 : ℝ) ≤ 2 - 4*d^2 := by
    nlinarith [hd1]
  have hcoef0 : 0 ≤ 2 - 4*d^2 := by linarith
  have hprod :
      (2 - 4*d^2) * (3/4 : ℝ) ≤
        (2 - 4*d^2) * Real.exp (-d^2) :=
    mul_le_mul_of_nonneg_left hexp hcoef0
  have hprod0 : (3/4 : ℝ) ≤ (2 - 4*d^2) * (3/4 : ℝ) := by
    nlinarith
  nlinarith [hprod, hprod0]

/- The constant above is convenient for the collision argument, but the
   exact endpoint value on this interval is stronger.  The proof uses only
   monotonicity of `exp` and the elementary bounds
   `1 ≤ 2 - 4 d^2` and `d^2 ≤ 1/4`. -/
theorem gaussian_short_pair_curvature_sharp
    (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ (1/2 : ℝ)) :
    2 * deriv (deriv gaussianPotential) d ≤
      -(2 * Real.exp (-(1/4 : ℝ))) := by
  rw [gaussian_second_derivative]
  have hd2 : d^2 ≤ (1/4 : ℝ) := by
    nlinarith [sq_nonneg (d - (1/2 : ℝ))]
  have hexp : Real.exp (-(1/4 : ℝ)) ≤ Real.exp (-d^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hcoef : (1 : ℝ) ≤ 2 - 4*d^2 := by
    nlinarith [hd2]
  have hprod :
      (2 - 4*d^2) * Real.exp (-(1/4 : ℝ)) ≤
        (2 - 4*d^2) * Real.exp (-d^2) :=
    mul_le_mul_of_nonneg_left hexp (by linarith)
  have hcoefprod :
      Real.exp (-(1/4 : ℝ)) ≤
        (2 - 4*d^2) * Real.exp (-(1/4 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right hcoef
      (Real.exp_pos (-(1/4 : ℝ))).le
    simpa using h
  have hnegprod := mul_le_mul_of_nonpos_left hprod
    (by norm_num : (-2 : ℝ) ≤ 0)
  have hnegcoef := mul_le_mul_of_nonpos_left hcoefprod
    (by norm_num : (-2 : ℝ) ≤ 0)
  calc
    2 * ((4*d^2 - 2) * Real.exp (-d^2)) =
        -2 * ((2 - 4*d^2) * Real.exp (-d^2)) := by ring
    _ ≤ -2 * ((2 - 4*d^2) * Real.exp (-(1/4 : ℝ))) := hnegprod
    _ ≤ -(2 * Real.exp (-(1/4 : ℝ))) := by simpa [mul_assoc] using hnegcoef

end AlternatingChains
