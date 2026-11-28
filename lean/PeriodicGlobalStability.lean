import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PeriodicCycleCore

/-!
# A period-independent global rigidity estimate

The exact cycle identity and the response-operator estimate are both stated
for an arbitrary finite additive index group.  Consequently the global bound
below applies to every finite cyclic period after taking `G = ZMod n` and
`a = 1`.
-/

namespace AlternatingChains

set_option maxHeartbeats 20000000

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem finite_cycle_response_unique
    (a : G) (rho : ℝ) (q p p' : G → ℝ)
    (hrho : rho < 1)
    (hq : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i ≤ rho)
    (hp : ∀ i, p i + q i * p (i + a) = 1 - q i)
    (hp' : ∀ i, p' i + q i * p' (i + a) = 1 - q i) :
    p = p' := by
  classical
  let d : G → ℝ := fun i ↦ p i - p' i
  have hrho0 : 0 ≤ rho := by linarith [hq (0 : G), hqr (0 : G)]
  have hrec : ∀ i, d i = -q i * d (i + a) := by
    intro i
    dsimp [d]
    linear_combination hp i - hp' i
  have hq_sq : ∀ i, q i^2 ≤ rho^2 := by
    intro i
    have hprod : 0 ≤ (rho - q i) * (rho + q i) := by
      exact mul_nonneg (sub_nonneg.mpr (hqr i)) (by linarith [hrho0, hq i])
    nlinarith
  have hterm : ∀ i, d i^2 ≤ rho^2 * d (i + a)^2 := by
    intro i
    calc
      d i^2 = (-q i * d (i + a))^2 := by rw [hrec i]
      _ = q i^2 * d (i + a)^2 := by ring
      _ ≤ rho^2 * d (i + a)^2 :=
        mul_le_mul_of_nonneg_right (hq_sq i) (sq_nonneg _)
  have hsum : ∑ i, d i^2 ≤ rho^2 * ∑ i, d i^2 := by
    calc
      ∑ i, d i^2 ≤ ∑ i, rho^2 * d (i + a)^2 :=
        Finset.sum_le_sum (fun i hi ↦ hterm i)
      _ = rho^2 * ∑ i, d (i + a)^2 := by rw [Finset.mul_sum]
      _ = rho^2 * ∑ i, d i^2 := by
        rw [finite_cycle_sum_shift a (fun i ↦ d i^2)]
  have hsum_nonneg : 0 ≤ ∑ i, d i^2 :=
    Finset.sum_nonneg (fun i hi ↦ sq_nonneg (d i))
  have hrho_sq : rho^2 < 1 := by nlinarith
  have hzero : ∑ i, d i^2 = 0 := by nlinarith [hsum]
  have hdzero : ∀ i, d i = 0 := by
    intro i
    have htermzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj ↦ sq_nonneg (d j))).mp hzero i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp htermzero
  funext i
  have hi := hdzero i
  dsimp [d] at hi
  linarith

theorem finite_cycle_energy_nonneg
    (a : G) (rho : ℝ) (q t p : G → ℝ)
    (hrho : rho < 1)
    (hq : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i ≤ rho)
    (ht : ∀ i, (1 + q i) * t i = 1 - q i)
    (hp : ∀ i, p i + q i * p (i + a) = 1 - q i) :
    0 ≤ ∑ i, (t i - p i) := by
  classical
  have ht0 : ∀ i, 0 ≤ t i := by
    intro i
    have hden : 0 < 1 + q i := by linarith [hq i]
    have hnum : 0 ≤ 1 - q i := by linarith [hqr i, hrho]
    have hmul : 0 ≤ (1 + q i) * t i := by
      rw [ht i]
      exact hnum
    nlinarith
  have hid := finite_cycle_identity a q t p
    (fun i ↦ by linarith [hq i]) ht hp
  have hsum : 0 ≤ ∑ i, t i * (p i - p (i + a))^2 := by
    exact Finset.sum_nonneg (fun i hi ↦
      mul_nonneg (ht0 i) (sq_nonneg _))
  nlinarith [hid]

theorem finite_cycle_energy_pos_of_step_variation
    (a : G) (rho : ℝ) (q t p : G → ℝ)
    (hrho : rho < 1)
    (hq : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i ≤ rho)
    (ht : ∀ i, (1 + q i) * t i = 1 - q i)
    (hp : ∀ i, p i + q i * p (i + a) = 1 - q i)
    (hvariation : ∃ i, q i ≠ q (i + a)) :
    0 < ∑ i, (t i - p i) := by
  classical
  have ht0 : ∀ i, 0 < t i := by
    intro i
    have hden : 0 < 1 + q i := by linarith [hq i]
    have hnum : 0 < 1 - q i := by linarith [hqr i, hrho]
    have hmul : 0 < (1 + q i) * t i := by
      rw [ht i]
      exact hnum
    exact pos_of_mul_pos_right hmul (by linarith [hq i])
  have hpdiff : ∃ i, p i ≠ p (i + a) := by
    by_contra hnone
    push_neg at hnone
    obtain ⟨i, hqi⟩ := hvariation
    have hpi : p i = t i := by
      have hfactor : (1 + q i) * (p i - t i) = 0 := by
        calc
          (1 + q i) * (p i - t i) =
              p i + q i * p (i + a) - (1 + q i) * t i := by
                rw [← hnone i]
                ring
          _ = (1 - q i) - (1 - q i) := by rw [hp i, ht i]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hfactor with hzero | hzero
      · linarith [hq i]
      · exact sub_eq_zero.mp hzero
    have hpi_next : p (i + a) = t (i + a) := by
      have hfactor : (1 + q (i + a)) *
          (p (i + a) - t (i + a)) = 0 := by
        calc
          (1 + q (i + a)) * (p (i + a) - t (i + a)) =
              p (i + a) + q (i + a) * p (i + a + a) -
                (1 + q (i + a)) * t (i + a) := by
                  rw [← hnone (i + a)]
                  ring
          _ = (1 - q (i + a)) - (1 - q (i + a)) := by
                rw [hp (i + a), ht (i + a)]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hfactor with hzero | hzero
      · linarith [hq (i + a)]
      · exact sub_eq_zero.mp hzero
    have hti : t i = t (i + a) := by
      calc
        t i = p i := hpi.symm
        _ = p (i + a) := hnone i
        _ = t (i + a) := hpi_next
    have ht_next : (1 + q (i + a)) * t i = 1 - q (i + a) := by
      rw [hti]
      exact ht (i + a)
    have hqfactor : (q i - q (i + a)) * (1 + t i) = 0 := by
      linear_combination ht i - ht_next
    have htp : 0 < 1 + t i := by linarith [ht0 i]
    rcases mul_eq_zero.mp hqfactor with hzero | hzero
    · exact hqi (sub_eq_zero.mp hzero)
    · linarith
  obtain ⟨i, hpi⟩ := hpdiff
  have hterm_pos : 0 < t i * (p i - p (i + a))^2 :=
    mul_pos (ht0 i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hpi))
  have hterm_nonneg : ∀ j, 0 ≤ t j * (p j - p (j + a))^2 := by
    intro j
    exact mul_nonneg (le_of_lt (ht0 j)) (sq_nonneg _)
  have hsum_pos : 0 < ∑ j, t j * (p j - p (j + a))^2 := by
    exact Finset.sum_pos' (fun j hj ↦ hterm_nonneg j)
      ⟨i, Finset.mem_univ i, hterm_pos⟩
  have hid := finite_cycle_identity a q t p
    (fun j ↦ by linarith [hq j]) ht hp
  nlinarith [hid, hsum_pos]

theorem finite_cycle_quantitative_rigidity_improved
    (a : G) (rho : ℝ) (q t p : G → ℝ)
    (hrho : rho < 1)
    (hq : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i ≤ rho)
    (ht : ∀ i, (1 + q i) * t i = 1 - q i)
    (hp : ∀ i, p i + q i * p (i + a) = 1 - q i) :
    (1 - rho) * (∑ i, (q i - q (i + a))^2) ≤
      (1 + rho)^5 * (∑ i, (t i - p i)) := by
  classical
  have hrho0 : 0 ≤ rho := by
    have hq0 := hq (0 : G)
    have hqr0 := hqr (0 : G)
    linarith
  let r : G → ℝ := fun i ↦ t i - p (i + a)
  have hd : ∀ i, p i - p (i + a) = (1 + q i) * r i := by
    intro i
    dsimp [r]
    linear_combination hp i - ht i
  have hdt : ∀ i, t i - t (i + a) =
      r i + q (i + a) * r (i + a) := by
    intro i
    dsimp [r]
    linear_combination hp (i + a) - ht (i + a)
  have hrel : ∀ i,
      ((1 + q i) * (1 + q (i + a))) * (t i - t (i + a)) =
        2 * (q (i + a) - q i) := by
    intro i
    calc
      ((1 + q i) * (1 + q (i + a))) * (t i - t (i + a)) =
          (1 + q (i + a)) * ((1 + q i) * t i) -
            (1 + q i) * ((1 + q (i + a)) * t (i + a)) := by ring
      _ = (1 + q (i + a)) * (1 - q i) -
          (1 + q i) * (1 - q (i + a)) := by rw [ht i, ht (i + a)]
      _ = 2 * (q (i + a) - q i) := by ring
  have hterm : ∀ i,
      t i * (p i - p (i + a))^2 = (1 - q i^2) * r i^2 := by
    intro i
    calc
      t i * (p i - p (i + a))^2 = t i * ((1 + q i) * r i)^2 := by rw [hd i]
      _ = ((1 + q i) * t i) * (1 + q i) * r i^2 := by ring
      _ = (1 - q i) * (1 + q i) * r i^2 := by rw [ht i]
      _ = (1 - q i^2) * r i^2 := by ring
  have hid := finite_cycle_identity a q t p
    (fun i ↦ by linarith [hq i]) ht hp
  have henergy :
      4 * (∑ i, (t i - p i)) =
        ∑ i, (1 - q i^2) * r i^2 := by
    calc
      4 * (∑ i, (t i - p i)) =
          ∑ i, t i * (p i - p (i + a))^2 := hid
      _ = ∑ i, (1 - q i^2) * r i^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hterm i
  have hVterm : ∀ i,
      4 * (q i - q (i + a))^2 =
        ((1 + q i) * (1 + q (i + a)) *
          (r i + q (i + a) * r (i + a)))^2 := by
    intro i
    calc
      4 * (q i - q (i + a))^2 =
          (2 * (q (i + a) - q i))^2 := by ring
      _ = (((1 + q i) * (1 + q (i + a))) *
          (t i - t (i + a)))^2 := by rw [hrel i]
      _ = ((1 + q i) * (1 + q (i + a)) *
          (r i + q (i + a) * r (i + a)))^2 := by rw [hdt i]
  have hvariation :
      4 * (∑ i, (q i - q (i + a))^2) =
        ∑ i, ((1 + q i) * (1 + q (i + a)) *
          (r i + q (i + a) * r (i + a)))^2 := by
    calc
      4 * (∑ i, (q i - q (i + a))^2) =
          ∑ i, 4 * (q i - q (i + a))^2 := by
            rw [Finset.mul_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hVterm i
  have hcoeff : ∀ i,
      ((1 + q i) * (1 + q (i + a)))^2 ≤ ((1 + rho)^2)^2 := by
    intro i
    have hqi : 0 ≤ 1 + q i := by linarith [hq i]
    have hqnext : 0 ≤ 1 + q (i + a) := by linarith [hq (i + a)]
    have hr : 0 ≤ 1 + rho := by linarith
    have hprod : (1 + q i) * (1 + q (i + a)) ≤
        (1 + rho) * (1 + rho) := by
      calc
        (1 + q i) * (1 + q (i + a)) ≤
            (1 + rho) * (1 + q (i + a)) :=
          mul_le_mul_of_nonneg_right (by linarith [hqr i]) hqnext
        _ ≤ (1 + rho) * (1 + rho) :=
          mul_le_mul_of_nonneg_left (by linarith [hqr (i + a)]) hr
    have hleft : 0 ≤ (1 + q i) * (1 + q (i + a)) :=
      mul_nonneg hqi hqnext
    have hright : 0 ≤ (1 + rho)^2 := sq_nonneg _
    apply (sq_le_sq₀ hleft hright).2
    simpa [pow_two] using hprod
  have hVbound :
      4 * (∑ i, (q i - q (i + a))^2) ≤
        ((1 + rho)^2)^2 *
          ∑ i, (r i + q (i + a) * r (i + a))^2 := by
    calc
      4 * (∑ i, (q i - q (i + a))^2) =
          ∑ i, ((1 + q i) * (1 + q (i + a)) *
            (r i + q (i + a) * r (i + a)))^2 := hvariation
      _ ≤ ∑ i, ((1 + rho)^2)^2 *
          (r i + q (i + a) * r (i + a))^2 := by
            apply Finset.sum_le_sum
            intro i hi
            have hs := mul_le_mul_of_nonneg_right (hcoeff i)
              (sq_nonneg (r i + q (i + a) * r (i + a)))
            simpa [mul_pow] using hs
      _ = ((1 + rho)^2)^2 *
          ∑ i, (r i + q (i + a) * r (i + a))^2 := by
            rw [Finset.mul_sum]
  have hresponse := finite_cycle_response_operator_bound a rho q r
    hrho0 hq hqr
  have hVbound2 :
      4 * (∑ i, (q i - q (i + a))^2) ≤
        ((1 + rho)^2)^2 * (1 + rho)^2 * ∑ i, r i^2 := by
    calc
      _ ≤ ((1 + rho)^2)^2 *
          ∑ i, (r i + q (i + a) * r (i + a))^2 := hVbound
      _ ≤ _ := by
        simpa [mul_assoc] using
          (mul_le_mul_of_nonneg_left hresponse (sq_nonneg ((1 + rho)^2)))
  have hweight : ∀ i, 1 - rho^2 ≤ 1 - q i^2 := by
    intro i
    have hp := mul_nonneg (sub_nonneg.mpr (hqr i))
      (by linarith [hrho0, hq i] : 0 ≤ rho + q i)
    have hid : (1 - q i^2) - (1 - rho^2) =
        (rho - q i) * (rho + q i) := by ring
    nlinarith only [hp, hid]
  have hGbound :
      (1 - rho^2) * ∑ i, r i^2 ≤
        4 * (∑ i, (t i - p i)) := by
    have hsum : ∀ i, (1 - rho^2) * r i^2 ≤
        (1 - q i^2) * r i^2 := by
      intro i
      exact mul_le_mul_of_nonneg_right (hweight i) (sq_nonneg _)
    calc
      (1 - rho^2) * ∑ i, r i^2 =
          ∑ i, (1 - rho^2) * r i^2 := by rw [Finset.mul_sum]
      _ ≤ ∑ i, (1 - q i^2) * r i^2 :=
        Finset.sum_le_sum (fun i hi ↦ hsum i)
      _ = 4 * (∑ i, (t i - p i)) := by rw [← henergy]
  have hleft :
      (1 - rho) * (4 * ∑ i, (q i - q (i + a))^2) ≤
        (1 - rho) * (((1 + rho)^2)^2 * (1 + rho)^2 * ∑ i, r i^2) :=
    mul_le_mul_of_nonneg_left hVbound2 (by linarith)
  have hright :
      (1 + rho)^5 * ((1 - rho^2) * ∑ i, r i^2) ≤
        (1 + rho)^5 * (4 * ∑ i, (t i - p i)) :=
    mul_le_mul_of_nonneg_left hGbound (by positivity)
  have hmiddle :
      (1 - rho) * (((1 + rho)^2)^2 * (1 + rho)^2 * ∑ i, r i^2) =
        (1 + rho)^5 * ((1 - rho^2) * ∑ i, r i^2) := by ring
  calc
    (1 - rho) * (∑ i, (q i - q (i + a))^2) =
        ((1 - rho) * (4 * ∑ i, (q i - q (i + a))^2)) / 4 := by ring
    _ ≤ ((1 - rho) * (((1 + rho)^2)^2 * (1 + rho)^2 *
        ∑ i, r i^2)) / 4 := div_le_div_of_nonneg_right hleft (by norm_num)
    _ = ((1 + rho)^5 * ((1 - rho^2) * ∑ i, r i^2)) / 4 := by rw [hmiddle]
    _ ≤ ((1 + rho)^5 * (4 * ∑ i, (t i - p i))) / 4 :=
      div_le_div_of_nonneg_right hright (by norm_num)
    _ = (1 + rho)^5 * (∑ i, (t i - p i)) := by ring

theorem zmod_cycle_quantitative_rigidity_improved
    (n : ℕ) [NeZero n] (rho : ℝ)
    (q t p : ZMod n → ℝ)
    (hrho : rho < 1)
    (hq : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i ≤ rho)
    (ht : ∀ i, (1 + q i) * t i = 1 - q i)
    (hp : ∀ i, p i + q i * p (i + 1) = 1 - q i) :
    (1 - rho) * (∑ i, (q i - q (i + 1))^2) ≤
      (1 + rho)^5 * (∑ i, (t i - p i)) := by
  exact finite_cycle_quantitative_rigidity_improved
    (G := ZMod n) (1 : ZMod n) rho q t p hrho hq hqr ht hp

end AlternatingChains
