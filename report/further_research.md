# Further research: infinite periods, physical gaps, and Gaussian closure

This note records the next layer of the alternating-chain project. Every
theorem listed as Lean-verified below compiles without `sorry`, `admit`, or
user-added axioms. The analytic hypotheses are stated explicitly so that the
formal result is not confused with a numerical check.

## 1. Physical gap variables

The cycle theorem is naturally written for

\[
q_i=\exp(-\kappa d_i).
\]

On an interval with `d_i,d_{i+1} ≤ d_max` and `κ ≥ 0`, the exponential map has
the secant bound

\[
\kappa e^{-\kappa d_{\max}}|d_i-d_{i+1}|
\le |q_i-q_{i+1}|.
\]

Combining this bound with the period-independent cycle estimate gives

\[
(1-\rho)(\kappa e^{-\kappa d_{\max}})^2
\sum_i(d_i-d_{i+a})^2
\le (1+\rho)^5\sum_i(t_i-p_i).
\]

The result is in `lean/PhysicalGapRigidity.lean`. It separates the analytic
secant estimate from the finite-cycle algebra, so another interaction kernel can
reuse the same rigidity proof when it supplies its own lower secant slope.

## 2. Infinite-period local coefficient and transfer

For the uniform local Fourier candidate

\[
c_n(\rho)=\frac{1-\rho}{(1+\rho)^3
  (1+2\rho\cos(2\pi/n)+\rho^2)},
\]

Lean proves directly that

\[
\lim_{n\to\infty}c_n(\rho)=\frac{1-\rho}{(1+\rho)^5}
\]

for `ρ ≥ 0`. The proof is in `lean/SharpPeriodLimit.lean` and uses the
convergence of `cos(2π/n)` to one together with continuity of the rational
coefficient map.

For normalized variation `V_n` and normalized energy excess `E_n`, if every
finite period satisfies

\[
\alpha V_n\le\beta E_n
\]

and both sequences converge, Lean proves

\[
\alpha V_\infty\le\beta E_\infty.
\]

This is the exact order-closed limit step needed for an infinite-chain
statement. The convergence of a particular thermodynamic family is an analytic
problem and remains an input to this theorem. The formal bridge is in
`lean/InfiniteLimit.lean`.

## 3. Gaussian supporting-line mechanism

The kernel calculation needed before the global pair argument is also
formalized. For `g(x)=exp(-x^2)`, Lean proves

\[
g''(x)=(4x^2-2)e^{-x^2},
\qquad 2g''(d)\le-\frac32\quad(0\le d\le\tfrac12).
\]

This is in `lean/GaussianCurvature.lean`. The periodic-image correction and
the interactions with the rest of the chain still require separate tail
estimates.

Suppose a finite residual chain has mean gap `s`, and its energy decomposes as

\[
H=2\sum_i P(d_i)+2M R_s.
\]

If a supporting line at `t` gives

\[
P(t)+P'(t)(x-t)\le P(x),\qquad
R_t+R'(t)(s-t)\le R_s,
\]

then Lean proves the summed lower bound

\[
H\ge M\bigl(e(t)+e'(t)(s-t)\bigr),
\]

with the decomposition of `e` and `e'` supplied as hypotheses. This is the
finite algebraic core of the Gaussian lower-bound manuscript. It is formalized
in `lean/GaussianSupportingLine.lean`.

## 4. Neutral-pair insertion and the affine phase bound

Let `n` be the original particle count and `m` the number of surviving sites
after cancelling opposite-sign coincident pairs. If `m*s=n*h` and the residual
energy obeys the supporting-line bound, Lean proves

\[
n\left[\mu(t)+h e'(t)+(1-m/n)(1-\mu(t))\right]
\le E_n,
\qquad \mu(t)=e(t)-t e'(t).
\]

At a tangent point with `μ(t)=1`, the collision contribution becomes affine in
the density. This algebraic reduction is in
`lean/GaussianCollisionAffine.lean`.

## What remains for a complete Gaussian theorem

The upstream manuscript supplies the difficult Gaussian facts: the negative
short-pair second variation, the supporting-line inequality down to the stated
threshold, the exponential tail bounds, and the root bracket for the critical
parameter. Those estimates are currently accompanied by exact rational Python
certificates and a written proof. They are not all formalized in Lean in this
standalone repository. The next formal target is therefore the analytic
supporting-line and tail certificate, followed by the collision cancellation
lemma for the periodized signed energy.

