# Further research: infinite periods, physical gaps, and Gaussian closure

This note records the next layer of the alternating-chain project. Every
theorem listed as Lean-verified below compiles without `sorry`, `admit`, or
user-added axioms. The analytic hypotheses are stated explicitly so that the
formal result is not confused with a numerical check.

## 0. Literature and problem status

The public problem used for positioning is Conjecture 2.7 of Bétermin,
Knüpfer, and Nolte, which asks for universal optimality of the equidistant
alternating chain for completely monotone profiles in the squared distance.
The source is the 2020 version of their paper in *Journal of Statistical
Physics*, available at [arXiv:1804.05743](https://arxiv.org/abs/1804.05743)
and in its [HTML version](https://arxiv.org/html/1804.05743v3). A separate
2025 paper studies the equidistant-to-bipartite transition in one-dimensional
classical fluids, see [arXiv:2502.16639](https://arxiv.org/abs/2502.16639).
The upstream GitHub manuscript is useful for reproducibility, but its own
README labels it a research draft, so it is recorded here as an unpublished
source rather than as a peer-reviewed reference.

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

The response variable has a physical origin in the periodized exponential
interaction. For a gap sequence `d_i`, set `q_i=exp(-κ d_i)` and define the
alternating forward tail

\[
p_i=1+2\sum_{m\ge1}(-1)^m\prod_{\ell=0}^{m-1}q_{i+\ell}.
\]

Regrouping the periodic geometric tail gives
`p_i + q_i p_{i+a} = 1-q_i`. In the standard signed-chain convention the
exponential energy is `1 - (1/N)∑ p_i`, while the local gap baseline is
`1 - (1/N)∑ t_i` with `t_i=tanh(κd_i/2)`. Thus the Lean quantity satisfies
`∑(t_i-p_i) = N` times the gapwise energy remainder. The new theorem
`finite_cycle_response_unique` proves that this cyclic response is unique when
`0 ≤ q_i ≤ rho < 1`.
The recurrence and this energy normalization are stated in the upstream
[exponential stability note](https://github.com/xiujiang4/alternating-particle-chains/blob/main/notes/chain-stability.md).

The result is in `lean/PhysicalGapRigidity.lean`. It separates the analytic
secant estimate from the finite-cycle algebra, so another interaction kernel can
reuse the same rigidity proof when it supplies its own lower secant slope.

This bridge has a precise scope. It controls the exponential response model
whose variables satisfy `q_i = exp (-κ d_i)`. The full Gaussian chain uses pair
distances and the kernel `exp (-r^2)`, including sums of several consecutive
gaps. Substituting `q_i = exp (-κ d_i)` into the response equations therefore
does not identify the cycle excess `∑ (t_i-p_i)` with the Gaussian pair energy.
The Gaussian four-site deformation in the upstream manuscript is consequently
not a counterexample to the exponential rigidity theorem. For the gaps
`(3/2,1/2,1/2,3/2)` at `κ=1`, an independent solve gives
`∑ (t_i-p_i) ≈ 0.0465865915588 > 0`, while the separate Gaussian pair energy
decreases. The Lean theorem `finite_cycle_energy_pos_of_step_variation` also
shows that any nonconstant step variation makes the exponential cycle excess
strictly positive under the response hypotheses. The two quantities answer
different variational questions. The independent sweep `κ∈{0.1,0.5,1,2,5}`
keeps `G>0` and gives `G/V` above the four-cycle candidate in every tested
case. This is a robustness diagnostic, not a proof of the global sharp bound.

## 2. Infinite-period local coefficient and transfer

For the uniform local Fourier candidate

\[
c_n(\rho)=\frac{1-\rho}{(1+\rho)^3
  (1+2\rho\cos(2\pi/n)+\rho^2)},
\]

The new file `lean/UniformMode.lean` isolates the algebra behind this formula.
For any finite cycle and any real mode satisfying
`x(i-a)+x(i+a)=2c x(i)`, the response square is exactly multiplied by
`1+2ρc+ρ²`. The same file lifts this identity to the exact linearized
energy-to-variation quotient. The four- and six-site results are concrete
sum-of-squares instances, while the trigonometric construction of such modes
for arbitrary `n` remains the next formal step.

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

On the same interval the new theorem also proves the sharper bound

\[
2g''(d)\le -2e^{-1/4},
\]

which is attained at the endpoint `d=1/2`. The global pair argument still
needs its separate periodic-image and tail estimates.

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

