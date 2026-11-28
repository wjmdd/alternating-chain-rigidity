# Alternating chain rigidity

This standalone repository contains a Lean-verified quantitative rigidity result for periodic alternating exponential particle chains. It is separate from the upstream Gaussian particle-chain repository and from the `codex-research-pipeline` plugin repository.

## Main result

For every finite additive index group `G`, step `a : G`, and functions `q t p : G → ℝ` satisfying

```text
0 ≤ q i ≤ rho < 1
(1 + q i) * t i = 1 - q i
p i + q i * p (i + a) = 1 - q i
```

Lean proves

```text
(1 - rho) * ∑ i, (q i - q (i + a))^2
  ≤ (1 + rho)^5 * ∑ i, (t i - p i)
```

Taking `G = ZMod n` and `a = 1` gives every positive finite period. The repository also contains exact quadratic-form identities and sharp uniform local spectral theorems for four and six sites.

The current extension adds several research bridges. `PhysicalGapRigidity.lean`
transfers the estimate from exponential variables `q_i` to physical gaps when
`q_i = exp (-kappa * d_i)`. `InfiniteLimit.lean` proves the limit passage for
period-independent coefficients once normalized variation and energy converge.
`GaussianSupportingLine.lean` and `GaussianCollisionAffine.lean` formalize the
supporting-line and neutral-pair algebra used by the Gaussian ground-state
manuscript.
`SharpPeriodLimit.lean` proves the infinite-period limit of the uniform local
coefficient, namely `(1 - rho) / (1 + rho)^5`.
`UniformMode.lean` proves the general finite-cycle second-neighbour identity
behind the four- and six-site sharp modes. It isolates the exact multiplier
`1 + 2 * q * c + q^2` before a trigonometric mode is instantiated, and lifts
it to the exact linearized energy-to-variation quotient.
`GaussianCurvature.lean` proves the exact Gaussian second-derivative formula
and two short-pair curvature bounds used by the collision argument. The
original `-3/2` bound is retained for compatibility, and
`gaussian_short_pair_curvature_sharp` proves the sharper endpoint constant
`-2 * exp (-1/4)` on the same interval `0 ≤ d ≤ 1/2`.

`PeriodicGlobalStability.lean` also records the nonnegativity of the algebraic
cycle excess `∑ (t_i - p_i)`, and proves it is strictly positive whenever
`q_i` changes across one cycle step. This excess belongs to the exponential
response model. It is not an identity for the full periodized Gaussian pair
energy.
The same file proves uniqueness of the cyclic response `p` under
`0 ≤ q_i ≤ rho < 1`, so the recurrence defining `p` is a determined response
field rather than an arbitrary auxiliary choice.

The finite-period Fourier value

```text
c_n*(rho) = (1 - rho) / ((1 + rho)^3 *
  (1 + 2 * rho * cos (2 * pi / n) + rho^2))
```

is currently recorded as the local uniform candidate. Its global variable-coefficient proof is an open research target in this repository.

## Reproduce

Install the Lean toolchain declared in `lean/lean-toolchain`, then run from `lean/`:

```bash
lake exe cache get
lake build PeriodicGlobalStability ImprovedGlobalStability SharpLocalStability SharpPeriodSix SharpPeriodLimit UniformMode PhysicalGapRigidity InfiniteLimit GaussianSupportingLine GaussianCollisionAffine GaussianCurvature
```

Run the independent exact-rational diagnostics from the repository root:

```bash
python3 verification/verify_sharp_candidate.py
python3 verification/verify_gaussian_ground_state.py
python3 verification/check_gaussian_bridge.py
```

## Files

- `lean/PeriodicCycleCore.lean` contains the arbitrary finite-cycle identities and response-operator bound.
- `lean/PeriodicGlobalStability.lean` contains the nonnegative cycle-excess theorem, the arbitrary finite-cycle global rigidity theorem, and the `ZMod n` wrapper.
- `lean/SharpLocalStability.lean` contains the four-cycle local sharp spectrum and exact quadratic forms.
- `lean/SharpPeriodSix.lean` contains the six-cycle local sharp spectrum.
- `lean/PhysicalGapRigidity.lean` contains the exponential secant estimate and its physical-gap transfer.
- `lean/InfiniteLimit.lean` contains the period-independent limit-transfer theorem.
- `lean/GaussianSupportingLine.lean` contains the finite supporting-line summation engine.
- `lean/GaussianCollisionAffine.lean` contains the collision-closure affine density reduction.
- `lean/SharpPeriodLimit.lean` contains the exact cosine limit giving the infinite-period uniform coefficient.
- `lean/UniformMode.lean` contains the finite-cycle uniform-mode quadratic identity.
- `lean/GaussianCurvature.lean` contains the Gaussian derivative and both the convenient and sharp short-pair curvature proofs.
- `verification/verify_sharp_candidate.py` performs exact `Fraction` checks for periods 4, 6, 8, and 10.
- `verification/verify_gaussian_ground_state.py` checks the rational Gaussian tangent, curvature, and threshold certificates used by the research manuscript.
- `verification/check_gaussian_bridge.py` reproduces the Gaussian four-site energy decrease, checks the separate exponential cycle excess on the same gap pattern, and sweeps five values of `kappa`.
- `report/alternating_chain_sharp_stability_report.md` records the statement, proof scope, diagnostics, and limitations.
- `report/further_research.md` records the new bridges and the remaining analytic obligations.

The Lean files contain no `sorry`, `admit`, or user-added axioms. The verified declarations depend only on Lean's standard foundational axioms reported by `#print axioms`.
