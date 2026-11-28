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
lake build PeriodicGlobalStability ImprovedGlobalStability SharpLocalStability SharpPeriodSix
```

Run the independent exact-rational diagnostics from the repository root:

```bash
python3 verification/verify_sharp_candidate.py
```

## Files

- `lean/PeriodicCycleCore.lean` contains the arbitrary finite-cycle identities and response-operator bound.
- `lean/PeriodicGlobalStability.lean` contains the arbitrary finite-cycle global rigidity theorem and the `ZMod n` wrapper.
- `lean/SharpLocalStability.lean` contains the four-cycle local sharp spectrum and exact quadratic forms.
- `lean/SharpPeriodSix.lean` contains the six-cycle local sharp spectrum.
- `verification/verify_sharp_candidate.py` performs exact `Fraction` checks for periods 4, 6, 8, and 10.
- `report/alternating_chain_sharp_stability_report.md` records the statement, proof scope, diagnostics, and limitations.

The Lean files contain no `sorry`, `admit`, or user-added axioms. The verified declarations depend only on Lean's standard foundational axioms reported by `#print axioms`.
