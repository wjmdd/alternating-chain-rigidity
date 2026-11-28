"""Exact rational diagnostics for the periodic-chain bounds.

The script checks periods 4, 6, 8, and 10 with exact rational arithmetic.  The
Lean files prove the period-independent global estimate and the sharp uniform
four- and six-cycle spectral theorems.  The sharper finite-period Fourier
constant remains a separate statement.
"""

from fractions import Fraction
from random import Random


def solve(matrix, rhs):
    augmented = [row[:] + [value] for row, value in zip(matrix, rhs)]
    n = len(rhs)
    for col in range(n):
        pivot = next(row for row in range(col, n) if augmented[row][col])
        augmented[col], augmented[pivot] = augmented[pivot], augmented[col]
        divisor = augmented[col][col]
        augmented[col] = [value / divisor for value in augmented[col]]
        for row in range(n):
            if row == col:
                continue
            factor = augmented[row][col]
            augmented[row] = [x - factor * y for x, y in zip(augmented[row], augmented[col])]
    return [augmented[row][-1] for row in range(n)]


def periodic_values(q):
    one = Fraction(1)
    t = [(one - value) / (one + value) for value in q]
    n = len(q)
    matrix = [[Fraction(int(row == col)) for col in range(n)] for row in range(n)]
    for row in range(n):
        matrix[row][(row + 1) % n] += q[row]
    p = solve(matrix, [one - value for value in q])
    r = [t[i] - p[(i + 1) % n] for i in range(n)]
    return t, p, r


def check_period(q):
    one = Fraction(1)
    n = len(q)
    rho = max(q)
    t, p, r = periodic_values(q)
    energy = sum(t[i] - p[i] for i in range(n))
    variation = sum((q[i] - q[(i + 1) % n]) ** 2 for i in range(n))
    identity_rhs = sum(
        t[i] * (p[i] - p[(i + 1) % n]) ** 2 for i in range(n)
    ) / 4
    identity_from_r = sum((one - q[i] ** 2) * r[i] ** 2 for i in range(n)) / 4
    variation_from_r = sum(
        ((one + q[i]) * (one + q[(i + 1) % n]) *
         (r[i] + q[(i + 1) % n] * r[(i + 1) % n])) ** 2
        for i in range(n)
    ) / 4
    sharp_candidate = (one - rho) / ((one + rho) ** 3 * (one + rho * rho))
    margin = energy - sharp_candidate * variation
    assert energy == identity_rhs
    assert energy == identity_from_r
    assert variation == variation_from_r
    return margin, energy / variation if variation else None


def check_six_cycle_spectral(rng, q):
    values = [Fraction(rng.randrange(-100, 101), 100) for _ in range(5)]
    values.append(-sum(values))
    lhs = sum((values[i] + q * values[(i + 1) % 6]) ** 2 for i in range(6))
    rhs = (1 + q + q * q) * sum(value * value for value in values)
    assert lhs <= rhs


def main():
    rng = Random(20261128)
    margins = []
    ratios = []
    period_checks = {}
    for n in (4, 6, 8, 10):
        period_checks[n] = 0
        for _ in range(1125):
            q = [Fraction(rng.randrange(0, 100), 100) for _ in range(n)]
            margin, ratio = check_period(q)
            margins.append(margin)
            if ratio is not None:
                ratios.append(ratio)
            period_checks[n] += 1
    for _ in range(2000):
        q = Fraction(rng.randrange(0, 100), 100)
        check_six_cycle_spectral(rng, q)
    print("periodic exact checks:", period_checks)
    print("smallest sharp-candidate margin:", min(margins))
    print("smallest observed G/V:", min(ratios))
    print("six-cycle exact spectral checks:", 2000)


if __name__ == "__main__":
    main()
