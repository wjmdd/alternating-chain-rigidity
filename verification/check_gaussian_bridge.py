"""Independent diagnostic separating the Gaussian energy from the cycle excess.

The Gaussian configuration is the four-site deformation used in the upstream
counterexample.  The response excess below is computed from the different
recurrence used by the exponential rigidity theorem.  The script is a
diagnostic, not a replacement for the Lean theorems.
"""

from math import ceil, exp, fsum


def solve(matrix, rhs):
    matrix = [row[:] + [value] for row, value in zip(matrix, rhs)]
    size = len(rhs)
    for column in range(size):
        pivot = max(range(column, size), key=lambda row: abs(matrix[row][column]))
        matrix[column], matrix[pivot] = matrix[pivot], matrix[column]
        divisor = matrix[column][column]
        matrix[column] = [value / divisor for value in matrix[column]]
        for row in range(size):
            if row == column:
                continue
            factor = matrix[row][column]
            matrix[row] = [x - factor * y for x, y in zip(matrix[row], matrix[column])]
    return [matrix[row][-1] for row in range(size)]


def exponential_response_values(gaps, kappa=1.0):
    q = [exp(-kappa * gap) for gap in gaps]
    t = [(1.0 - value) / (1.0 + value) for value in q]
    size = len(q)
    matrix = [[float(row == column) for column in range(size)] for row in range(size)]
    for row in range(size):
        matrix[row][(row + 1) % size] += q[row]
    p = solve(matrix, [1.0 - value for value in q])
    excess = sum(t[row] - p[row] for row in range(size))
    variation = sum((q[row] - q[(row + 1) % size]) ** 2 for row in range(size))
    return excess, variation


def exponential_response_excess(gaps, kappa=1.0):
    return exponential_response_values(gaps, kappa)[0]


def gaussian_energy(points, period, parameter=0.25):
    charges = [(-1) ** index for index in range(len(points))]
    copies = ceil(12.0 / period) + 1
    total = fsum(
        charges[i] * charges[j] * exp(-parameter * (points[i] - points[j] - period * copy) ** 2)
        for copy in range(-copies, copies + 1)
        for i in range(len(points))
        for j in range(len(points))
        if copy != 0 or i != j
    )
    return -total / len(points)


def main():
    uniform = [0.0, 1.0, 2.0, 3.0]
    displaced = [0.0, 1.5, 2.0, 2.5]
    period = 4.0
    uniform_energy = gaussian_energy(uniform, period)
    displaced_energy = gaussian_energy(displaced, period)
    response_excess = exponential_response_excess([1.5, 0.5, 0.5, 1.5])
    assert displaced_energy < uniform_energy
    assert response_excess > 0.0
    print(f"Gaussian uniform energy:   {uniform_energy:.15f}")
    print(f"Gaussian displaced energy: {displaced_energy:.15f}")
    print(f"Gaussian energy change:    {displaced_energy - uniform_energy:.15f}")
    print(f"Exponential cycle excess:  {response_excess:.15f}")
    print("Response sweep (kappa, G, V, G/V, c4):")
    for kappa in (0.1, 0.5, 1.0, 2.0, 5.0):
        excess, variation = exponential_response_values(
            [1.5, 0.5, 0.5, 1.5], kappa
        )
        rho = exp(-kappa / 2.0)
        candidate = (1.0 - rho) / ((1.0 + rho) ** 3 * (1.0 + rho * rho))
        assert excess > 0.0 and excess / variation > candidate
        print(
            f"  {kappa:4.1f} {excess: .8f} {variation: .8f}"
            f" {excess / variation: .8f} {candidate: .8f}"
        )


if __name__ == "__main__":
    main()
