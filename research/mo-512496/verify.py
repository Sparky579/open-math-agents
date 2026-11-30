"""Exact comparisons for MathOverflow 512496. Run with Python 3 and python-flint."""
from itertools import combinations, product

from flint import fmpq, fmpq_mat, fmpz_mat


def generators(n, family):
    """Each involution is a list of its disjoint swaps."""
    result = []
    for i in range(1, n):
        swaps = [(i, i + 1)]
        if family in ('B', 'D'):
            swaps.append((-i, -i - 1))
        result.append(swaps)
    if family == 'B':
        result.append([(1, -1)])
    if family == 'D':
        result.append([(1, -2), (-1, 2)])
    return result


def laplacian(vertices, gens):
    positions = {v: i for i, v in enumerate(vertices)}
    matrix = fmpz_mat(len(vertices), len(vertices))
    for swaps in gens:
        move = dict(swaps)
        move.update((b, a) for a, b in swaps)
        for i, v in enumerate(vertices):
            w = tuple(move.get(x, x) for x in v)
            if w != v:
                matrix[i, i] += 1
                matrix[i, positions[w]] -= 1
    return matrix


def tree_count(matrix):
    m = matrix.nrows() - 1
    return fmpz_mat([[matrix[i, j] for j in range(m)] for i in range(m)]).det()


def quarter(m):
    """The additive exterior square of the path edge Gram matrix gives Q(m)."""
    pairs = list(combinations(range(m - 1), 2))
    def gram(i, j):
        return 2 * int(i == j) - int(abs(i - j) == 1)
    return fmpz_mat(len(pairs), len(pairs), [
        gram(i, k) * (j == l) - gram(j, k) * (i == l)
        + (i == k) * gram(j, l) - (j == k) * gram(i, l)
        for i, j in pairs for k, l in pairs]).det()


def signed_formula(symbols, gens):
    """Evaluate the stabilized determinant identity using rational arithmetic."""
    m = len(symbols)
    N = m * (m - 2)
    singles = laplacian([(x,) for x in symbols], gens)
    pairs = list(product(range(m), repeat=2))
    H = fmpq_mat([[
        (j == l) * singles[i, k] + (i == k) * singles[j, l] + fmpq(1, m*m)
        for k, l in pairs] for i, j in pairs])
    # R contains one tensor incidence vector per ordered pair of swaps in
    # a generator, followed by the two small-orbit indicators.
    columns = []
    for swaps in gens:
        for (a, b), (c, d) in product(swaps, repeat=2):
            columns.append([((symbols[i] == a) - (symbols[i] == b))
                            * ((symbols[j] == c) - (symbols[j] == d))
                            for i, j in pairs])
    columns.append([int(i == j) for i, j in pairs])
    columns.append([int(symbols[i] == -symbols[j]) for i, j in pairs])
    R = fmpq_mat(columns).transpose()
    correction = R.transpose() * H.solve(R)
    for i in range(correction.nrows()):
        sign = -1 if i < len(columns) - 2 else 1
        for j in range(correction.ncols()):
            correction[i, j] = int(i == j) + sign * correction[i, j]
    return H.det() * correction.det() / ((m * tree_count(singles))**2 * N**2)


def main():
    for family, ranks in [('A', range(2, 13)), ('B', range(2, 8)), ('D', range(4, 8))]:
        for n in ranks:
            symbols = list(range(1, n+1))
            if family != 'A':
                symbols += [-x for x in symbols]
            gens = generators(n, family)
            vertices = [(x, y) for x, y in product(symbols, repeat=2) if abs(x) != abs(y)]
            actual = tree_count(laplacian(vertices, gens))
            formula = (fmpq(n, 2) * quarter(n-1) * quarter(n) if family == 'A'
                       else signed_formula(symbols, gens))
            if actual != formula:
                raise ValueError((family, n, actual, formula))
            print(f'{family}  n={n:2d}  trees={actual}', flush=True)


if __name__ == '__main__':
    main()
