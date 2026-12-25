"""Finite checks for R40. Run with Python 3.10+ and assertions."""
from itertools import combinations, permutations, product


def check_diagonal():
    count = 0
    for first, second0, second1 in product(range(4), repeat=3):
        y0 = 1 ^ (first & 1)
        second = (second0, second1)[y0]
        row = first ^ y0
        y1 = 1 ^ (second >> 1) ^ ((row >> 1) & second)
        matrix = row, second ^ (y1 << 1)
        outputs = {tuple((r & x).bit_count() % 2 for r in matrix) for x in range(4)}
        assert len(outputs) == 4
        count += len(outputs)
    return count


def check_order():
    # Three rows. Each row may depend on mixed x_j*y_k terms for a
    # prescribed set of k. Full-cube samples make this set necessary.
    count = 0
    for needs in product(range(8), repeat=3):
        placed = 0
        while True:
            for i, deps in enumerate(needs):
                if not (placed >> i) & 1 and not (deps & ~placed):
                    placed |= 1 << i
                    break
            else:
                break
        fits = any(all(not (needs[i] & sum(1 << k for k in order[j:]))
                       for j, i in enumerate(order)) for order in permutations(range(3)))
        assert fits == (placed == 7)
        count += 1
    return count


def check_erasures():
    # A [7,3,4] simplex code, with each nonzero vector as one column.
    count = 0
    for size in range(4):
        for erased in combinations(range(1, 8), size):
            span = {0}
            for col in range(1, 8):
                if col not in erased:
                    span |= {x ^ col for x in span}
            assert len(span) == 8
            count += 1
    return count


if __name__ == "__main__":
    print("R40 diagonal orders erasures", check_diagonal(), check_order(), check_erasures())
