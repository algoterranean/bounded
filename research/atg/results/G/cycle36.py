"""Run from atg using python3 -B results/G/cycle36.py."""
from itertools import product, permutations
from collections import Counter
from cycle32 import V, cnf, formula, run, scan, table


def routed(x, names):
    r = len(x)
    clauses, y = [], [0]*(2*r)
    for i, v in enumerate(x):
        a, b = names[2*i:2*i+2]
        u = a if v else -a
        c, d = 2*r+1-a, 2*r+1-b
        clauses.extend([[u,b], [-u,-b], [c,-c], [d,-d]])
        y[b-1] = v
    return cnf(clauses), ''.join(map(str, y))


def main():
    fibers = scanned = collisions = covering = 0
    e = table(37, scan)
    for r in range(1, 4):
        for x in product(range(2), repeat=r):
            raw = ''.join(map(str, x))
            f = formula(raw)
            ok, y, t = run(e, f)
            assert ok and t <= len(f)+2 and V(f, y)
            scanned += 1
            if r > 2:
                continue
            for names in permutations(range(1,2*r+1)):
                f, y = routed(x, names)
                assert len(f) == 24*r*r+84*r and V(f,y)
                words = list(product(range(2), repeat=2*r))
                solutions = [z for z in words if V(f, ''.join(map(str,z)))]
                assert len(solutions) == 2**r
                for w in words:
                    wt = sum(x[i] ^ w[names[2*i]-1] ^ w[names[2*i+1]-1] for i in range(r))
                    assert wt == min(sum(a != b for a,b in zip(w,z)) for z in solutions)
                    fibers += 1
    # All nonlinear and linear residual maps on two bits.
    for mapping in product(range(4), repeat=4):
        counts = Counter(mapping)
        for j in range(3):
            volume = sum(y.bit_count() <= j for y in range(4))
            hits = sum(y.bit_count() <= j for y in mapping)
            assert hits**2 <= volume * sum(v*v for v in counts.values())
            collisions += 1
    # A [7,4] Hamming code covers with radius one. Split into groups of 4.
    def syndrome(y):
        s = 0
        for i in range(7):
            if (y >> i) & 1:
                s ^= i+1
        return s
    centers = [x for x in range(128) if syndrome(x) == 0]
    assert len(centers) == 16
    best = [7]*128
    for j in range(0,16,4):
        residues = []
        for x in range(128):
            z = min((x ^ c for c in centers[j:j+4]), key=int.bit_count)
            best[x] = min(best[x],z.bit_count())
            residues.append(z)
            covering += 1
        assert max(Counter(residues).values()) <= 4
    assert max(best) == 1
    print("G36 finite controls", fibers, scanned, collisions, covering)


if __name__ == "__main__":
    main()
