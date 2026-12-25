"""G32 finite controls. Run python3 -B results/G/cycle32.py from atg."""
import sys
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"baseline"/"Track_A"))
from checks import V, cnf, pair, run, table, W


def formula(x, pad8=0, pad11=0):
    clauses = []
    for j, u in enumerate(x):
        a = (2*j+1)*(1 if u == '1' else -1)
        b = 2*j+2
        clauses.extend([[a, b], [-a, -b]])
    return cnf(clauses + [[1, -1]]*pad8 + [[1, -1, 1]]*pad11)


def scan(s, i, a, b):
    # 5 modes, each with 7 prefix states for tokens of length 3.
    # Extra states 35 and 36 append x and consume the first bit of token 100.
    if i == 0:
        return 0, a, b, 2, 1, 1, 0
    if i == 3:
        return 37, a, b, 1, 1, 1, 0
    if s >= 35:
        return 3*7+2, a, b, 2, 1, 1, s-34
    mode, pre = divmod(s, 7)
    code = 2*(pre+1)+(i-1)
    out = 0
    if code < 8:
        dest = mode*7+code-1
    elif code-8 in (2, 3):
        pos = code-8 == 2
        if mode == 0:
            dest = 7*(1+pos)
        elif mode <= 2:
            dest, out = (34+mode, 1) if pos else (37, 0)
        else:
            dest = 28 if mode == 3 else 0
    else:
        dest = mode*7
    return dest, a, b, 2, 1, 1, out


def controls():
    assert __debug__
    e = table(37, scan)
    fibers = scans = shifts = 0
    for r in range(1, 6):
        for bits in product("01", repeat=r):
            x = ''.join(bits)
            f = formula(x)
            assert len(f) == 12*r*r+42*r
            if r <= 3:
                sols = [u for u in range(4**r) if V(f,format(u, f'0{2*r}b'))]
                assert len(sols) == 2**r
                for d in range(4**r):
                    weight = sum(((d >> (2*i)) ^ (d >> (2*i+1)) ^ int(bit)) & 1
                                 for i, bit in enumerate(x[::-1]))
                    assert weight == min((u^d).bit_count() for u in sols)
                    fibers += 1
            for p, q in [(0,0), (1,0), (0,1), (2,3)]:
                f = formula(x,p,q)
                ok, y, t = run(e, f)
                assert ok and t <= len(f)+2 and y == ''.join('0'+v for v in x)
                assert V(f,y) and not W(e,pair(f,''.join('1'+str(1-int(v)) for v in x)))
                scans += 1
    # Joint avoidance of the 7 formula-dependent drafts P^j x + b,
    # with P^j every nonzero cyclic shift on 8 positions.
    for b in range(256):
        def good(x):
            return all((x ^ b ^ (((x << j) | (x >> (8-j))) & 255)).bit_count() > 1
                       for j in range(1,8))
        assert any(good(x) for x in range(256))
        shifts += 1
    print("G32 finite controls", fibers, scans, shifts)


if __name__ == "__main__":
    controls()
