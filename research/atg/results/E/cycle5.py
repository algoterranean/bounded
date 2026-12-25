"""Finite E5 controls. Run with assertions enabled."""
from fractions import Fraction
from itertools import product
from math import factorial
from random import Random


def mass(n, a, b):
    z = n - a - b
    return Fraction(factorial(n), factorial(a)*factorial(b)*factorial(z)*4**(a+b)*2**z)


def margins():
    for d in range(2, 32):
        for a in range(1, d):
            for b in range(1, d-a+1):
                assert mass(d-1,a-1,b-1) / mass(d,a,b) == Fraction(8*a*b,d*(d-a-b+1))


def encoding():
    # h=1. Four matrix coordinates. Verify all 108 promised instances.
    count = 0
    for cells in product(('00','10','01','11'),repeat=4):
        if cells.count('11') != 1:
            continue
        clauses = [[-4],[-6],[-7],[-8],[3,5],[-3,-5],[-3,-1],[-5,1]]
        for i, side in product(range(2), repeat=2):
            row = [2 if i==0 else -2]
            for j in range(2):
                v = int(cells[2*i+j][side])
                row.extend([4+2*j-v,7+v])
            assert sum(map(abs,row)) == 26
            clauses.append(row)
        valid = [s for s in product(range(2), repeat=8)
                 if all(any(s[abs(x)-1]==(x>0) for x in row) for row in clauses)]
        assert len(valid)==1 and valid[0][0]==cells.index('11')%2
        count += 1
    assert count == 108


def traces():
    rng = Random(5)
    for _ in range(500):
        p = 0
        visits = [[] for _ in range(8)]
        head = 0
        for t in range(100):
            visits[head].append((p, rng.randrange(3)))
            p = max(0,min(12,p+rng.randrange(-1,2)))
            head = max(0,min(7,head+rng.randrange(-1,2)))
        for seq in visits:
            versions = []
            old = 0
            for pos, x in seq:
                if versions:
                    versions[-1].append(pos)
                if x != old:
                    versions.append([pos])
                old = x
            changespan = sum(max(v)-min(v) for v in versions)
            accessspan = sum(abs(a-b) for (a,_),(b,_) in zip(seq,seq[1:]))
            fetches = 0
            for u in range(12):
                dirty = None
                old = 0
                for pos, x in seq:
                    side = pos>u
                    if dirty is not None and dirty != side:
                        fetches += 1
                        dirty = None
                    if old != x:
                        dirty = side
                    old = x
            assert fetches == changespan <= accessspan <= 99


if __name__ == '__main__':
    margins()
    encoding()
    traces()
    print('E5 passed: margins through 31, 108 promised formulas, 500 walks')
