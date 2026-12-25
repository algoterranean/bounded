"""Serialized v1 controls. Run python3 -B results/E/cycle32.py from atg."""
import sys
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"baseline"/"Track_A"))
import checks as v

blocks = ("000010100101011100101001", "000011100101010100101001")
assert blocks == (v.cnf([[1, -1]]), v.cnf([[-1, 1]]))
assert [w[5] for w in blocks] == ["0", "1"]


def compile_table(q, size, data):
    def step(s, c, a, b):
        if s == c == 0:
            return 1, a, b, 2, 1, 1, 0
        if s and c in (1, 2):
            dest, x, y, i, j = data(s, c-1, a, b)
            return dest, x, y, 2, i, j, 0
        return q+1, a, b, 1, 1, 1, 0
    e = v.table(q, step)
    k, rows = v.read_table(e)
    assert k == q and len(e) == size and len(rows) == 36*q
    for s, c, a, b in product(range(q), range(4), range(3), range(3)):
        assert rows[36*s+9*c+3*a+b] == step(s, c, a, b)
    return e, k, rows


def trace(machine, bits, reference=False):
    e, q, rows = machine
    F = "".join(blocks[b] for b in bits)
    n = len(F)
    assert v.V(F, "1" if n else "")
    if reference:
        assert v.run(e, F) == (False, "", n+2)
    A, B = {}, {}
    s = i = j = k = 0
    tape = [0]+[1+int(c) for c in F]+[3]
    for t in range(n+3):
        assert i == min(t, n+1)
        yield s, j, k, A, B
        if t == n+2:
            break
        assert s < q
        s, x, y, di, dj, dk, out = rows[36*s+9*tape[i]+3*A.get(j, 0)+B.get(k, 0)]
        assert not out
        A[j], B[k] = x, y
        i, j, k = min(n+1, max(0, i+di-1)), max(0, j+dj-1), max(0, k+dk-1)
    assert s == q+1 and t <= (n+2)**2


def parity(s, bit, a, b):
    p, r = divmod(s-1, 24)
    return 1+24*(p ^ (bit*(r == 5)))+(r+1)%24, a, b, 1, 1


def count(s, bit, a, b):
    return 1+s%24, a, b, 1+(s == 6 and bit), 1


def simple():
    P = compile_table(49, 31802, parity)
    C = compile_table(25, 15326, count)
    # Logical strings are finite sets. Trim trailing zeroes, then choose x
    # independently. Numeric length of a marked word includes its final 1.
    for length in range(6):
        for X in product(range(2), repeat=length):
            if X and not X[-1]:
                continue
            prefix = [sum(X[:i])%2 for i in range(length+1)]
            for x in range(8):
                word = (X+(0,)*x)[:x]
                F = "".join(blocks[b] for b in word)
                Y = v.pair(F, "1" if x else "")+"1"
                assert len(Y) == 48*x+2+(x > 0) and Y.index("0") == len(F)
                assert Y[len(F)+1:2*len(F)+1] == F
                assert v.W(P[0], Y[:-1])
                for t, (s, *_) in enumerate(trace(P, word)):
                    if 1 <= t <= len(F)+1 and t%24 == 1:
                        assert s == 1+24*prefix[min(length, (t-1)//24)]
    cases = 0
    for l in range(9):
        for bits in product(range(2), repeat=l):
            for machine in (P, C):
                for t, (s, j, k, A, B) in enumerate(trace(machine, bits, l <= 3)):
                    assert not k and not any(A.values()) and not any(B.values())
                    if 1 <= t <= 24*l+1:
                        i, r = divmod(t-1, 24)
                        total = sum(bits[:i+(r >= 6)])
                        if machine is P:
                            assert (s, j) == (1+r+24*(total%2), 0)
                        else:
                            assert (s, j) == (1+r, total)
                    elif not t:
                        assert (s, j) == (0, 0)
                    else:
                        assert j == (0 if machine is P else sum(bits))
            cases += 1
    return cases


# Decoder state stores data bits already collected from the present opcode.
states = [(f, m, h, r, v0) for f, m, h in product(range(2), repeat=3)
          for r in range(96) for v0 in range(1 << ((r+18)//24))]
index = {state: i+1 for i, state in enumerate(states)}
assert len(states) == 5040


def interpreter(s, bit, a, b):
    f, m, h, r, op = states[s-1]
    if r%24 == 5:
        op = 2*op+bit
    x, y = (b, a) if f else (a, b)
    i = j = 1
    if r == 95:
        if op <= 1:
            x, i = op+1, 2
        elif op == 2:
            i = 0
        elif op <= 4:
            m = h = op-3
        elif op <= 6:
            if op == 6:
                h = (h & (x == 2)) if m else (h | (x == 2))
            i = 2
        elif op == 7:
            y, j = h+1, 2
        elif op == 8:
            j = 0
        elif op == 9:
            f ^= 1
        else:
            return 5042, a, b, 1, 1
        op = 0
    dest = index[f, m, h, (r+1)%96, op]
    return (dest, y, x, j, i) if states[s-1][0] else (dest, x, y, i, j)


def heap(machine, a, G, I, reference):
    g, d = 2*a, max(a-1, 0)
    commands = [0]*a + list(I) + [2]*g
    expected = [0]*a + list(I)
    layers = [expected.copy()]
    for z in range(d):
        p = a-1-z
        for u in range(g):
            commands.append(3+(G[p-1] if p == u else 0))
            selected = (2*p, 2*p+1) if p == u else (u,)
            commands.extend(5+int(v0 in selected) for v0 in range(g))
            commands.extend([2]*g+[7])
        commands.extend([8]*g+[9])
        expected[p] = int((all if G[p-1] else any)(expected[2*p:2*p+2]))
        layers.append(expected.copy())
    H = g*(2*g+2)+g+1
    assert len(commands) == 2*g+d*H
    bits = [int(c) for op in commands for c in format(op, '04b')]
    seen = 0
    for t, (s, j, k, A, B) in enumerate(trace(machine, bits, reference)):
        if 1 <= t <= 96*len(commands)+1:
            f, _, _, r, _ = states[s-1]
            assert r == (t-1)%96 and max(j,k) <= g
            if t == 1+96*(2*g+seen*H):
                assert j == k == 0 and f == seen%2
                assert [(B if f else A)[u]-1 for u in range(g)] == layers[seen]
                seen += 1
    assert seen == d+1


if __name__ == "__main__":
    cases = simple()
    M = compile_table(5041, 4541942, interpreter)
    tests = 0
    for a in range(4):
        for bits in product(range(2), repeat=max(0, a-1)+a):
            i = max(a-1, 0)
            heap(M, a, bits[:i], bits[i:], not any(bits))
            tests += 1
    print("E32 checked", cases, "parity and counter words and", tests, "heap evaluations")
