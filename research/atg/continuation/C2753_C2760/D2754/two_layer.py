"""Actual native CNF two-layer Avoid diagnostic (toy exhaustive outer table)."""
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(BASE/'C2745_C2752/D2746'),str(BASE/'C2737_C2744/D2738')]
from parameterized import omission_cnf,eval_c,actual_word,CNF
import native_prefix as R
Q=R.S.ctx["Q"]

def marked(v,n):
    return bytes(Q.mark(tuple(int(v[i]) for i in range(1,n+1))))
def check(raw,cand):
    return cand is not None and bool(Q.val(raw,cand))
def witness(f,bits):
    return marked(f.extend(bits),f.n)
def outer_cnf(m,flags):
    # Toy materialization of H(y). General construction is the polynomial
    # ordinary machine-to-circuit compiler for the fixed g; no truth-table
    # enumeration required for the exterior theorem.
    f=CNF(m)
    clauses=[]
    for y in range(1<<m):
        if flags[y]: clauses.append(f.all([i+1 if y>>i&1 else -(i+1) for i in range(m)]))
    f.rows.append((f.any(clauses),))
    return f
def extract(cand,m):
    # Historical marked bit assignment: last byte marker; first m little-endian data.
    return sum(int(cand[i])<<i for i in range(m))
def main():
    C=(2,[(0,1),(0,0),(1,1)],(0,1,2));a=C[0];m=len(C[2]);cap=1<<m
    F=[omission_cnf(C,y) for y in range(cap)];raw=[f.marked() for f in F]
    orig={actual_word(C,s):s for s in range(1<<a)}
    assert all(eval_c(C,s)==actual_word(C,s) for s in range(1<<a))
    valid_w={y:witness(F[y],s) for y,s in orig.items()}
    assert all(check(raw[y],p) for y,p in valid_w.items())
    for y in range(cap):
        for s in range(1<<a):
            assert check(raw[y],witness(F[y],s))==(y==actual_word(C,s))
    checks=0
    for inner_fail,outer_fail in [(False,False),(True,False),(False,True)]:
        # Fixed finite lookup solver for each toy case: one function on raw
        # formulas, not distinct oracles for the two levels.
        table={raw[y]:valid_w[y] for y in orig if not inner_fail}
        def g(w):return table.get(w)
        flags=[not check(raw[y],g(raw[y])) for y in range(cap)]
        O=outer_cnf(m,flags);oraw=O.marked()
        for y in range(cap):
            assert check(oraw,witness(O,y))==flags[y]
            checks+=1
        missing=next(y for y in range(cap) if y not in orig)
        assert flags[missing] and check(oraw,witness(O,missing))
        # Actual old raw grammar prevents aliasing the outer row with an
        # inner formula; table defines the same fixed g on both layers.
        assert oraw not in raw
        if not outer_fail:
            target=next(y for y in range(cap) if flags[y])
            if inner_fail:target=next(iter(orig))
            table[oraw]=witness(O,target)
        cand=g(oraw)
        if not check(oraw,cand):
            assert outer_fail
            print("Outer failure: actual tester satisfiable, rejected candidate, known satisfying y",missing)
        else:
            y=extract(cand,m)
            assert flags[y]
            if y in orig:
                assert inner_fail and check(raw[y],valid_w[y]) and not check(raw[y],g(raw[y]))
                print("Inner failure: false missing y",y,"actual seed",orig[y],"old Val accepts true witness")
            else:
                print("Actual Avoid success: omitted y",y)
    print("PASS 32 inner historical Val checks, %d outer historical Val checks and three exact source branches."%checks)
    # Finite literal candidate portfolio. Each candidate misses some
    # satisfiable targets; the finite union verifies all actual positives.
    solvers=[{raw[y]:w for j,(y,w) in enumerate(valid_w.items()) if j%2==i} for i in range(2)]
    pchecks=0
    for y in range(cap):
        p=next((tab.get(raw[y]) for tab in solvers if check(raw[y],tab.get(raw[y]))),None)
        assert check(raw[y],p)==(y in orig);pchecks+=1
    print("Actual finite candidate portfolio verified",pchecks,"native raw targets.")
if __name__=='__main__':main()
