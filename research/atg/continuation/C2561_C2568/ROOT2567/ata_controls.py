# Exact tensor-power arithmetic slices of the actual toy local CNF's
# terminal witness projection (uses prior compiled clause controls).
from controls import direct, build_explicit, sat
from math import prod
count=0
for m in range(1,4):
    n=1<<m;T=m+2;cells=m+2
    w=direct(m,T,cells)
    assert sat(build_explicit(m,T,cells),w)
    sym=[2+int(w[(x*(T+1)+T)*cells]) for x in range(n)]
    # Anchor fixes q-1 actual copies; no fabricated value.
    for anchor in sorted(set(sym)):
        x0=sym.index(anchor)
        for q in (1,2,3,5,8,13,32,64):
            B=anchor**(q-1)
            for p in (2,3,5,7):
                for a in sorted({1,2,3,q,max(1,q-1),q+1}):
                    M=p**a
                    r0,r1=(2*B)%M,(3*B)%M
                    v=int(p==anchor) # anchors are 2 or 3, prime
                    assert (r0==r1)==(a<=(q-1)*v)
                    for x in range(n):
                        literal=prod(sym[i] for i in [x]+[x0]*(q-1))
                        assert literal==sym[x]*B
                        if r0!=r1: assert (literal%M==r1)==(sym[x]==3)
                        count+=1
print(f"Actual terminal-witness tensor power residue checks: {count}")
