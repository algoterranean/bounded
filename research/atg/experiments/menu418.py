"""Finite checks of exact dense search under arbitrary promise-gap answers."""
from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(418)
paths=0
for n in range(1,5):
    C=1<<n; delta=F(1,16*(n+1)); grid=[j*delta for j in range(16*(n+1)+1)]
    tables=range(1<<C) if n<=3 else [rng.getrandbits(C) for _ in range(150)]
    for bits in tables:
        if bits.bit_count()*2<C: continue
        def alpha(p):
            l=int(p or "0",2)*(1<<(n-len(p)));w=1<<(n-len(p))
            return F(((bits>>l)&((1<<w)-1)).bit_count(),w)
        def extrema(a): # all answers outside ambiguity fixed; choose minimum and maximum possible estimated accept threshold
            # forced yes if a>=t+delta; forced no if a<=t-delta
            lo=max([t for t in grid if a>=t+delta] or [F(0)])
            hi=max([t for t in grid if a>t-delta] or [F(0)])
            assert abs(a-lo)<=2*delta and abs(a-hi)<=2*delta
            return lo,hi
        pref={""}
        for depth in range(n):
            nex=set()
            for p in pref:
                a,b=extrema(alpha(p+"0")),extrema(alpha(p+"1"))
                # If either branch could be chosen, include it.
                for bit,legal in (("0",a[1]>=b[0]),("1",b[1]>=a[0])):
                    if legal:
                        z=p+bit;assert alpha(z)>=alpha(p)-4*delta
                        nex.add(z)
            pref=nex
        assert all(alpha(p)==1 for p in pref);paths+=len(pref)
menus=0
for n in range(1,6):
    C=1<<n
    for B in range(C):
        for _ in range(10):
            hidden=set(rng.sample(range(C),B));menu=range(B+1)
            assert any(x not in hidden for x in menu)
            menus+=1
print("PI195 dense promise-gap selected paths",paths,"finite cardinality menus",menus)

# Exact padded inverse-vector, including noninjective functions and extra length bits.
inverse_checks=0
for n in range(1,6):
    C=1<<n; K=3
    for rep in range(20):
        f=[rng.randrange(C) for _ in range(C)]
        for L in (K*n,K*n+1,K*n+2):
            def g(a):
                nn=len(a)//K
                y=int(a[:nn],2); j=int(a[nn:2*nn],2)
                w=next((x for x,v in enumerate(f) if v==y),None)
                return 0 if w is None or j>=nn else int(format(w,f"0{nn}b")[j])
            for y in set(f):
                x=int("".join(str(g(format(y,f"0{n}b")+format(j,f"0{n}b")+"0"*(L-2*n))) for j in range(n)),2)
                assert f[x]==y and x==f.index(y);inverse_checks+=1
print("PI195 padded canonical inverse-vector",inverse_checks)
