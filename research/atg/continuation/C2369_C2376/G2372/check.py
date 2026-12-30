"""Actual native catalogue trie, self-read sign, exact coefficient/conditioning controls."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Fr
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def raw(t):return Q.mark(N.encode_formula((((t,1),),)))
def compile_catalogue(signs):
    L=len(signs);keys=[tuple(Q.unmark(raw(i))) for i in range(L)]
    prefs=[()];ids={():1}
    for k in keys:
        for size in range(1,len(k)+1):
            z=k[:size]
            if z not in ids:ids[z]=len(prefs)+1;prefs.append(z)
    nm=1+len(prefs);q=nm+L
    rows=[]
    for s in range(q):
        for a in range(4):
            for w in product(range(3),repeat=5):
                move=1;write=list(w);dest=q+1
                if s==0:
                    if a==0:dest=1;move=2
                elif s<nm:
                    pre=prefs[s-1]
                    if a==3 and pre in keys:dest=q if signs[keys.index(pre)] else q+1
                    elif a in (1,2) and pre+(a-1,) in ids:dest=ids[pre+(a-1,)];move=2
                else:
                    write[0]=1+signs[s-nm] # unreachable literal sign metadata
                rows.append(N.Row(dest,tuple(write)+(move,)+(1,)*5))
    E=N.serialize(rows,q,5);ep=N.parse(E,5);assert ep==(q,tuple(rows))
    return E,ep,Q.mark((1,)*2)
def source(E,ep,L):
    q,rows=ep;assert q==E.index(0)
    bits=[]
    for t in range(L):
        a=rows[N.scan_index(q-L+t,0,(0,)*5)].actions[0];assert a in (1,2)
        bits.append(a-1)
    i=next((i for i,b in enumerate(bits) if not b),None)
    return bits,i
def actual(E,ep,u,t):
    F=raw(t);q,rs=ep;rr=Q.unmark(F);M=N.Machine(rr,5,q,lambda s,a,z:rs[N.scan_index(s,a,z)])
    H=[P.snap(M)]
    while M.s<q:M.step();H.append(P.snap(M))
    yes=M.s==q;w=(1,)*(t+1)
    z=Q.packet(P.build(E,rr,H,len(Q.unmark(u)),w if yes else None))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    assert Q.val(F,Q.mark(w)) and bool(Q.qcheck(E,u,F,Q.mark(w),z,ep))==yes
    return yes,len(z)
total=packets=0
for signs in ((0,0,0),(1,0,1),(1,1,0),(1,1,1)):
    E,ep,u=compile_catalogue(signs);bits,t=source(E,ep,len(signs));assert tuple(bits)==signs
    if t is None:t=0
    yes,n=actual(E,ep,u,t);assert yes==bool(signs[t]);total+=n;packets+=1
    print('genuine native metadata signs',signs,'selected actual key',t,'Q passes genuine challenge',yes,'bits',n,flush=True)
print('actual full native trie Q',packets,'bits',total)
# Exact probability of new key outside finite corrected prefix on genuine distinct forced keys.
count=0
for L in range(2,9):
    for C in range(L):
        pats=list(product((0,1),repeat=L-C));hit=0
        for p in pats:
            a=(1,)*C+p
            t=next((i for i,x in enumerate(a) if x==0),None)
            if t is not None:
                assert t>=C and Q.val(raw(t),Q.mark((1,)*(t+1)));hit+=1
            count+=1
        assert Fr(hit,len(pats))==1-Fr(1,2**(L-C))
print('exact corrected-prefix escape patterns',count)
# Source-specific actual two-key output, sound coefficient filter.
F0,F1=raw(0),raw(1)
# Distinct atom eliminated under own correct sign prescription.
Y=lambda u: F1 if not u else F0
assert Y(0)==F1 and Y(1)!=F1
assert Q.val(F1,Q.mark((1,1))) and Q.val(F0,Q.mark((1,)))
coeffchecks=0;support=0
for p in (2,3,5):
    for v in (0,1,2):
        mod=p**(v+2)
        for u in product((0,1),repeat=2):
            # Sound f on actual key F0 and prior mask S (exclude u1=z1=1).
            def ev(z):return (p**v*(1+p*u[0])*z[0]*(1-z[1]))%mod
            # coefficient z0 z1 exactly -(p^v)(1+p u0), stable mod p^(v+1).
            c=(ev((1,1))-ev((1,0))-ev((0,1))+ev((0,0)))%mod
            assert c%(p**(v+1))==(-p**v)%(p**(v+1));coeffchecks+=1
            hit=0
            for z in product((0,1),repeat=2):
                S=not(u[1] and z[1]);Y0=F0 if z[0] and S else F1
                if ev(z):
                    assert S and Y0==F0 and Q.val(Y0,Q.mark((1,)));hit+=1
                support+=1
            assert hit>=1
print('actual source sound coefficient restrictions',coeffchecks,'support evaluations',support)
# Exact influence coupling on a joint output; rare label dependence (mask is full here).
infl=0
for m in range(2,7):
    dom=list(product((0,1),repeat=m+2))
    def out(a):
        # u_0 and u_1 are corrected sign bits.
        rare=all(a[2:])
        flag=a[2] ^ (rare and a[0]) ^ (rare and a[1])
        return F0 if flag else F1
    def flip(a,j):return a[:j]+(1-a[j],)+a[j+1:]
    I=[Fr(sum(out(a)!=out(flip(a,j)) for a in dom),len(dom)) for j in (0,1)]
    base=Fr(sum(out(a)==F0 for a in dom),len(dom))
    for u in product((0,1),repeat=2):
        restricted=Fr(sum(out(u+a[2:])==F0 for a in dom),len(dom))
        assert restricted>=base-I[0]-2*I[1]
        infl+=1
print('exact influence overwrite controls',infl)
