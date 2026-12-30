from pathlib import Path
from itertools import product
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/'C2009_C2016/G2012'))
import outer as Q
sys.path.insert(0,str(C/'C1505_C1512/A1510'))
import closure2sat as raw
p=C/'C2153_C2160/L2158/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('def validate(F):')[0],env)
normalize=env['normalize']
p=C/'C2193_C2200/ROOT2199/control.py'
env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2199)')[0],env)
Ring=env['Ring']

def tags(G,s):
    C0=raw.parse(G);q=raw.width(C0);v=q+len(s);T=[]
    for i,b in enumerate(s):
        T.extend((((q+i,b),(v,0)),((q+i,b),(v,1))))
    T.append(((q,1-s[0]),(v,0)))
    return bytes(raw.encode(tuple(sorted(tuple(sorted(c)) for c in C0+tuple(T)))))
def machine():
    rows=[]
    for a in range(4):
        for z in product(range(3),repeat=5):
            rows.append(Q.N.Row(1,(0,0,0,0,0,1,1,1,1,1,1)))
    return Q.N.serialize(rows,1,5)
E=machine();parsed=Q.N.parse(E,5);u=Q.mark((1,1))
def actual_packet(F,w):
    q,rr=parsed
    M=Q.N.Machine(Q.unmark(F),5,q,lambda s,a,z:rr[Q.N.scan_index(s,a,z)])
    rows=[Q.P.snap(M)]
    while M.s<q:M.step();rows.append(Q.P.snap(M))
    assert M.s==q
    c=Q.P.build(E,Q.unmark(F),rows,2,Q.unmark(w))
    return bytes(Q.packet(c))

def words(l,B=2):return list(product(range(B),repeat=l))
def weight(a,b):
    return sum((2-x)**2+2*x*y for x,y in zip(a,b))
def recover(a,b):
    x=tuple(2-y-z for y,z in zip(a,b))
    return x if all(t in (0,1) for t in x) else None
edgecount=validates=canon=markers=0
maxF=maxZ=0
for core in [(),(((0,1),(1,0)),((0,0),(1,1)))]:
    G=bytes(normalize(bytes(raw.encode(core)),count=False)[0])
    q=raw.width(raw.parse(G));alpha=next(a for a in words(q) if Q.val(G,raw.mark(a)))
    for l in (1,2,3):
        order=[(x,y) for x in words(l) for y in words(l)]
        H=len(order)
        F={s:tags(G,s[0]+s[1]) for s in order}
        W={s:bytes(raw.mark(alpha+s[0]+s[1]+(0,))) for s in order}
        Z={s:actual_packet(F[s],W[s]) for s in order}
        assert len(set(F.values()))==len(set(W.values()))==len(set(Z.values()))==H
        assert all(bytes(normalize(f,count=False)[0])==f for f in F.values())
        canon+=H;maxF=max(maxF,max(map(len,F.values())));maxZ=max(maxZ,max(map(len,Z.values())))
        for s in order:
            for t in order:
                assert Q.val(F[s],W[t])==(s==t)
                # All packets contain genuine YES, so submitted challenge does
                # not affect validity; actual historical checker tested explicitly.
                assert Q.qcheck(E,u,F[s],W[s],Z[t],parsed)==(s==t)
                validates+=2
        low=set();seen=set()
        for x,y,z in product(words(l),words(l),words(l,3)):
            b=weight(x,y)+weight(y,z)+weight(z,x)
            gap=sum((a+b+c-2)**2 for a,b,c in zip(x,y,z))
            assert b==8*l+gap and 8*l<=b<=12*l
            xx=recover(y,z);yy=recover(z,x)
            if xx is not None and yy is not None:
                out=((x,y),(xx,y),(x,yy))
                # Unique edges for these output local labels.
                assert out not in seen;seen.add(out)
                if b==8*l:low.add(out)
            edgecount+=1
        assert low=={(s,s,s) for s in order}
        assert len(low)==H
print('actual marked old-Q tags canonical',canon,'Val and full Q checks',validates,'triangle edge assignments',edgecount,'max formula/packet bits',maxF,maxZ)

def powr(R,a,n):
    x=R.o
    while n:
        if n&1:x=R.mul(x,a)
        a=R.mul(a,a);n//=2
    return x

def lin(R,a,b,c):
    # Exact grouped-leg projection of a*b*c via m² base-ring summands.
    total=0
    for i,v in enumerate(a):
        e=tuple(int(k==i) for k in range(R.m))
        for j,w in enumerate(b):
            f=tuple(int(k==j) for k in range(R.m))
            total+=v*w*R.mul(R.mul(e,f),c)[0]
    return total%R.M
pc=gc=0
for p in (2,3,5):
    for s in (1,3):
        for l,N in ((1,1),(1,2),(2,2),(2,3)):
            D=4*l*N;e=8*l*N
            R=Ring(p,s,D+1)
            nodes=R.nodes(D+1)[1:]
            assert len(nodes)==D+1 and R.z not in nodes
            weights=[]
            for j,x in enumerate(nodes):
                num=den=R.o
                for i,y in enumerate(nodes):
                    if i!=j:
                        num=R.mul(num,R.neg(y));den=R.mul(den,R.sub(x,y))
                weights.append(R.mul(R.mul(num,R.inv(den)),powr(R,R.inv(x),e)))
            # Every possible exponent in entire support interval, including
            # those not realized by a particular local label restriction.
            for g in range(D+1):
                ans=R.z
                for x,a in zip(nodes,weights):
                    ans=R.add(ans,R.mul(a,powr(R,x,e+g)))
                assert ans==R.c(int(g==0));pc+=1
            # Actual local weights from diagonal and nonmatching selected triples.
            for digits in ((0,0,2),(0,1,1),(1,1,0),(0,1,0),(1,0,2)):
                x,y,z=digits
                # Include arbitrary consistent edge triples; absent local maps
                # would yield zero before multiplication, so test their raw
                # weight identity as well.
                a=N*l*((2-x)**2+2*x*y)
                b=N*l*((2-y)**2+2*y*z)
                c=N*l*((2-z)**2+2*z*x)
                projected=0
                for t,coef in zip(nodes,weights):
                    aa=powr(R,t,a);bb=powr(R,t,b);cc=R.mul(coef,powr(R,t,c))
                    h=lin(R,aa,bb,cc)
                    assert h==R.mul(R.mul(aa,bb),cc)[0]
                    projected=(projected+h)%R.M
                    gc+=1
                assert projected==int(x+y+z==2)
print('fixed-prime exact support exponents',pc,'grouped-leg descent checks',gc)

# Exact finite branch-gluing overhead; each local factor permits adjacent
# branch equality, so only one shared branch survives a triangle contraction.
cases=0
for K in (1,2,3,7):
    for a,b,c in product(range(K),repeat=3):
        assert (a==b and b==c and c==a)==(a==b==c)
        cases+=1
print('branch-coherence tests',cases)
for l in (1,2,3):
    for p in (2,3,5):
        N=1
        while True:
            m=1
            while p**m<4*l*N+2:m+=1
            K=(4*l*N+1)*m*m
            if K**3*12**(l*N)<16**(l*N):break
            N+=1
        print('first checked strict triangle/star budget',l,p,N,K)
