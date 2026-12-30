from pathlib import Path
from itertools import product
import random
C=Path(__file__).resolve().parents[2]
p=C/'C2201_C2208/L2206/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('# Exponential tag blocks')[0],env)
Q,P,N,raw,canon,enc,words=(env[k] for k in ('Q','P','N','raw','canon','enc','words'))
p=C/'C2193_C2200/ROOT2199/control.py'
env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2199)')[0],env)
Ring=env['Ring']
rng=random.Random(2209)
# Actual normalized residual candidates and genuine full-rank GF_p minor.
F=[]
for _ in range(130):
    n=rng.randrange(1,5)
    C0=tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,5)))
    k,_=canon(enc(C0))
    if len(k)>14 and k not in F:F.append(k)
W=[bytes(raw.mark(w)) for n in range(5) for w in words(n)]
V0=[[int(Q.val(f,w)) for w in W] for f in F]
def basis(vecs,p):
    piv={};out=[]
    for i,v0 in enumerate(vecs):
        v=[a%p for a in v0]
        while any(v):
            j=next(k for k,a in enumerate(v) if a)
            if j not in piv:
                z=pow(v[j],-1,p);piv[j]=[(z*a)%p for a in v];out.append(i);break
            z=v[j];v=[(a-z*b)%p for a,b in zip(v,piv[j])]
    return out
def machine():
    rows=[N.Row(1,(0,0,0,0,0,1,1,1,1,1,1)) for _ in range(4*3**5)]
    return N.serialize(rows,1,5)
E=machine();parsed=N.parse(E,5);u=Q.mark((1,1))
def packet(f,w):
    q,rr=parsed
    M=N.Machine(Q.unmark(f),5,q,lambda s,a,z:rr[N.scan_index(s,a,z)])
    H=[P.snap(M)]
    while M.s<q:M.step();H.append(P.snap(M))
    assert M.s==q
    c=P.build(E,Q.unmark(f),H,len(Q.unmark(u)),Q.unmark(w))
    z=bytes(Q.packet(c))
    assert Q.qcheck(E,u,f,w,z,parsed)
    return z

def branch_disjunction(f,g,w,bit):
    c=raw.parse(f);d=raw.parse(g);q=raw.width(c);r=raw.width(d)
    v=q+r
    # v=1 selects f; v=0 selects g.
    cf=[tuple(cl)+((v,0),) for cl in c]
    dg=[tuple((q+i,b) for i,b in cl)+((v,1),) for cl in d]
    B=enc(tuple(cf+dg+[((v,0),(v,1))]))
    a=bytes(raw.unmark(w))
    assert Q.val(g,w)
    if bit:
        assert Q.val(f,w)
        a2=a+bytes([0]*r)+b'\x01'
    else:
        a2=bytes([0]*q)+a+b'\x00'
    a2=bytes(raw.mark(a2))
    assert Q.val(B,a2) and raw.unmark(a2)[-1]==bit
    return B,a2
stats=dict(minors=0,owners=0,receipts=0,val_checks=0,triples=0,degree_controls=0,flattening_rows=0,max_packet=0)
degree_cases=set()
for p in (2,3,5):
    cj=basis([[row[j] for row in V0] for j in range(len(W))],p)
    ri=basis([[row[j] for j in cj] for row in V0],p)
    V=[[V0[i][j] for j in cj] for i in ri];n=len(V)
    assert n==len(cj)>1 and len(basis(V,p))==n
    rows=[F[i] for i in ri];cols=[W[j] for j in cj]
    owners=[next(rows[i] for i in range(n) if V[i][j]) for j in range(n)]
    ownpkt=[packet(owners[j],cols[j]) for j in range(n)]
    stats['owners']+=n;stats['minors']+=1
    rho={}
    for i,j in product(range(n),repeat=2):
        bit=int(Q.val(rows[i],cols[j]));assert bit==V[i][j]
        B,a=branch_disjunction(rows[i],owners[j],cols[j],bit)
        z=packet(B,a)
        rho[i,j]=(rows[i],owners[j],cols[j],ownpkt[j],bytes([bit]),B,a,z)
        stats['receipts']+=1;stats['val_checks']+=2;stats['max_packet']=max(stats['max_packet'],len(z))
    assert len(set(rho.values()))==n*n
    # Actual cyclic cross truth, select one count d by pigeonhole.
    for d in range(4):
        support=[];edge_support=set()
        for i,j,k in product(range(n),repeat=3):
            a,b,c=V[i][j],V[j][k],V[k][i]
            e=(d-a)**2+2*a*c+(d-b)**2+2*b*a+(d-c)**2+2*c*b
            assert e==2*d*d+(a+b+c-d)**2
            assert 2*d*d<=e<=2*d*d+9
            actual=(rho[i,j],rho[j,k],rho[k,i])
            if e==2*d*d:edge_support.add(actual)
            if a+b+c==d:support.append(actual)
            stats['degree_controls']+=1
        assert edge_support==set(support)
        cnt=len(support)
        # For each flattening, two other labels determine the remaining
        # label; nonempty row supports are disjoint hence independent over F_p.
        fs=[]
        for leg in range(3):
            maps={}
            for item in support:
                key=tuple(x for q,x in enumerate(item) if q!=leg)
                if key in maps:assert maps[key]==item[leg]
                maps[key]=item[leg]
            r=len(set(maps.values()));assert r*n>=cnt
            fs.append(r);stats['flattening_rows']+=r
        if 4*cnt>=n**3:
            assert all(4*r>=n*n for r in fs)
            degree_cases.add(d)
        stats['triples']+=cnt
    print('actual minor p,size',p,n,'majority total(s)',[d for d in range(4) if 4*sum(V[i][j]+V[j][k]+V[k][i]==d for i,j,k in product(range(n),repeat=3))>=n**3])
print('actual source-owner disjunction status cycle',stats)

def powr(R,a,n):
    x=R.o
    while n:
        if n&1:x=R.mul(x,a)
        a=R.mul(a,a);n//=2
    return x

def lin(R,a,b,c):
    z=0
    for i,v in enumerate(a):
        e=tuple(int(k==i) for k in range(R.m))
        for j,w in enumerate(b):
            f=tuple(int(k==j) for k in range(R.m))
            z+=v*w*R.mul(R.mul(e,f),c)[0]
    return z%R.M
pc=gc=0
for p,s,Ncopy in product((2,3,5),(1,3),(1,2,3)):
    for d in range(4):
        D=max(d*d,(3-d)**2)*Ncopy;e=2*d*d*Ncopy
        R=Ring(p,s,D+1)
        nodes=R.nodes(D+1)[1:];assert len(nodes)==D+1 and R.z not in nodes
        coeff=[]
        for j,x in enumerate(nodes):
            num=den=R.o
            for l,y in enumerate(nodes):
                if j!=l:num=R.mul(num,R.neg(y));den=R.mul(den,R.sub(x,y))
            coeff.append(R.mul(R.mul(num,R.inv(den)),powr(R,R.inv(x),e)))
        for g in range(D+1):
            z=R.z
            for t,c in zip(nodes,coeff):z=R.add(z,R.mul(c,powr(R,t,e+g)))
            assert z==R.c(int(g==0));pc+=1
        for a,b,c in product((0,1),repeat=3):
            wa=Ncopy*((d-a)**2+2*a*c)
            wb=Ncopy*((d-b)**2+2*b*a)
            wc=Ncopy*((d-c)**2+2*c*b)
            z=0
            for t,f in zip(nodes,coeff):
                x=powr(R,t,wa);y=powr(R,t,wb);zz=R.mul(f,powr(R,t,wc))
                h=lin(R,x,y,zz)
                assert h==R.mul(R.mul(x,y),zz)[0]
                z=(z+h)%R.M;gc+=1
            assert z==int(a+b+c==d)
print('p-integral lowest extraction exponents',pc,'grouped descent',gc)
