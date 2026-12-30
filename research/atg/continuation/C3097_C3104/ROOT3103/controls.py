"""Actual raw CNF functional sink-gate peeling; no SAT oracle."""
from pathlib import Path
from itertools import product
from random import Random
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def parse(raw):
    if len(raw)%3:return None
    ts=[4*raw[i]+2*raw[i+1]+raw[i+2] for i in range(0,len(raw),3)]
    i=0;F=[]
    while i<len(ts):
        if ts[i]!=0:return None
        i+=1;c=[]
        while i<len(ts) and ts[i]!=1:
            if ts[i] not in (2,3):return None
            sign=ts[i]==2;i+=1;j=i
            while i<len(ts) and ts[i]==4:i+=1
            if i==j or i>=len(ts) or ts[i]!=5:return None
            c.append((i-j-1,sign));i+=1
        if i>=len(ts):return None
        F.append(c);i+=1
    assert N.encode_formula(F)==tuple(raw)
    return F

def width(F):return 1+max((x for c in F for x,_ in c),default=-1)
def gclauses(a,b,z,table):
    return [[(a,not bool(x)),(b,not bool(y)),(z,bool(table[2*x+y]))] for x,y in product(range(2),repeat=2)]

def eligible(F,z):
    rows=[i for i,c in enumerate(F) if any(x==z for x,_ in c)]
    if len(rows)!=4:return None
    pair=None;table={}
    for i in rows:
        c=F[i]
        if len(c)!=3 or len({x for x,_ in c})!=3:return None
        signs=dict(c);ab=tuple(sorted(x for x in signs if x!=z))
        if max(ab)>=z:return None
        if pair is None:pair=ab
        if pair!=ab:return None
        x,y=ab;t=(int(not signs[x]),int(not signs[y]))
        if t in table:return None
        table[t]=int(signs[z])
    if len(table)!=4:return None
    return rows,(pair[0],pair[1],z,tuple(table[x,y] for x,y in product(range(2),repeat=2)))

def normalize(raw):
    F=parse(raw)
    if F is None:return (0,)+tuple(raw),None
    oldwidth=width(F);records=[]
    while True:
        hit=None
        for z in sorted({x for c in F for x,_ in c},reverse=True):
            item=eligible(F,z)
            if item is not None:hit=item;break
        if hit is None:break
        rows,rec=hit;remove=set(rows);F=[c for i,c in enumerate(F) if i not in remove];records.append(rec)
    names=sorted({x for c in F for x,_ in c});idx={x:i for i,x in enumerate(names)}
    rawcore=N.encode_formula([[(idx[x],s) for x,s in c] for c in F])
    assert len(names)==width(parse(rawcore))
    return (1,)+rawcore,(oldwidth,names,records,rawcore)

def project(desc,a):
    n,names,rec,core=desc;assert len(a)==n
    return [a[i] for i in names]

def lift(desc,a):
    n,names,records,core=desc;assert len(a)==len(names)
    W=[0]*n
    for y,x in enumerate(names):W[x]=a[y]
    for i,j,z,t in reversed(records):W[z]=t[2*W[i]+W[j]]
    return W

def pad(core,rng,ng):
    F=[list(c) for c in core];n=width(F);old=n
    assert n>=2
    for k in range(ng):
        a,b=sorted(rng.sample(range(n),2));z=n+rng.randrange(3);n=z+1
        tab=tuple(rng.randrange(2) for _ in range(4));G=gclauses(a,b,z,tab);rng.shuffle(G)
        # Gate clauses may be interleaved arbitrarily; core relative order remains.
        for c in G:F.insert(rng.randrange(len(F)+1),c)
    return F

rng=Random(3103);native=0;roundtrips=0;strict=0;maxraw=0
baseCores=[ [[(1,True),(4,False)],[(1,False),(2,True)]],
            [[(0,True)],[(0,False)],[(3,True)]],
            [[(0,True),(1,True)],[(0,False),(1,False)]],
            [[(0,True),(1,True)]]+gclauses(0,1,2,(0,1,1,0))]
for core in baseCores:
    raw=N.encode_formula(core);key0,d0=normalize(raw)
    for _ in range(8):
        ext=pad(core,rng,1+rng.randrange(9));F=N.encode_formula(ext);key,d=normalize(F)
        assert key==key0;roundtrips+=1
        maxraw=max(maxraw,len(F));assert 1+len(F)>=len(key)
        if len(key)<len(F):strict+=1
        for a in product(range(2),repeat=len(d[1])):
            w=lift(d,a)
            assert project(d,w)==list(a) and len(w)==d[0]
            assert N.raw_verify(F,w)==N.raw_verify(key[1:],a);native+=1
            # Changing only unused coordinates need not change Val; any valid
            # original assignment projects to a valid canonical assignment.
            b=w[:];b[rng.randrange(len(b))]^=1
            if N.raw_verify(F,b):assert N.raw_verify(key[1:],project(d,b));native+=1
# Exhaust all 16 possible binary gate functions, independent exact local truth tables.
for t in product(range(2),repeat=4):
    core=[[(0,True),(1,False)]];G=gclauses(0,1,2,t);F=N.encode_formula(core+G)
    key,d=normalize(F);assert key==normalize(N.encode_formula(core))[0]
    for a in product(range(2),repeat=2):
        W=lift(d,a);assert W[2]==t[2*a[0]+a[1]] and N.raw_verify(F,W)==N.raw_verify(key[1:],a);native+=1
# Reject an almost truth table and a gate whose output is constrained elsewhere.
core=[[(0,True),(1,True)]];g=gclauses(0,1,2,(0,0,0,1));F=N.encode_formula(core+g[:-1]);assert not normalize(F)[1][2]
F=N.encode_formula(core+g+[[(2,True)]]);assert not normalize(F)[1][2]
for raw in ((1,), (0,0,0), (0,1,1,1,0,0)):
    assert normalize(raw)==((0,)+raw,None)
# Same actual canonical witness, wildly different padding and physical rows.
core=baseCores[2];F1=N.encode_formula(pad(core,rng,3));F2=N.encode_formula(pad(core,rng,13))
k1,d1=normalize(F1);k2,d2=normalize(F2);assert k1==k2
w=[0,1];A=lift(d1,w);B=lift(d2,w);assert project(d1,A)==project(d2,B)==w
assert N.raw_verify(F1,A) and N.raw_verify(F2,B)
E=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*N.SCAN_D,1,5);dec=N.parse(E,5)
def packet(F,a):
    q,tab=dec;machine=N.Machine(F,5,q,lambda s,u,v:tab[N.scan_index(s,u,v)])
    rows=[Q.snap(machine)];machine.step();rows.append(Q.snap(machine))
    z=Q.build(E,F,rows,3,a)
    assert Q.check_q(E,Q.mark(F),Q.mark([1]*3),Q.mark([]),z,dec)
    return z
z1,z2=packet(F1,A),packet(F2,B)
assert z1.trace!=z2.trace and z1.assignment!=z2.assignment
print('actual functional padding aliases',roundtrips,'strict reductions',strict,'marked Val/lift checks',native,'all 16 truth tables, malformed and output-constrained rejects', 'max raw bits',maxraw)
print('same retained canonical witness',w,'actual raw lengths',len(F1),len(F2),'widths',len(A),len(B),'actual trace lengths',len(z1.trace),len(z2.trace),'Q checks',2,'physical records differ')
