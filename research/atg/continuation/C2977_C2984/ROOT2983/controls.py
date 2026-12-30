"""Actual raw PaperII SAT verifier, literal unary-name 3CNF reduction and projections."""
from pathlib import Path
from itertools import product
import importlib.util,sys,random,collections
BASE=Path(__file__).resolve().parents[2]
p=BASE/'C1201/native_wrapper1130.py'
spec=importlib.util.spec_from_file_location('native_wrapper1130',p)
N=importlib.util.module_from_spec(spec);sys.modules[spec.name]=N;spec.loader.exec_module(N)

def parse(raw):
    if len(raw)%3 or any(x not in (0,1) for x in raw): return None
    ts=[4*raw[i]+2*raw[i+1]+raw[i+2] for i in range(0,len(raw),3)]
    rows=[];i=0
    while i<len(ts):
        if ts[i]!=0:return None
        i+=1;c=[]
        while i<len(ts) and ts[i]!=1:
            if ts[i] not in (2,3):return None
            positive=ts[i]==2;i+=1;start=i
            while i<len(ts) and ts[i]==4:i+=1
            if i==start or i>=len(ts) or ts[i]!=5:return None
            c.append((i-start-1,positive));i+=1
        if i>=len(ts):return None
        i+=1;rows.append(c)
    if N.encode_formula(rows)!=tuple(raw):return None
    return rows

def width(rows):return 1+max((i for c in rows for i,_ in c),default=-1)
def neg(l):return (l[0],not l[1])
def OR(u,v,z):
    p=(z,True)
    return [[neg(u),p],[neg(v),p],[u,v,neg(p)]]
def compile3(raw):
    rows=parse(raw)
    if rows is None:return N.encode_formula([[]]),0,[]
    n=width(rows);j=n;out=[];gates=[]
    for c in rows:
        if len(c)<=3:out.append(c);continue
        u=c[0]
        for v in c[1:]:
            out.extend(OR(u,v,j));gates.append((u,v,j));u=(j,True);j+=1
        out.append([u])
    assert width(out)==j
    result=N.encode_formula(out)
    assert len(result)<=64*(len(raw)+2)**2
    assert all(len(c)<=3 for c in out)
    return result,n,gates

def lift(bits,n,gates):
    a=list(bits)
    if len(a)!=n:return tuple(False for _ in range(n+len(gates)))
    for u,v,j in gates:
        assert len(a)==j
        a.append((a[u[0]]==u[1]) or (a[v[0]]==v[1]))
    return tuple(a)

def project(bits,n):return tuple(bits[:n])

def cube(n):return product((False,True),repeat=n)
rng=random.Random(2983); cnt=collections.Counter()
fixtures=[[],[[]], [[(0,True)]], [[(2,True),(0,False),(2,False),(1,True)]],
 [[(0,True),(0,False),(0,True),(0,False)]],
 [[(0,True),(0,True),(0,True),(0,True)],[(0,False)]],
 [[(0,True)]*4,[(1,False)]*4]]
for _ in range(80):
    n=rng.randrange(1,5)
    F=[[(rng.randrange(n),bool(rng.randrange(2))) for _ in range(rng.randrange(0,7))] for _ in range(rng.randrange(1,4))]
    fixtures.append(F)
for F in fixtures:
    raw=N.encode_formula(F);compiled,n,g=compile3(raw)
    assert parse(raw)==F
    assert parse(compiled) is not None
    cnt['raw_formula']+=1
    for w in cube(n):
        l=lift(w,n,g)
        assert N.raw_verify(raw,w)==N.raw_verify(compiled,l)
        assert project(l,n)==w
        cnt['lift']+=1
    mw=width(parse(compiled))
    # exhaust small transformed assignments, larger cases sample exact raw checks
    dest=cube(mw) if mw<=10 else [tuple(bool(rng.randrange(2)) for _ in range(mw)) for _ in range(64)]
    for a in dest:
        if N.raw_verify(compiled,a):
            assert N.raw_verify(raw,project(a,n))
            cnt['valid_reverse']+=1
        cnt['all_dest_checks']+=1
for raw in [(1,), (0,0,0), (0,0,0,0,1,0,1,0,1), (2,0,0)]:
    assert parse(raw) is None
    f,_,_=compile3(raw)
    assert not N.raw_verify(f,())
    cnt['malformed_reject']+=1
print(dict(cnt))
