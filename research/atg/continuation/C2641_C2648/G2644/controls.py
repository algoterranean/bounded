"""Actual first-demand residual on old marked SAT + native literal gates."""
from pathlib import Path
from itertools import product
import sys,random,importlib.util
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2585_C2592/G2588'))
from selector import raw,parse_raw
spec=importlib.util.spec_from_file_location('gate2559',BASE/'C2553_C2560/ROOT2559/controls.py')
G=importlib.util.module_from_spec(spec);spec.loader.exec_module(G)
def sat(F,w):return all(any((w[abs(l)-1]==1)==(l>0) for l in c) for c in F)
def W(f,z):
    F=parse_raw(f);v=max((abs(l) for c in F for l in c),default=0)
    return len(z)==4 and not any(z[v:]) and sat(F,z[:v])
def forbid(bits):return frozenset((i+1)*(-1 if b else 1) for i,b in enumerate(bits))
U=list(product((0,1),repeat=2));Z=list(product((0,1),repeat=4));assert Z[0]==(0,)*4
u0,u1,u2,u3=U
x0,x1,x2=(0,0),(0,1),(1,0)
CA=[forbid(x0+u0),forbid(x0+u1)]
CB=[forbid(x2+u0)] # at x1 all C-side witnesses accept
Craw=[raw(CA),raw(CB)]
def C(ci,x,u):return sat(parse_raw(Craw[ci]),x+u)
def cnf_gate(clauses,N,offset=0):
    gates=[]
    def g(op,a,b):
        k=N+len(gates);gates.append((op,a,b));return k
    zero=g(0,0,0);one=g(1,zero,zero);out=one
    for clause in clauses:
        y=zero
        for l in clause:
            i=offset+abs(l)-1
            a=i if l>0 else g(1,i,i)
            y=g(3,y,a)
        out=g(2,out,y)
    return G.code(N,gates,out)
def num(v):return sum(b<<i for i,b in enumerate(v))
def gate_val(code,w):
    n,gs,o=G.parse(code);assert n==len(w)
    return bool(G.truth_row(code,num(w),len(gs))[o])
Ccode=[cnf_gate(c,4) for c in (CA,CB)]
def Dcode(f):
    F=parse_raw(f);v=max((abs(l) for c in F for l in c),default=0)
    pad=[frozenset([-i-1]) for i in range(v,4)]
    return cnf_gate(F+pad,6,2)
gate_checks=0
for ci in range(2):
 for x in U:
  for u in U:
   assert gate_val(Ccode[ci],x+u)==C(ci,x,u);gate_checks+=1
def S(f,h):
    if not h:return ('univ',0,x0)
    # Revisit/start a different outer coC node (legal D_F unchanged).
    # If old Teacher gives a real D witness, or known inexpensive witness,
    # finish with actual valid existential leaf; otherwise first D demand.
    for u,z in h:
        if W(f,z):return ('ex',1,x2,u0,z)
    for z in [Z[0],Z[-1]]:
        if W(f,z):return ('ex',1,x2,u0,z)
    if len(h)==1:return ('univ',1,x1)
    raise AssertionError('a legal D-side reply would have verified')
def success(f,p):
    return p[0]=='ex' and not C(p[1],p[2],p[3]) and W(f,p[4])
def legal(f,p,r):
    if p[0]=='ex':return not success(f,p)
    u,z=r;return not C(p[1],p[2],u) or W(f,z)
def dry(f):
    h=[]
    for _ in range(3):
        p=S(f,h)
        if p[0]=='ex':
            if success(f,p):return ('found',p[4])
            h.append((u0,Z[0]));continue
        us=[u for u in U if not C(p[1],p[2],u)]
        if not us:return ('demand',tuple(h),p)
        reply=(us[0],Z[0]);assert legal(f,p,reply);h.append(reply)
    return ('exhausted',)
rng=random.Random(2644)
Fs=[[],[frozenset([1])],[frozenset([-1])],[frozenset([1]),frozenset([-1])]]
for _ in range(200):
    Fs.append([frozenset(rng.choice([-1,1])*rng.randint(1,4) for k in range(rng.randrange(0,4))) for j in range(rng.randrange(0,7))])
cases=direct=demands=posdem=negdem=replychecks=0;rows=[];dicts=set()
for F in Fs:
    f=raw(F);d=Dcode(f);actual=[z for z in Z if W(f,z)]
    for x in U:
     for z in Z:
      assert gate_val(d,x+z)==W(f,z);gate_checks+=1
    res=dry(f);assert res[0]!='exhausted'
    if res[0]=='found':assert W(f,res[1]);direct+=1
    else:
        _,h,p=res;demands+=1
        for u,z in product(U,Z):
            assert legal(f,p,(u,z))==W(f,z);replychecks+=1
        if actual:posdem+=1;dicts.add(actual[0])
        else:negdem+=1
        rows.append((f,h,p,actual))
    cases+=1
assert all(bool(actual)==any(W(f,z) for z in dicts) for f,h,p,actual in rows)
assert direct and posdem and negdem
print('actual first-demand rows',cases,'direct verified witnesses',direct,'positive demands',posdem,'negative demands',negdem,
      'actual C/D gate checks',gate_checks,'literal first-demand reply checks',replychecks,'dictionary size',len(dicts))
# Exact arithmetic lemma instances, no claim these are actual hard circuits.
ledger=0
for h in range(4,81):
 for k in range((h//4)+1):
    B=1<<(h-1);P=1<<k;r=1<<(h-1-k);H=1<<h
    assert H<=B+r*P and r>=1<<(h//2)
    assert H>B+(r-1)*P
    ledger+=1
print('exact width-ledger arithmetic controls',ledger)
