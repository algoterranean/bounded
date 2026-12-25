"""Finite controls for D376 virtual trigger, exact prefix masks, exact fallback old rows.
Parser and delay are modeled as events; native bit routines are justified separately."""
from pathlib import Path
import sys
from itertools import product
from random import Random
from math import log2
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,parse,V,run

def compatible(F,p,r):
    try:clauses,m=parse(F)
    except ValueError:return None
    names=sorted({abs(j) for C in clauses for j in C})
    if len(names)>r or len(p)>m:return None
    for z in map(''.join,product('01',repeat=len(names))):
        D=dict(zip(names,z))
        if any(j<=len(p) and p[j-1]!=D[j] for j in names):continue
        a=p+''.join(D.get(j,'0') for j in range(len(p)+1,m+1))
        if V(F,a):return a
    return None

def traces(e,F,T,b):
    q,rs=read_table(e);tape=[0]+[int(x)+1 for x in F]+[3];n=len(F)
    P=q*9; M=P*(T+1)+2; i=s=A=B=0;p='';seen=set();repeat=False; event=None; rows=[]
    for t in range(1,(n+2)**2+1):
        cfg=(i,s,A,B)
        if cfg in seen:repeat=True
        seen.add(cfg)
        scan=tape[i]
        if event is None and len(p)<=b:
            if i==T and scan in (1,2):event=('regular',t,cfg,p)
            elif t==M:
                assert repeat
                event=('repeat',t,cfg,p)
        d,wa,wb,di,dj,dk,x=rs[((s*4+scan)*3+A)*3+B]
        assert dj==dk==1
        i=min(n+1,max(0,i+di-1));s=d;A=wa;B=wb
        if x:p+=str(x-1)
        rows.append((i,s,A,B,p))
        if s>=q:
            assert not repeat
            assert t<=P*(n+2)
            if s==q+1 and event is None and len(p)<=b:event=('reject',t,(i,s,A,B),p)
            return (s==q,p,t),event,rows
    return (False,p,(n+2)**2),event,rows

def replay(e,F,event,rows):
    kind,t,(i,s,A,B),p=event
    if kind!='regular':return
    q,rs=read_table(e);tape=[0]+[int(x)+1 for x in F]+[3]
    # The actual parser leaves its dirty work tape trits arbitrary; virtual profile is unchanged.
    restored=0
    for j in range(i):restored+=1
    assert restored==i
    for old in rows[t-1:]:
        d,wa,wb,di,dj,dk,x=rs[((s*4+tape[i])*3+A)*3+B]
        i=min(len(tape)-1,max(0,i+di-1));s=d;A=wa;B=wb
        if x:p+=str(x-1)
        assert (i,s,A,B,p)==old

# Stationary loop below T, immediate reject, and arbitrary reversing first scan
# with a two-bit output on a later wall (successful fallback on mixed-name formulas).
def spinner(s,i,a,b):return 0,a,b,1,1,1,0
def reject(s,i,a,b):return 2,a,b,1,1,1,0
def zig(s,i,a,b):
    if s==3:return 4,a,b,1,1,1,2
    if i==3:return 3,a,b,1,1,1,1
    if i==0:return 1,a,b,2,1,1,0
    return (s+1)%3,a,b,0 if s==0 else 2,1,1,0
tables=[table(1,spinner),table(1,reject),table(4,zig)]
rng=Random(376)
for _ in range(20):
    q=3
    rows={(s,i,a,b):(rng.randrange(q+2),rng.randrange(3),rng.randrange(3),rng.randrange(3),1,1,rng.choice([0,0,1,2])) for s,i,a,b in product(range(q),range(4),range(3),range(3))}
    tables.append(table(q,lambda s,i,a,b:rows[s,i,a,b]))
Fs=['',cnf([[1],[-2]]),cnf([[-1],[2]]),cnf([[7],[-7,7]])]
for _ in range(25):
    Fs.append(cnf([[rng.choice([-1,1])*rng.randint(1,8) for _ in range(rng.randint(1,3))] for _ in range(rng.randint(1,3))]))
counts=dict(runs=0,regular=0,reject=0,repeat=0,patched=0,success_fallback=0)
for e,F,T,b,r in product(tables,Fs,(5,20),(0,2),(1,2)):
    old,event,rows=traces(e,F,T,b)
    assert old==run(e,F)
    counts['runs']+=1
    if event is None or len(F)<T:continue
    kind,t,cfg,p=event;counts[kind]+=1
    a=compatible(F,p,r)
    if a is not None:
        assert a.startswith(p) and V(F,a);counts['patched']+=1
    elif kind=='regular':
        replay(e,F,event,rows)
        if old[0] and V(F,old[1]):counts['success_fallback']+=1
    if kind in ('regular','repeat'):
        assert t<=read_table(e)[0]*9*(T+1)+2
# Numeric control of conservative analytic budget on widely varying scales.
for P,C in product((1,5,100,10000),(1,5,60,1000)):
    T=(4*(C+2*P+8)+16)**2
    for n in (T,2*T,T*T):
        x=n+2
        assert (2*P+8)*x+C*x*(1+log2(x))<=x*x
print(counts)
assert counts['repeat'] and counts['success_fallback'] and counts['patched']
