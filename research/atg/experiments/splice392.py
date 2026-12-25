"""D392 concrete actual native cut splices, including visits that return to same side."""
from pathlib import Path
from random import Random
from collections import defaultdict
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V,run

def trace(e,F):
    q,rs=read_table(e);tape=[0]+[int(x)+1 for x in F]+[3]
    i=s=a=b=0;cuts=defaultdict(list);rows=[];out=''
    for t in range(1,(len(F)+2)**2+1):
        d,aa,bb,di,dj,dk,x=rs[((s*4+tape[i])*3+a)*3+b]
        assert dj==dk==1
        i2=min(len(tape)-1,max(0,i+di-1))
        rows.append((i,i2,d,aa,bb,x))
        if i!=i2:cuts[min(i,i2)].append((i2-i,d,aa,bb))
        if x:out+=str(x-1)
        i,s,a,b=i2,d,aa,bb
        if s>=q:return s==q,out,rows,cuts
    return False,out,rows,cuts

def count(rows,a,b):
    rr=[r for r in rows if a<r[0]<=b]
    return len(rr),sum(bool(r[-1]) for r in rr)

def partial(rows,a,b):
    entered=None
    for x,y,*_ in rows:
        S=a<x<=b;D=a<y<=b
        if not S and D:entered=-1 if x<=a else 1
        if S and not D:
            if entered==(-1 if y<=a else 1):return True
            entered=None
    return False

def pair(e,F,a,b,c,d):
    ok,out,rows,cuts=trace(e,F)
    assert ok and cuts[a]==cuts[b] and cuts[c]==cuts[d]
    assert b-a==d-c and b<c
    A,B=count(rows,a,b),count(rows,c,d)
    variants=[(F[:a]+F[a:b]*2+F[b:c]+F[d:],A,B),
              (F[:a]+F[b:c]+F[c:d]*2+F[d:],B,A)]
    for G,U,W in variants:
        assert len(G)==len(F)
        ok2,out2,r2,_=trace(e,G)
        assert ok2 and len(r2)==len(rows)+U[0]-W[0] and len(out2)==len(out)+U[1]-W[1]
        assert run(e,G)==(ok2,out2,len(r2))
    return partial(rows,a,b) or partial(rows,c,d)

rng=Random(392);tests=local_returns=0
for _ in range(25):
    def zig(s,i,a,b):
        if i==3:return 3,a,b,1,1,1,0
        if i==0:return 1,a,b,2,1,1,0
        return (s+1)%3,(a+1)%3,b,0 if s==0 else 2,1,1,1+(i-1)%2 if s==1 else 0
    e=table(3,zig);F=''.join(rng.choice('01') for _ in range(96))
    ok,out,rows,cuts=trace(e,F);assert ok
    candidates=[]
    for g in range(1,25):
        blocks=[(a,a+g) for a in range(1,len(F)-g) if cuts[a]==cuts[a+g]]
        for a,b in blocks:
            for c,d in blocks:
                if b<c:candidates.append((a,b,c,d))
    assert candidates
    for a,b,c,d in rng.sample(candidates,min(30,len(candidates))):
        local_returns+=pair(e,F,a,b,c,d);tests+=1

J=70
def source(s,i,a,b):
    t,phase=divmod(s,3)
    x=1 if t<J else 0; t=min(t+1,J)
    if i==3:return 3*(J+1),a,b,1,1,1,x
    if i==0:return 3*t+1,a,b,2,1,1,x
    return 3*t+(phase+1)%3,a,b,0 if phase==0 else 2,1,1,x
e=table(3*(J+1),source)
cnf_tests=0
for tag in ([[1,-1]], [[-1,1],[1,-1]], [[1,-1],[-1,1],[-1,1]]):
    F=cnf([[J,-J]]+tag);ok,out,rows,cuts=trace(e,F)
    assert ok and len(out)==J and V(F,out)
    # positive literal starts after opening + sign; negative starts after first literal end + next sign.
    first=6;second=6+3*J+6
    signatures={}
    for s in range(1,J):
        a=first+3*s;c=second+3*s
        sig=(tuple(cuts[a]),tuple(cuts[c]))
        if sig in signatures:
            l=signatures[sig];a0=first+3*l;c0=second+3*l
            pair(e,F,a0,a,c0,c)
            A,B=count(rows,a0,a),count(rows,c0,c)
            if A[1]<=B[1]:G=F[:a0]+F[a0:a]*2+F[a:c0]+F[c:]
            else:G=F[:a0]+F[a:c0]+F[c0:c]*2+F[c:]
            assert len(G)==len(F) and V(G,'0'*(J+s-l))
            ok2,out2,t=run(e,G)
            assert not(ok2 and V(G,out2));cnf_tests+=1
            break
        signatures[sig]=s
    else:raise AssertionError('no aligned repeat in concrete template')
print('exact splice pairs',tests,'pairs with genuine same-side local returns',local_returns,'same-width CNF misses',cnf_tests)
assert local_returns>0
