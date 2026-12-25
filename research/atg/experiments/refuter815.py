#!/usr/bin/env python3
"""Finite genuine variable-degree source-step controls plus symbolic budget arithmetic."""
import random, sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"baseline"/"Track_A"))
from checks import table, read_table, run, cnf, V

def run_degree(e,F,k):
    q,rules=read_table(e)
    raw=[0]+[int(x)+1 for x in F]+[3]
    A={}; B={}; s=i=j=h=0; w=[]
    elapsed=0; first=None; limit=(len(F)+2)**k
    # Every live row is actual, and terminal fields remain truly frozen.
    for t in range(1,limit+1):
        elapsed=t
        if s<q:
            r=((s*4+raw[i])*3+A.get(j,0))*3+B.get(h,0)
            s,A[j],B[h],di,dj,dh,x=rules[r]
            i=min(len(raw)-1,max(0,i+di-1))
            j=max(0,j+dj-1); h=max(0,h+dh-1)
            if x:w.append(str(x-1))
            if s>=q:first=t
    assert elapsed==limit
    return s==q,"".join(w),first if first is not None else limit,elapsed

rng=random.Random(815)
cases=checks=rows=0
forms=["",cnf([[]]),cnf([[1]]),cnf([[-1]]),"010"]
for _ in range(100):
    q=rng.randrange(1,7)
    def tr(s,i,a,b):
        # Frequent legal terminals, preserve actual scan actions otherwise.
        dest=rng.randrange(q+2)
        return dest,rng.randrange(3),rng.randrange(3),rng.randrange(3),rng.randrange(3),rng.randrange(3),rng.randrange(3)
    E=table(q,tr)
    assert read_table(E) is not None
    F=rng.choice(forms)
    prev=None
    for k in (1,2,3):
        ok,w,h,t=run_degree(E,F,k)
        if k==2: assert (ok,w,h)==run(E,F)
        if prev is not None and prev[0]:
            assert ok and prev[1]==w and prev[2]==h
            checks+=1
        prev=(ok,w,h,t)
        rows+=t
    cases+=1
# exact boundaries, including last append/terminal and freezing
for k in (1,2,3,4):
    T=2**k
    for q in (T-1,T,T+1):
        E=table(q,lambda s,i,a,b:(s+1,a,b,1,1,1,0))
        ok,w,h,t=run_degree(E,"",k)
        assert ok==(q<=T) and h==min(q,T) and t==T
        checks+=1

budget=0
for q in range(1,8):
    K=q+8
    for m in (24,32,64,100,160):
        for k in (1,3,15,2**(m//2),2**(m-4)):
            for r in (0,3,2**(m//2),2**(m-4)):
                C=3**q
                # conservative upper bound on log2 actual stage size.
                logB=C*((k+1)**q*((K+1)*m).bit_length()+r*(k+1)**(q-1))
                assert logB<2**(K*m)
                u=m+k+r+2
                logL=C*((k+1)**q*(K*u.bit_length()+2)+r*(k+1)**(q-1))
                assert logL<u**K
                budget+=1
print(f"refuter815 PASS: {cases} native fixtures, {rows:,} full-clock rows, {checks} inclusivity/freeze checks, {budget} symbolic degree budget controls")
