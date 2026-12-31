"""Actual raw SAT local-profile witnesses, factored macro replay, and
layered local-witness reachability controls. Tiny finite fixtures only."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3217_C3224/D3218'))
from rank_sat import CNF,N

def tagged_clauses(tag):
    return [[(0,True),(0,False)]if b else [(0,False),(0,True)] for b in tag]
def payload(h,start):
    f=[[(0,True)]]
    if sum(h)%2!=start:f.append([(0,False)])
    return N.encode_formula(f+tagged_clauses(h))
def switch(j):
    return N.encode_formula([[(0,True)]]+[[(0,True),(0,False)]]*(j+1))
def compile_local(d,a,b,start):
    C=CNF(2*d+2);c=2*d;z=c+1
    for j in range(d):C.clauses.append([(j,False),(d+j,True)])
    def NOT(x):return C.XOR(x,C.one)
    def OR(x,y):return C.XOR(C.XOR(x,y),C.AND(x,y))
    dp=[C.one]+[C.zero]*d;par=C.zero
    for j in range(d):
        dp=[OR(C.AND(dp[k],NOT(j)),C.AND(dp[k-1],j) if k else C.zero)
            for k in range(d+1)]
        par=C.XOR(par,j)
    C.clauses.append([(dp[a],True)])
    C.clauses.extend([[(c,False),(par,bool(start))],[(c,False),(z,True)],[(c,bool(b))]])
    C.clauses.extend([[(i,True),(i,False)]for i in range(C.next)])
    return C
d=2;tables={};localchecks=feasible=0
for s in (0,1):
    table={}
    for a,b in product(range(d+1),(0,1)):
        C=compile_local(d,a,b,s);raw=N.encode_formula(C.clauses)
        for v in product((0,1),repeat=C.nb):
            h=v[:d];w=v[d:2*d];c,z=v[-2:]
            good=all(not bit or N.raw_verify(switch(j),(w[j],)) for j,bit in enumerate(h))
            want=good and (not c or N.raw_verify(payload(h,s),(z,))) and sum(h)==a and c==b
            out=C.eval(v);ok=N.raw_verify(raw,out)
            assert ok==want;localchecks+=1
            if ok:table[(a,b)]=(C,out);feasible+=1
    a,b=max(table);assert a==d and b==int(s==0)
    tables[s]=(a,b,*table[a,b])
state=0;blocks=8;local_rows=0
for i in range(blocks):
    a,b,C,out=tables[state];h=out[:d]
    tag=tuple((i>>j)&1 for j in range(3))
    raw=N.encode_formula(C.clauses+tagged_clauses(tag));assert N.raw_verify(raw,out)
    assert all(h) and bool(b)==any(N.raw_verify(payload(h,state),(z,))for z in (0,1))
    state=b;local_rows+=1
assert state==0
print('actual local profile templates',2*(d+1)*2,'assignment comparisons',localchecks,'genuine feasible',feasible,'macro replay rows',local_rows)
print('factored roster budget',blocks*2*(d+1)*2,'global product',((d+1)*2)**blocks)

# Layered local NP edge path with deliberately omitted ambient-positive witnesses.
L=5;W=3;edge={};available={};omitted=0
for i,s,b,q in product(range(L),range(W),(0,1),range(W)):
    ix=((i*W+s)*2+b)*W+q
    raw=N.encode_formula([[(0,True)]]+tagged_clauses([(ix>>j)&1 for j in range(7)]))
    assert N.raw_verify(raw,(1,));edge[i,s,b,q]=raw
    yes=(11*i+7*s+5*b+3*q)%7 in (0,1,2,3)
    available[i,s,b,q]=(1,)if yes else None;omitted+=not yes
paths=0;positive=0
for y in product((0,1),repeat=L):
    dp={0:(0,)}
    for i,b in enumerate(y):
        nd={}
        for s,path in dp.items():
            for q in range(W):
                w=available[i,s,b,q]
                if w is not None:
                    assert N.raw_verify(edge[i,s,b,q],w)
                    nd[q]=path+(q,)
        dp=nd
    truth=False
    for mid in product(range(W),repeat=L-1):
        p=(0,)+mid+(W-1,)
        if all(available[i,p[i],b,p[i+1]] is not None for i,b in enumerate(y)):
            truth=True;break
    assert ((W-1)in dp)==truth
    if truth:
        p=dp[W-1]
        assert all(N.raw_verify(edge[i,p[i],b,p[i+1]],available[i,p[i],b,p[i+1]])for i,b in enumerate(y))
        positive+=1
    paths+=1
print('local raw edge queries',len(edge),'ambient-positive omitted',omitted,'input words',paths,'represented positive paths',positive)

# Positive-only profile feasibility predicates are monotone in threshold.
# Actual YES rows represented by constant witness; NO unrestricted.
masks=[]
for B0 in range(32):
    valid=set()
    for h in product((0,1),repeat=3):
        qs=(2,9,21)
        if any(bit and q>B0 for bit,q in zip(h,qs)):continue
        q2=4+sum(bit*(1<<j)for j,bit in enumerate(h))*3
        for bit in (0,1):
            if bit and q2>B0:continue
            valid.add((sum(h),bit))
    masks.append(valid)
assert all(a<=b for a,b in zip(masks,masks[1:]))
assert len(set(map(frozenset,masks)))<=(3+1)*2+1
print('threshold possibilities',len(masks),'distinct frozen profile masks',len(set(map(frozenset,masks))))
