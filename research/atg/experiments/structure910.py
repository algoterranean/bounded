#!/usr/bin/env python3
"""Finite weighted clique blowup and actual private-pair/backdoor controls."""
from itertools import permutations,product,combinations
from pathlib import Path
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V
rng=random.Random(910)
def elim_weight(weights,edges):
    n=len(weights);best=sum(weights)
    for order in permutations(range(n)):
        A=[set() for _ in range(n)]
        for u,v in edges:A[u].add(v);A[v].add(u)
        largest=0
        for u in order:
            N=A[u].copy();largest=max(largest,weights[u]+sum(weights[v] for v in N))
            if largest>=best:break
            for v,x in combinations(N,2):A[v].add(x);A[x].add(v)
            for v in N:A[v].discard(u)
            A[u].clear()
        else:best=min(best,largest)
    return best
blows=0
for _ in range(38):
    n=rng.randrange(1,5);w=[rng.randrange(1,3) for _ in range(n)]
    if sum(w)>7:continue
    E=[(i,j) for i,j in combinations(range(n),2) if rng.randrange(2)]
    copies=[];start=0
    for a in w:copies.append(list(range(start,start+a)));start+=a
    EE=[e for C in copies for e in combinations(C,2)]
    EE += [(a,b) for i,j in E for a in copies[i] for b in copies[j]]
    assert elim_weight(w,E)==elim_weight([1]*sum(w),EE);blows+=1
pairs=backdoors=fibers=0
for _ in range(100):
    # 4 disjoint width-3 clauses; complementary singleton-free clauses ensure polarity.
    C=[[3*i+1,3*i+2,3*i+3] for i in range(4)]
    C += [[-a,-b,-c] for a,b,c in C[:]]
    for j in range(4):
        names=rng.sample(range(1,13),3)
        C.append([x*rng.choice((-1,1)) for x in names])
    F=cnf(C);Cs,width=parse(F);assert Cs==C
    X=set();chosen=[]
    for i,D in enumerate(Cs):
        Y={abs(x) for x in D}
        if len(Y)==3 and not X&Y:chosen.append(i);X|=Y
    assert all(len(D)<=2 or X&{abs(x) for x in D} for D in Cs)
    backdoors+=1
    pv={i:abs(Cs[i][0]) for i in chosen}
    D={i:next(j for j,B in enumerate(Cs) if -Cs[i][0] in B) for i in chosen}
    I=[];seen=set()
    for i in chosen:
        if D[i] not in seen:I.append(i);seen.add(D[i])
    J=[]
    while I:
        i=min(I,key=lambda i:sum(j!=i and (pv[j] in map(abs,Cs[D[i]]) or pv[i] in map(abs,Cs[D[j]])) for j in I))
        J.append(i);I=[j for j in I if j!=i and pv[j] not in map(abs,Cs[D[i]]) and pv[i] not in map(abs,Cs[D[j]])]
    assert len(J)*15>=len(chosen)
    chosenclauses=[c for i in J for c in (i,D[i])]
    for i in J:
        assert [j for j in chosenclauses if pv[i] in map(abs,Cs[j])]==[i,D[i]]
        pairs+=1
    private={pv[i] for i in J};outside=set(range(1,width+1))-private
    for _ in range(8):
        pin={i:rng.randrange(2) for i in outside};free=0;impossible=False
        for i in J:
            a=any(abs(x)!=pv[i] and pin[abs(x)]==(x>0) for x in Cs[i])
            b=any(abs(x)!=pv[i] and pin[abs(x)]==(x>0) for x in Cs[D[i]])
            if not a and not b:impossible=True
            if a and b:free+=1
        count=0
        for bits in product((0,1),repeat=len(private)):
            val={**pin,**dict(zip(sorted(private),bits))}
            if V(F,''.join(str(val[j]) for j in range(1,width+1))):count+=1
        assert count==(0 if impossible else count) and count<=2**free
        fibers+=1
print(f'structure910 PASS: {blows} exact weighted clique-blowup treewidth fixtures, {backdoors} strong 2SAT covers, {pairs} opposite private pairs, {fibers} native paired-fiber bounds')
