#!/usr/bin/env python3
"""R550 exact actual-clause support mask DP and dependency preservation."""
from itertools import combinations
from random import Random
from monorig534 import actual_cube,gate_values
from forced520 import cnf,V

def dp(clauses,K,ok,anchor):
    D={(0,False):(0,())}
    for i,(mask,has,w) in enumerate(clauses):
        T=dict(D)
        for (e,g),(cost,I) in D.items():
            key=(e|mask,g or has);new=(cost+w,I+(i,))
            if key not in T or new<T[key]:T[key]=new
        D=T
    sols=[(cost+(0 if g else anchor),I,e) for (e,g),(cost,I) in D.items() if ok(e)]
    return min(sols) if sols else None

def brute(clauses,K,ok,anchor):
    S=[]
    for bits in range(1<<len(clauses)):
        e=g=w=0;I=[]
        for j,(M,G,W) in enumerate(clauses):
            if bits>>j&1:e|=M;g|=G;w+=W;I.append(j)
        if ok(e):S.append((w+(0 if g else anchor),tuple(I),e))
    return min(S) if S else None

def deps(rows,K):
    # Basis of actual left kernel, then project to first K negative pool positions.
    p={};D=[]
    for i,x in enumerate(rows):
        w=1<<i
        while x:
            k=x.bit_length()-1
            if k not in p:p[k]=(x,w);break
            y,z=p[k];x^=y;w^=z
        if not x:D.append(w)
    return D,[w&((1<<K)-1) for w in D]

def eq(x,y,B):return all(((x^y)&w).bit_count()%2==0 for w in B)
def main():
    rng=Random(550);N=240;strict=0
    for _ in range(N):
        K=rng.randrange(1,7);q=rng.randrange(1,10);full=(1<<K)-1
        C=[(rng.randrange(1<<K),rng.randrange(2),rng.randrange(1,20)) for _ in range(q)];C.append((full,True,rng.randrange(5,30)))
        # Genuine finite sample output vectors; feature degree1 (constant+bits).
        l=rng.randrange(1,5);rows=[1|(rng.randrange(1<<6)<<1) for _ in range(K+l)]
        D,B=deps(rows,K);anchor=rng.randrange(1,10)
        funcs=[lambda e:e==full,lambda e:eq(e,full,B)]
        if any(w.bit_count()%2 for w in B):
            a=next(w for w in B if w.bit_count()%2);funcs.append(lambda e:(e&a).bit_count()%2==1)
        for f in funcs:
            x=dp(C,K,f,anchor);y=brute(C,K,f,anchor);assert x==y
        sep=dp(C,K,funcs[0],anchor);allp=dp(C,K,funcs[1],anchor);strict+=allp[0]<sep[0]
        e=allp[2];truth_new=((~e)&full)|(((1<<l)-1)<<K);truth_old=((1<<l)-1)<<K
        assert all((w&truth_new).bit_count()%2==(w&truth_old).bit_count()%2 for w in D)
    # Real forced monomial graph source (64 ordinary native histories checked by R534).
    A=actual_cube(False);m=3;h=6;mons=[s for s in range(1,1<<h) if s.bit_count()<=2];names={s:m+i+1 for i,s in enumerate(mons)}
    # Degree1 in full encoded outputs evaluates tag degree<=2 in this source.
    # Vary t2,t3,t4, fix t1=1; XOR all 8 is a genuine dependence.
    Vt=15;P=[1|(t<<1) for t in range(7)]+[14];K=len(P);full=(1<<K)-1;tags=P+[Vt]
    z=[A[t]|(gate_values(t,h,2)<<m) for t in tags];rows=[1|(v<<1) for v in z];D,B=deps(rows,K)
    assert any(w.bit_count()%2 for w in B)
    clause_names=[names[1<<j] for j in range(4)];mstar=max(clause_names);X=cnf([[j] for j in clause_names]);strings=[''.join(str(v>>j&1) for j in range(mstar)) for v in z]
    assert V(X,strings[-1]) and all(not V(X,s) for s in strings[:-1])
    C=[]
    for j in clause_names:
        mask=sum(1<<i for i,v in enumerate(z[:K]) if not(v>>(j-1)&1));C.append((mask,j==mstar,len(cnf([[j]]))))
    tau=len(cnf([[mstar,-mstar]]));sep=dp(C,K,lambda e:e==full,tau);opt=dp(C,K,lambda e:eq(e,full,B),tau)
    assert len(sep[1])==4 and len(opt[1])==3 and opt[0]<sep[0]
    subset=cnf([[clause_names[i]] for i in opt[1]]);assert V(subset,strings[-1])
    print(f'R550: {N} exhaustive mask/anchor and dependency-preserving corpora ({strict} strict savings); 64 actual serialized monomial family histories, genuine fixture 4-clause pool separator vs 3-clause full-dependency support ({sep[0]}→{opt[0]} bits).')
if __name__=='__main__':main()
