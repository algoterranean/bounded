from itertools import product
from random import Random
from math import prod

def components(C):
    adj=[set() for _ in C]
    for i,A in enumerate(C):
        for j,B in enumerate(C[:i]):
            if any(v in B and B[v]!=r for v,r in A.items()):
                adj[i].add(j);adj[j].add(i)
    todo=set(range(len(C)));ans=[]
    while todo:
        i=todo.pop();seen={i};stack=[i]
        while stack:
            for j in adj[stack.pop()]&todo:
                todo.remove(j);seen.add(j);stack.append(j)
        ans.append([C[k] for k in sorted(seen)])
    return ans

def valid(z,C):return not any(all(z[v]==r for v,r in c.items()) for c in C)
def rank(a,p):
    a=[list(row) for row in a]
    if not a:return 0
    k=0
    for j in range(len(a[0])):
        i=next((i for i in range(k,len(a)) if a[i][j]%p),None)
        if i is None:continue
        a[i],a[k]=a[k],a[i];v=pow(a[k][j]%p,-1,p)
        a[k]=[(x*v)%p for x in a[k]]
        for i in range(k+1,len(a)):
            v=a[i][j]%p
            if v:a[i]=[(x-v*y)%p for x,y in zip(a[i],a[k])]
        k+=1
        if k==len(a):break
    return k

def test(w,C,rng):
    n=len(w);P=components(C)
    uses=[{j for j,cs in enumerate(P) if any(v in c for c in cs)} for v in range(n)]
    shared=[v for v in range(n) if len(uses[v])>1]
    vals={v:{c[v] for c in C if v in c} for v in shared}
    assert all(len(s)==1 for s in vals.values())
    a={v:next(iter(vals[v])) for v in shared}
    W={v:(sum(w[v])-w[v][a[v]],w[v][a[v]]) for v in shared}
    alph=[range(len(x)) for x in w];free=prod(sum(w[v]) for v in range(n) if not uses[v])
    weight=lambda z:prod(w[v][r] for v,r in z.items())
    Z=0; marg=[0]*len(P);total=prod(map(sum,w))
    for t in product(*alph):
        z=dict(enumerate(t));q=weight(z)
        if valid(z,C):Z+=q
        for j,cs in enumerate(P):
            if valid(z,cs):marg[j]+=q
    if P:assert Z*total**(len(P)-1)>=prod(marg)
    F=[];mon=0
    for j,cs in enumerate(P):
        incident=[v for v in shared if j in uses[v]]
        private=[v for v in range(n) if uses[v]=={j}]
        f={}
        for bits in product((0,1),repeat=len(incident)):
            B=dict(zip(incident,bits));z0={v:(a[v] if B[v] else -1) for v in incident}
            f[bits]=sum(weight(z) for vals in product(*(alph[v] for v in private)) for z in [dict(zip(private,vals))] if valid(z0|z,cs))
        for x,y in product(f,repeat=2):
            if all(a<=b for a,b in zip(x,y)):assert f[x]>=f[y];mon+=1
        F.append((incident,f))
    zz=0
    for bits in product((0,1),repeat=len(shared)):
        B=dict(zip(shared,bits))
        zz+=prod(W[v][B[v]] for v in shared)*prod(f[tuple(B[v] for v in incident)] for incident,f in F)
    assert Z==zz*free
    # separator rank between actual side valid local concrete configurations,
    # represented by one row per realized compressed bit pattern (duplicates
    # from individual private configurations would not change rank).
    cut=rng.randrange(len(P)+1);left=set(range(cut));right=set(range(cut,len(P)))
    sep=[v for v in shared if uses[v]&left and uses[v]&right and len(w[v])>1]
    A=[]
    for side in (left,right):
        # supports use only variables in this side, shared values otherwise free.
        Vs=[v for v in range(n) if uses[v]&side]
        cs=[c for j in side for c in P[j]]
        masks=set()
        for vals in product(*(alph[v] for v in Vs)):
            z=dict(zip(Vs,vals))
            if valid(z,cs):masks.add(tuple(int(z[v]==a[v]) for v in sep))
        assert all(y in masks for x in masks for y in product((0,1),repeat=len(sep)) if all(b<=c for b,c in zip(y,x)))
        A.append(masks)
    M=[[int(x==y) for y in A[1]] for x in A[0]]
    for p in (2,3):assert rank(M,p)==len(A[0]&A[1])
    return mon,len(shared),len(sep),int(Z>0 and P and Z*total**(len(P)-1)>prod(marg))
def main():
    rng=Random(567);mon=share=sep=strict=0
    # force nontrivial cross-component consistent couplings in half of trials.
    for i in range(400):
        n=5;w=[[rng.randrange(1,5) for j in range(rng.randrange(2,4))] for v in range(n)]
        if i%2==0:
            C=[{0:1,j:1} for j in range(1,n)]
            if i%4==0:C += [{0:1,1:0,2:1}]
        else:
            C=[]
            for j in range(rng.randrange(1,9)):
                C.append({v:rng.randrange(len(w[v])) for v in rng.sample(range(n),rng.randrange(1,4))})
        M,S,T,X=test(w,C,rng);mon+=M;share+=bool(S);sep+=bool(T);strict+=X
    print(f'weighted exact contractions=400; factor monotonicity checks={mon}; nontrivial shared cases={share}; nontrivial cut cases={sep}; strict association cases={strict}; rank checks=800')
if __name__=='__main__':main()
