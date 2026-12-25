from itertools import product
from random import Random

def rank(a,p):
    a=[list(row) for row in a]
    if not a:return 0
    k=0
    for j in range(len(a[0])):
        i=next((i for i in range(k,len(a)) if a[i][j]%p),None)
        if i is None:continue
        a[i],a[k]=a[k],a[i];v=pow(a[k][j]%p,-1,p)
        a[k]=[x*v%p for x in a[k]]
        for i in range(k+1,len(a)):
            v=a[i][j]%p
            if v:a[i]=[(x-v*y)%p for x,y in zip(a[i],a[k])]
        k+=1
        if k==len(a):break
    return k

def ideal(A):
    return all(b in A for a in A for b in range(a+1) if b&a==b)
def disj(A,B):
    return [[int(not a&b) for b in B] for a in A]
def zeta(w,p):
    v=list(w)
    for j in range(p):
        for x in range(1<<p):
            if not x>>j&1:v[x]+=v[x|(1<<j)]
    return v

def main():
    checks=counter=0;rng=Random(559)
    for p in range(4):
        U=range(1<<p)
        ideals=[{a for a in U if s>>a&1} for s in range(1<<(1<<p))]
        ideals=[A for A in ideals if ideal(A)]
        for A in ideals:
            for B in ideals:
                for q in (2,3):
                    assert rank(disj(A,B),q)==len(A&B);checks+=1
        for _ in range(300):
            A={a for a in U if rng.randrange(2)};B={b for b in U if rng.randrange(2)}
            for q in (2,3):
                R=rank(disj(A,B),q)
                assert R<=min(len(A),len(B))
                assert (R==1<<p)==(len(A)==len(B)==1<<p)
                if R!=len(A&B):counter+=1
    countchecks=rankchecks=0
    for _ in range(300):
        n=4;L=list(product(range(3),repeat=2));R=L
        # random explicit forbidden partial-row supports; first two groups left.
        conflicts=[]
        for j in range(rng.randrange(9)):
            ids=rng.sample(range(n),rng.randrange(1,n+1))
            conflicts.append({i:rng.randrange(3) for i in ids})
        def has(z,C):return all(z[i]==r for i,r in C.items())
        localL=[C for C in conflicts if all(i<2 for i in C)]
        localR=[{i-2:r for i,r in C.items()} for C in conflicts if all(i>=2 for i in C)]
        cross=[C for C in conflicts if any(i<2 for i in C) and any(i>=2 for i in C)]
        p=len(cross)
        L2=[x for x in L if not any(has(x,C) for C in localL)]
        R2=[y for y in R if not any(has(y,C) for C in localR)]
        a=[sum((1<<i) for i,C in enumerate(cross) if has(x,{j:r for j,r in C.items() if j<2})) for x in L2]
        b=[sum((1<<i) for i,C in enumerate(cross) if has(y,{j-2:r for j,r in C.items() if j>=2})) for y in R2]
        direct=[[int(not any(has(x+y,C) for C in conflicts)) for y in R] for x in L]
        assert [[int(not any(has(x+y,C) for C in conflicts)) for y in R2] for x in L2]==disj(a,b)
        wa=[a.count(i) for i in range(1<<p)];wb=[b.count(i) for i in range(1<<p)]
        la=zeta(wa,p);rb=zeta(wb,p)
        Z=sum((-1)**i.bit_count()*la[i]*rb[i] for i in range(1<<p))
        assert Z==sum(map(sum,direct));countchecks+=1
        for q in (2,3):
            assert rank(direct,q)==rank(disj(set(a),set(b)),q);rankchecks+=1
    print(f'ideal rank identities={checks}; arbitrary-mask unequal-intersection examples={counter}; exact forbidden-vector counts={countchecks}; exact rank reductions={rankchecks}')
if __name__=='__main__':main()
