"""G308 finite residual-quotient algorithms and independent-set measure controls."""
from itertools import product
import random

def parity(v):return v.bit_count()&1

def linear(rows,rhs,p):
    """One GF(2) solution, or None."""
    work=[[x,y] for x,y in zip(rows,rhs)]
    piv=[];k=0
    for i in range(p):
        j=next((j for j in range(k,len(work)) if (work[j][0]>>i)&1),None)
        if j is None:continue
        work[k],work[j]=work[j],work[k]
        for j in range(len(work)):
            if j!=k and (work[j][0]>>i)&1:
                work[j][0]^=work[k][0];work[j][1]^=work[k][1]
        piv.append(i);k+=1
    if any(not x and y for x,y in work):return None
    return sum(work[j][1]<<i for j,i in enumerate(piv))

def normal(rows):
    basis={}
    for v in rows:
        for i in sorted(basis,reverse=True):
            if (v>>i)&1:v^=basis[i]
        if v:basis[v.bit_length()-1]=v
    def reduce(v):
        for i in sorted(basis,reverse=True):
            if (v>>i)&1:v^=basis[i]
        return v
    return basis,reduce

def two_sat(clauses,n):
    # Literal (j,w) true iff t_j=w. None means constant false; True true.
    adj=[[] for _ in range(2*n)];rev=[[] for _ in adj]
    def arrow(a,b):adj[a].append(b);rev[b].append(a)
    for C in clauses:
        if True in C:continue
        L=[2*j+w for j,w in C if j is not None]
        if not L:return None
        if len(L)==1:L*=2
        a,b=L;arrow(a^1,b);arrow(b^1,a)
    seen=set();order=[]
    def dfs(x):
        if x in seen:return
        seen.add(x)
        for y in adj[x]:dfs(y)
        order.append(x)
    for x in range(2*n):dfs(x)
    comp={}
    def label(x,i):
        if x in comp:return
        comp[x]=i
        for y in rev[x]:label(y,i)
    for i,x in enumerate(reversed(order)):label(x,i)
    if any(comp[2*j]==comp[2*j+1] for j in range(n)):return None
    return [int(comp[2*j+1]>comp[2*j]) for j in range(n)]

def quotient_join(forms, clauses, E, p):
    # clauses contain at most two literals (coordinate index, required bit).
    eb,reduce=normal(E);assert len(eb)==len(E)
    representatives={}
    for f in forms:
        q=reduce(f)
        if q:representatives.setdefault(q,f)
    W=list(representatives.values())
    assert len(normal([reduce(f) for f in W])[0])==len(W)
    e_map={}
    for mask in range(1<<len(E)):
        v=0
        for j,e in enumerate(E):
            if (mask>>j)&1:v^=e
        e_map[v]=mask
    mapped=[]
    for f in forms:
        w=representatives.get(reduce(f),0)
        mapped.append((W.index(w) if w else None,e_map[f^w]))
    for a in range(1<<len(E)):
        C=[]
        for cl in clauses:
            Q=[]
            for i,b in cl:
                j,mask=mapped[i];b^=parity(mask&a)
                if j is None:
                    if b==0:Q=[True];break
                else:Q.append((j,b))
            C.append(Q)
        t=two_sat(C,len(W))
        if t is not None:
            u=linear(E+W,[(a>>j)&1 for j in range(len(E))]+t,p)
            assert u is not None
            return u
    return None

def verify(u,forms,clauses):
    return all(any(parity(forms[i]&u)==v for i,v in cl) for cl in clauses)

def cover(E,r):
    if r<0:return None
    if not E:return set()
    a,b=next(iter(E))
    for v in (a,b):
        ans=cover({e for e in E if v not in e},r-1)
        if ans is not None:return ans|{v}
    return None

def main():
    rnd=random.Random(308)
    cases=0
    for p in range(1,9):
        for trial in range(40):
            r=rnd.randrange(min(3,p)+1)
            B=[1<<i for i in range(p)]
            for _ in range(10):
                if p>1:
                    a,b=rnd.sample(range(p),2);B[a]^=B[b]
            E=B[:r];W=B[r:]
            forms=[]
            for _ in range(1+rnd.randrange(8)):
                f=rnd.choice([0]+W)
                for e in E:
                    if rnd.randrange(2):f^=e
                forms.append(f)
            C=[[(rnd.randrange(len(forms)),rnd.randrange(2)) for i in range(rnd.choice((1,2)))]
               for _ in range(rnd.randrange(8))]
            ans=quotient_join(forms,C,E,p)
            assert (ans is not None)==any(verify(u,forms,C) for u in range(1<<p))
            if ans is not None:assert verify(ans,forms,C)
            graph={(a,b) for a in range(p) for b in range(a+1,p)
                   if any((f>>a)&1 and (f>>b)&1 for f in forms)}
            U=cover(graph,r)
            if U is not None:
                ans2=quotient_join(forms,C,[1<<j for j in sorted(U)],p)
                assert (ans2 is not None)==(ans is not None)
            cases+=1
    for m in (2,3):
        d=m*m
        E={(i*m+j,i*m+j+1) for i in range(m) for j in range(m-1)}|{
           (i*m+j,(i+1)*m+j) for i in range(m-1) for j in range(m)}
        inds=[x for x in range(1<<d) if all(not((x>>i)&1 and (x>>j)&1) for i,j in E)]
        for zero in range(1<<d):
            pool=[x for x in inds if not(x&zero)]
            for v in range(d):
                if not((zero>>v)&1):
                    assert 17*sum((x>>v)&1 for x in pool)>=len(pool)
        for e in E:
            u,v=e
            remain=[f for f in E if set(f).isdisjoint(e) and all(tuple(sorted((a,b))) not in E
                      for a in e for b in f)]
            for a,b in remain:
                for pattern in (0,1,2):
                    pool=[x for x in inds if (((x>>a)&1)+2*((x>>b)&1))!=pattern]
                    for ptn in (0,1,2):
                        assert 1024*sum((((x>>u)&1)+2*((x>>v)&1))==ptn for x in pool)>=len(pool)
    print(f"G308 finite checks passed: {cases} quotient joins, basis-cover checks and grid measure inequalities")
if __name__=="__main__":main()
