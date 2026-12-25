"""Finite tests of exact distinct raw-word search and width congruences.
No SAT/source coverage is assumed from these abstract automata."""
from random import Random
from itertools import product
from math import gcd
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table
rng=Random(394)
def ec(e,v):
    out={v};todo=[v]
    while todo:
        for j in e[todo.pop()]:
            if j not in out:out.add(j);todo.append(j)
    return out
def prepare(V,e,t):
    clo=[ec(e,i) for i in range(V)]
    edges=[[set().union(*(clo[d] for s in clo[i] for d in t[s][b])) for b in (0,1)] for i in range(V)]
    return clo,edges
def find_exact(V,e,t,ends,n,B):
    clo,edges=prepare(V,e,t)
    prefixes={w[:i] for w in B for i in range(n+1)}|{''}
    D={(q,''):'' for q in clo[0]}
    for _ in range(n):
        new={}
        for (q,node),w in D.items():
            for b in (0,1):
                nxt=(node+str(b)) if node is not None else None
                if nxt not in prefixes:nxt=None
                for v in edges[q][b]:new.setdefault((v,nxt),w+str(b))
        D=new
    return next((w for (q,node),w in D.items() if q in ends and node not in B),None)
def brute(V,e,t,ends,n):
    clo,edges=prepare(V,e,t)
    out=[]
    for x in product('01',repeat=n):
        a=clo[0].copy()
        for b in x:a=set().union(*(edges[q][int(b)] for q in a))
        if a&ends:out.append(''.join(x))
    return set(out)
cases=0; found=0; exhausted=0
for case in range(300):
    V=rng.randrange(2,7);n=rng.randrange(0,8)
    e=[{j for j in range(V) if rng.randrange(9)==0} for _ in range(V)]
    t=[[{j for j in range(V) if rng.randrange(5)==0} for b in (0,1)] for _ in range(V)]
    ends={j for j in range(V) if rng.randrange(3)==0}
    actual=brute(V,e,t,ends,n)
    B=set()
    for _ in range(1+rng.randrange(8)):
        a=find_exact(V,e,t,ends,n,B)
        if a is None: assert B==actual;exhausted+=1;break
        assert a in actual and a not in B
        B.add(a);found+=1
    cases+=1
pump=0
for length in range(1,6):
    for k in range(1,21):
        L=(k-1).bit_length();u='0'*length;v='1'+'0'*(length-1)
        base=['001'+''.join(v if bit=='1' else u for bit in format(j,f'0{L}b'))+'101' for j in range(k)] if L else ['001101']
        # all splits and inserted repetition lengths identical.
        split=3+length*L
        for rep in range(5):
            expanded=[w[:split]+'101'*rep+w[split:] for w in base]
            assert len(set(expanded)) == k and len({len(w) for w in expanded})==1
            assert [w[:split]+w[split+3*rep:] for w in expanded]==base
            pump+=1
def m(q):return q+2+36*q*((q+1).bit_length()+12)
def width(q,k):return 3*((max(72,m(q)+k+2)+2)//3)
for q in range(1,100):
    assert len(table(q,lambda i,scan,a,b:(q+1,a,b,1,1,1,0)))+1==m(q)
fixed=0; short=0
for case in range(1600):
    b=rng.randrange(3,12);low=2**(b-1)-1;high=2**b-2
    q0=rng.randrange(low,high+1); k=rng.randrange(1,19);p0=rng.randrange(1,60)
    a=3*rng.randrange(0,1000)
    A=1+36*(b+12)
    # Early widths normally exceed 72; q>=3 already ensures it.
    explicit=[z for z in range((high-q0)//3+1) if width(q0+3*z,k)>=a and (width(q0+3*z,k)-a)%(3*p0)==0]
    congr=[z for z in range((high-q0)//3+1) if width(q0,k)+3*A*z>=a and (A*z-(a-width(q0,k))//3)%p0==0]
    assert explicit==congr
    if (a-width(q0,k))//3%gcd(A,p0):assert not explicit
    fixed+=1
    S=rng.randrange(2,300);p0=rng.randrange(1,1+2*S.bit_length())
    k=rng.randrange(1,11);a=3*rng.randrange(1,50)
    qmin=max(S*S,a,3*p0+1)
    b0=qmin.bit_length()+2
    B=b0+(-12-b0)%p0
    q0=2**(B-1)-1
    assert q0>=qmin
    A=1+36*(B+12);assert A%p0==1%p0
    z=((a-width(q0,k))//3)%p0
    q=q0+3*z
    assert (q+1).bit_length()==B and width(q,k)>=a and (width(q,k)-a)%(3*p0)==0
    short+=1
print("PI192 exact NFA cases",cases,"distinct selected",found,"exhaustion checks",exhausted,"pump checks",pump,"fixed bands",fixed,"short alignments",short)
