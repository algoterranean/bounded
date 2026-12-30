"""Actual historical raw trie CNF, mixed cyclic place zero certificates.
No SAT oracle and no auxiliary variables."""
from pathlib import Path
from math import lcm, gcd, prod
from random import Random
from itertools import product
import sys
C0=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C0/"C2009_C2016/G2012"))
import outer as Q
rng=Random(2630)

def bits(a,n): return tuple((a>>i)&1 for i in range(n))
def addr(b): return sum(x<<i for i,x in enumerate(b))
def trie(W,n):
    leaves={bits(e,n) for e in W};prefix={()}
    out=[]
    for k in range(n):
        nxt={a[:k+1] for a in leaves}
        for pre in prefix:
            for b in (0,1):
                child=pre+(b,)
                if child not in nxt:out.append([(i,1-a) for i,a in enumerate(child)])
        prefix=nxt
    # Explicitly keep literal original width, even if a suffix coordinate
    # happens to be a don't-care of this finite support.
    out.append([(n-1,0),(n-1,1)])
    return out

def attack(places):
    C=lcm(*(c for q,c in places));p=[1]
    for q,c in places:
        v=[0]*(len(p)+(C-1)*q)
        for e,a in enumerate(p):
            for r in range(C):v[e+r*q]=(v[e+r*q]+a)%C
        p=v
    D=len(p)-1
    L=(D+1)*lcm(*(q for q,c in places))
    W={e+r*L for e,a in enumerate(p) for r in range(a)}
    assert 0 in W and len(W)==sum(p) and max(W)<C*L
    n=max(1,(C*L-1).bit_length())
    return W,n,trie(W,n),D,C,L

def syndrome(W,q,c):
    v=[0]*q
    for x in W:v[x%q]=(v[x%q]+1)%c
    return v

# Exact polynomial arithmetic in scalar ring Z/c and cyclic ring vector.
def poly_mul(a,b,c):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]=(v[i+j]+x*y)%c
    while len(v)>1 and not v[-1]:v.pop()
    return v

def rmul(a,b,c):
    q=len(a);v=[0]*q
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[(i+j)%q]=(v[(i+j)%q]+x*y)%c
    return v

def radd(a,b,c):return [(x+y)%c for x,y in zip(a,b)]
def rscale(a,s,c):return [(x*s)%c for x in a]
def mono(q,i):a=[0]*q;a[i%q]=1;return a
def weight(q,c,i,x):
    v=[0]*q;v[0]=(1-x)%c;v[pow(2,i,q)]=(v[pow(2,i,q)]+x)%c
    return v

def clausepoly(F,x,cur,c):
    p=[1]
    for clause in F:
        f=[1]
        for i,b in clause:
            if i==cur:a=[1,-1] if b else [0,1]
            else:a=[1-x[i] if b else x[i]]
            f=poly_mul(f,a,c)
        h=[(-a)%c for a in f];h[0]=(h[0]+1)%c
        p=poly_mul(p,h,c)
        if p==[0]:break
    return p

def raw_eval(F,x,q,c):
    k=1
    for cl in F:
        a=prod((1-x[i]) if s else x[i] for i,s in cl)%c
        k=k*(1-a)%c
    r=mono(q,0)
    for i,v in enumerate(x):r=rmul(r,weight(q,c,i,v),c)
    return rscale(r,k,c)

def partial_poly(F,W,n,cur,tail,q,c):
    # Previous assigned variables are the suffix of trie bit order.
    # Unassigned prefix length cur ranges only through prefixes of allowed leaves.
    pre={bits(w,n)[:cur] for w in W}
    one=mono(q,0);z=mono(q,pow(2,cur,q))
    v1=[(x-y)%c for x,y in zip(z,one)]
    res=[[0]*q for _ in range(sum(len(cl) for cl in F)+2)]
    for pre0 in pre:
        x=list(pre0)+[0]+list(tail)
        scalar=clausepoly(F,x,cur,c)
        if scalar==[0]:continue
        w=one
        for i,a in enumerate(x):
            if i!=cur:w=rmul(w,weight(q,c,i,a),c)
        w1=rmul(w,v1,c)
        for k,a in enumerate(scalar):
            res[k]=radd(res[k],rscale(w,a,c),c)
            res[k+1]=radd(res[k+1],rscale(w1,a,c),c)
    while len(res)>1 and not any(res[-1]):res.pop()
    return res,len(pre)

def ev(g,r,c):
    v=[0]*len(g[0])
    for a in reversed(g):v=radd(rscale(v,r,c),a,c)
    return v

def honest(F,W,n,q,c):
    tail=[];val=[0]*q;msgs=[];prefixes=0
    for cur in reversed(range(n)):
        g,s=partial_poly(F,W,n,cur,tail,q,c);prefixes+=s
        assert radd(ev(g,0,c),ev(g,1,c),c)==val
        r=rng.randrange(c)
        val=ev(g,r,c);tail=[r]+tail;msgs.append((g,r))
    assert val==raw_eval(F,tail,q,c)
    # Replay all actual endpoint equations and final raw product.
    v=[0]*q;tail2=[]
    for g,r in msgs:
        assert radd(ev(g,0,c),ev(g,1,c),c)==v
        v=ev(g,r,c);tail2=[r]+tail2
    assert v==raw_eval(F,tail2,q,c)
    return len(msgs),prefixes,sum(len(g)*q for g,r in msgs)

families=[[(2,2)],[(2,3),(3,2)],[(2,4),(5,2)],[(2,2),(3,3),(6,6)],
          [(2,3),(3,3),(5,3),(6,3),(10,3),(15,3)]]
native=zero=rawbits=rounds=receipts=prefixes=coeffs=0
for J,places in enumerate(families):
    W,n,F,D,C,L=attack(places)
    f=Q.mark(Q.N.encode_formula(F));rawbits+=len(f)
    for w in W:
        assert Q.val(f,Q.mark(list(bits(w,n))));native+=1
    for _ in range(150):
        x=rng.randrange(1<<n)
        assert bool(Q.val(f,Q.mark(list(bits(x,n)))))==(x in W);native+=1
    if n<=11:
        for x in range(1<<n):
            assert bool(Q.val(f,Q.mark(list(bits(x,n)))))==(x in W);native+=1
    for q,c in places:
        assert syndrome(W,q,c)==[0]*q;zero+=1
        if J<3:
            r,s,k=honest(F,W,n,q,c);receipts+=1;rounds+=r;prefixes+=s;coeffs+=k
    print("places",places,"common C",C,"degree",D,"period bits",L.bit_length(),
          "witness bits",n,"support",len(W),"raw marked bits",len(f))
# Exact incidence budget on mixed pairwise-coprime places. C chosen
# to divide every actual bucket count, including zero buckets.
budgets=0;nontrivial=0
for n in range(2,9):
    for _ in range(75):
        W=set(rng.sample(range(1<<n),rng.randrange(1,min(45,1<<n)+1)))
        places=[]
        for q in (2,3,5,7,11):
            rows=[0]*q
            for w in W:rows[w%q]+=1
            c=gcd(*rows)
            places.append((q,c))
        L=prod(q**(c-1) for q,c in places)
        assert L<=(2**n-1)**(len(W)-1)
        nontrivial+=L>1;budgets+=1
# Constructed pairwise-place examples force a positive budget.
for pp in families[:3]:
    W,n,F,D,C,L=attack(pp)
    assert prod(q**(c-1) for q,c in pp)<=(2**n-1)**(len(W)-1)
    budgets+=1;nontrivial+=1
print("actual native checks",native,"zero cyclic places",zero,"raw marked bits",rawbits)
print("honest direct modular receipts",receipts,"rounds",rounds,
      "enumerated extendible prefixes",prefixes,"field coefficient cells",coeffs)
print("exact incidence budgets",budgets,"nontrivial budgets",nontrivial)
