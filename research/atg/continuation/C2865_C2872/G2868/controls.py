"""Exact Czerner multiset macrosteps and backwards protocol for G2860 prisms."""
from pathlib import Path
import itertools,collections,random,sys
P=Path(__file__).resolve().parents[2]/'C2857_C2864/G2860/controls.py'
ns={'__file__':str(P)};src=P.read_text();exec(src[:src.index('test(3,[(1,2,3)')],ns)
prism,raw,proof,V,sat=(ns[x] for x in ('prism','raw','proof','V','sat'))
def decode_marked(w):
    b=V.unmark(w);assert b is not None and len(b)%3==0
    ts=[4*b[i]+2*b[i+1]+b[i+2] for i in range(0,len(b),3)]
    row=[];i=0
    while i<len(ts):
        assert ts[i]==0;i+=1;c=[]
        while ts[i]!=1:
            assert ts[i] in (2,3);sign=1 if ts[i]==2 else -1;i+=1
            k=0
            while ts[i]==4:k+=1;i+=1
            assert k>0 and ts[i]==5;i+=1;c.append(sign*k)
        i+=1;row.append(tuple(sorted(c)))
    return row
def R(A,x):
    P=[(c,k) for c,k in A.items() if x in c];N=[(c,k) for c,k in A.items() if -x in c]
    assert all(c.count(x)+c.count(-x)<=1 for c,k in A.items())
    B=collections.Counter({c:k for c,k in A.items() if x not in c and -x not in c})
    for c,k in P:
        for d,l in N:
            z=tuple(sorted([v for v in c if v!=x]+[v for v in d if v!=-x]))
            B[z]+=k*l
    return B
def C(A,x):
    assert all(c.count(x)+c.count(-x)<=2 for c,k in A.items())
    B=collections.Counter()
    for c,k in A.items():
        if x in c and -x in c:continue
        z=[v for v in c if abs(v)!=x]
        if x in c:z.append(x)
        if -x in c:z.append(-x)
        B[tuple(sorted(z))]+=k
    return B
def check_group(ed,processed,A):
    # independent connected groups after processed edges (union-find)
    comp={v:v for e in ed.values() for v in e}
    for e in processed:
        a,b=ed[e];j=comp[a];l=comp[b]
        if j!=l:comp={v:(j if t==l else t) for v,t in comp.items()}
    groups=collections.defaultdict(set)
    for v,j in comp.items():groups[j].add(v)
    expected=collections.Counter()
    for G in groups.values():
        scope=[e for e,(u,v) in ed.items() if e not in processed and (u in G or v in G)]
        cross=[e for e in scope if (ed[e][0] in G)!=(ed[e][1] in G)]
        for bits in itertools.product((0,1),repeat=len(scope)):
            a=dict(zip(scope,bits))
            if sum(a[e] for e in cross)%2!=int(0 in G):
                expected[tuple(sorted(-e if a[e] else e for e in scope))]+=1
    assert A==expected
    assert max(A.values(),default=0)<=1
def trail(ed,U,order):
    A=collections.Counter(U);check_group(ed,set(),A);states=[A];ops=[];done=set()
    for i,x in enumerate(order):
        A=R(A,x);ops.append(('R',x));states.append(A)
        for y in order[i+1:]:
            A=C(A,y);ops.append(('C',y));states.append(A)
        done.add(x);check_group(ed,done,A)
    assert A==collections.Counter({():1})
    return states,ops

def mul(a,b,q):
    out=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):out[i+j]=(out[i+j]+u*v)%q
    return out
def evalp(a,x,q):return sum(v*pow(x,i,q) for i,v in enumerate(a))%q
def coeff(A,x,sigma,q):
    out=[0]*7
    for c,k in A.items():
        f=[k%q]
        for l in c:
            if l==x:g=[1,-1]
            elif l==-x:g=[0,0,0,1]
            elif l>0:g=[1-sigma[l]]
            else:g=[pow(sigma[-l],3,q)]
            f=mul(f,g,q)
        assert len(f)<=7
        for i,v in enumerate(f):out[i]=(out[i]+v)%q
    return out
def ev(A,sigma,q):
    out=0
    for c,k in A.items():
        v=k
        for l in c:v=v*((1-sigma[l]) if l>0 else pow(sigma[-l],3,q))%q
        out=(out+v)%q
    return out
def gamma(a,q):
    assert all(a[i]==0 for i in (2,4,5,6))
    return [(-a[3]*a[1]+a[1]+a[0])%q]
def delta(a,q):
    assert a[5]==0
    return [a[0],(a[2]+a[1])%q,0,(a[6]+a[4]+a[3])%q]
def backward(states,ops,N,q,seed):
    rng=random.Random(seed)
    sigma={i:rng.randrange(q) for i in range(1,N+1)}
    w=states[-1][()]%q
    assert w!=0
    n=0
    for j in reversed(range(len(ops))):
        typ,x=ops[j];a=coeff(states[j],x,sigma,q)
        b=gamma(a,q) if typ=='R' else delta(a,q)
        # exact coefficient commutation at arbitrary nonbinary choices
        assert evalp(b,sigma[x],q)==w==ev(states[j+1],sigma,q)
        for t in (0,1,2,3):
            sig={**sigma,x:t}
            assert evalp(a,t,q)==ev(states[j],sig,q)
            assert evalp(b,t,q)==ev(states[j+1],sig,q)
            n+=2
        # Tamper constant coefficient => immediate failed operator claim.
        fake=a.copy();fake[0]=(fake[0]+1)%q
        fb=gamma(fake,q) if typ=='R' else delta(fake,q)
        assert evalp(fb,sigma[x],q)!=w
        r=rng.randrange(q);sigma[x]=r;w=evalp(a,r,q)
    assert w==ev(states[0],sigma,q)
    return n
total=0
for m,F0 in [(3,[(1,2,3),(-1,2,4)]),(3,[(1,2,3),(-1,-2,-3),(2,3,4)]),(4,[(1,2,3),(-1,4,5),(2,-4,5)])]:
    ed,adj,T,D,U,blocks,order=prism(m)
    F=[tuple(sorted(D[abs(l)-1] if l>0 else -D[abs(l)-1] for l in c)) for c in F0]
    # actual clause inclusion in original combined raw formula: reconstruct
    # literal occurrences from historical parser used by original encoder
    # and check exact native proof from U-only active set.
    assert set(U)<=set(U+F)
    fw=proof(U,F,order)
    actual=decode_marked(fw)
    assert collections.Counter(actual)==collections.Counter(sorted(set(U+F)))
    selected=decode_marked(raw(U))
    assert collections.Counter(selected)<=collections.Counter(actual)
    assert decode_marked(raw(selected))==selected
    assert not collections.Counter(selected+[(999,)])<=collections.Counter(actual)
    # reverse path-decomposition last-bag elimination order
    order=[]
    for i in range(m):
        order.append(3*i+3)
        if i:order.extend((3*(i-1)+1,3*(i-1)+2))
    order.extend((3*(m-1)+1,3*(m-1)+2))
    states,ops=trail(ed,U,order)
    for q in (65537,2147483647):
        for seed in range(3):
            total+=backward(states,ops,len(ed),q,seed+2868)
    print('prism',m,'macrosteps',len(ops),'max distinct support',max(map(len,states)),
          'max temporary multiplicity',max(max(s.values(),default=0) for s in states),'final count',states[-1][()])
# Exact group invariant independent of order on small finite prism, randomized
# order can have wider support but count always 1.
ed,adj,T,D,U,blocks,order=prism(3);rng=random.Random(2868)
for _ in range(40):
    rng.shuffle(order)
    states,ops=trail(ed,U,order)
print('backwards commutation comparisons',total,'and 40 arbitrary-order exact final-singleton controls')
