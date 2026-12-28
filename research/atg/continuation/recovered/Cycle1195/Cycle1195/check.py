import random
from itertools import product
random.seed(1195)
# Partial matching oracle adversary against deterministic querying.
def adversary(N,queries,out):
    M=N//2
    C={};D={}
    for typ,i in queries:
        assert len(C)<M
        if typ=='C':
            if i not in C:
                y=next(j for j in range(M) if j not in D)
                C[i]=y;D[y]=i
        else:
            if i not in D:
                x=next(j for j in range(N) if j not in C)
                D[i]=x;C[x]=i
        assert all(D[y]==x for x,y in C.items())
    assert len(C)<M
    if out not in C:
        y=next(j for j in range(M) if j not in D)
        C[out]=y;D[y]=out
    assert D[C[out]]==out
    # Complete all queried partial values to arbitrary full oracle.
    c=[C.get(x,0) for x in range(N)]
    d=[D.get(y,0) for y in range(M)]
    assert d[c[out]]==out
    assert all(c[x]==y and d[y]==x for x,y in C.items())
    return len(C)
controls=0
for N in [4,8,16,32,64]:
    M=N//2
    for _ in range(12000):
        q=random.randrange(M)
        queries=[(t,random.randrange(N if t=='C' else M)) for t in random.choices(['C','D'],k=q)]
        adversary(N,queries,random.randrange(N));controls+=1
print('partial inverse-query histories and final protections:',controls)

# Prefix self-reduction in the witnessed decision challenge, with explicit
# finite functions rather than a claim to test cryptographic security.
def exact(f,y,p):
    return any(v==y and format(x,'02b').startswith(p) for x,v in enumerate(f))
def invert_by(A,y):
    prefix=''
    assert A[y,prefix]
    for _ in range(2):
        prefix+= '0' if A[y,prefix+'0'] else '1'
    return int(prefix,2)
def challenger(f,A):
    for y in sorted(set(f)):
        for k in range(3):
            for p in map(''.join,product('01',repeat=k)):
                if A[y,p] is None:return 'timeout',y,p,None
                actual=[x for x,v in enumerate(f) if v==y and format(x,'02b').startswith(p)]
                if not A[y,p] and actual:return 'wrong-no',y,p,actual[0]
                if A[y,p] and not actual:return 'wrong-yes',y,p,None
    return None
prefix_controls=0
counts={'timeout':0,'wrong-no':0,'wrong-yes':0,'all-correct':0}
for f in product(range(4),repeat=4):
    truth={(y,p):exact(f,y,p) for y in set(f) for k in range(3) for p in map(''.join,product('01',repeat=k))}
    assert challenger(f,truth) is None
    for y in set(f):assert f[invert_by(truth,y)]==y
    for key in truth:
        for bad in (None, not truth[key]):
            A=truth.copy();A[key]=bad
            kind,y,p,w=challenger(f,A)
            if kind=='timeout':assert bad is None and A[y,p] is None
            elif kind=='wrong-no':assert w is not None and f[w]==y and format(w,'02b').startswith(p)
            else:assert A[y,p] and not exact(f,y,p)
            counts[kind]+=1;prefix_controls+=1
    counts['all-correct']+=1
print('exact inversion-prefix controls:',prefix_controls+counts['all-correct'],counts)
# Budget implication and fixed-width pinning: if n<=c(log m)^h and
# (n+2)^d>m^b then d must be at least the indicated quotient.
import math
arith=0
for _ in range(100000):
    m=random.randrange(32,1000000);b=random.randrange(1,100);h=random.randrange(1,8)
    n=random.randrange(1,max(2,int((math.log2(m))**h)))
    d=int(b*math.log2(m)/math.log2(n+2))+1
    assert d*math.log2(n+2)>b*math.log2(m)
    assert d> b*math.log2(m)/math.log2(n+2)
    arith+=1
print('forced degree arithmetic controls:',arith)
