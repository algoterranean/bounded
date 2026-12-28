from itertools import product
import random
r=random.Random(1421)
p=3

def basis(rows):
    piv={}
    for row in rows:
        v=[x%p for x in row]
        for j,u in sorted(piv.items()):
            a=v[j]; v=[(x-a*y)%p for x,y in zip(v,u)]
        if any(v):
            j=next(i for i,x in enumerate(v) if x); a=pow(v[j],-1,p)
            piv[j]=[x*a%p for x in v]
    return [piv[j] for j in sorted(piv)]
def span_eq(a,b): return len(basis(a))==len(basis(b))==len(basis(a+b))
def mm(a,b): return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*b)] for row in a]
def vm(v,b): return mm([v],b)[0]
def add(a,b):return [[(x+y)%p for x,y in zip(u,v)] for u,v in zip(a,b)]
def mat(m,n): return [[r.randrange(p) for _ in range(n)] for _ in range(m)]
def kron(a,b): return [[x*y%p for x in u for y in v] for u in a for v in b]
def tt(n):
    w=[r.randint(1,3) for _ in range(n+1)]
    return (mat(1,w[0])[0],[(mat(a,b),mat(a,b)) for a,b in zip(w,w[1:])],mat(w[-1],1))
def row(t,bits,ev=False):
    a,ms,z=t
    for (x,y),b in zip(ms,bits): a=vm(a,add(x,y) if ev and b else x if ev or not b else y)
    return a

def evaltt(t,bits,ev=False):return vm(row(t,bits,ev),t[2])[0]
def coeff(t):return [evaltt(t,b) for b in product((0,1),repeat=len(t[1]))]
def implicit(ts):
    states=basis([sum((t[0] for t in ts),[])])
    for j in range(len(ts[0][1])):
        def update(v,b):
            out=[]; k=0
            for t in ts:
                a=t[1][j][b]; out+=vm(v[k:k+len(a)],a); k+=len(a)
            return out
        states=basis([update(v,b) for v in states for b in (0,1)])
    out=[]
    for v in states:
        s=[]; k=0
        for t in ts:
            z=t[2]; s+=vm(v[k:k+len(z)],z); k+=len(z)
        out.append(s)
    return out

def ttprod(a,b):
    return (kron([a[0]],[b[0]])[0],[(kron(x,u),add(add(kron(x,v),kron(y,u)),kron(y,v))) for (x,y),(u,v) in zip(a[1],b[1])],kron(a[2],b[2]))
def specialize_span(t,y):
    s=basis([t[0]])
    for a,b in t[1][:y]: s=basis([vm(v,z) for v in s for z in (a,add(a,b))])
    return [coeff((v,t[1][y:],t[2])) for v in s]

def few_blocks(t,pattern):
    # Pattern 1 means specialize; return all contracted terminal ROABP coefficient vectors.
    variants=[(t[0],[],None)]
    i=0
    while i<len(pattern):
        if pattern[i]==0:
            variants=[(a,ms+[t[1][i]],None) for a,ms,_ in variants];i+=1;continue
        j=i
        while j<len(pattern) and pattern[j]:j+=1
        w=len(t[1][i][0]); s=[[[int(k==l) for l in range(w)] for k in range(w)]]
        for q in range(i,j):
            a,b=t[1][q]; mats=[mm(v,z) for v in s for z in (a,add(a,b))]; d=len(a[0]); flat=basis([sum(v,[]) for v in mats]); s=[[v[k:k+d] for k in range(0,len(v),d)] for v in flat]
        new=[]
        for a,ms,_ in variants:
            for z in s:
                if ms:
                    u,v=ms[-1];new.append((a,ms[:-1]+[(mm(u,z),mm(v,z))],None))
                else:new.append((vm(a,z),[],None))
        variants=new;i=j
    return [coeff((a,ms,t[2])) for a,ms,_ in variants]

checks=[0,0,0,0]
for n in range(1,6):
  for _ in range(25):
    ts=[tt(n) for _ in range(r.randint(1,5))]
    assert span_eq(implicit(ts),list(map(list,zip(*(coeff(t) for t in ts)))))
    checks[0]+=1
    a,b=tt(n),tt(n); c=ttprod(a,b)
    for x in product((0,1),repeat=n):
      assert evaltt(c,x,True)==evaltt(a,x,True)*evaltt(b,x,True)%p; checks[1]+=1
    for k in range(n+1):
      explicit=[coeff((row(a,y,True),a[1][k:],a[2])) for y in product((0,1),repeat=k)]
      assert span_eq(specialize_span(a,k),explicit);checks[2]+=1
    pattern=[r.randrange(2) for _ in range(n)]
    ycnt=sum(pattern); xcnt=n-ycnt
    explicit=[]
    for y in product((0,1),repeat=ycnt):
      # Compare evaluation vectors rather than coefficients for every residual.
      vals=[]
      for x in product((0,1),repeat=xcnt):
        yi=iter(y);xi=iter(x); z=[next(yi) if s else next(xi) for s in pattern]
        vals.append(evaltt(a,z,True))
      explicit.append(vals)
    def values(c):return [sum(v for v,b in zip(c,product((0,1),repeat=xcnt)) if all(not s or t for s,t in zip(b,x)))%p for x in product((0,1),repeat=xcnt)]
    assert span_eq([values(c) for c in few_blocks(a,pattern)],explicit);checks[3]+=1
print('implicit rank controls=%d; products=%d; prefix spans=%d; interleaved block spans=%d'%tuple(checks))
