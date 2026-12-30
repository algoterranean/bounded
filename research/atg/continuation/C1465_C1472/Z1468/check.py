import itertools, random
from collections import defaultdict

def bits(n): return itertools.product((0,1),repeat=n)
def satisfied(clause,a):
    return any(bool(a[abs(l)-1]) == (l>0) for l in clause)
def sat(form,a):return all(satisfied(c,a) for c in form)

def rref(rows,n,p):
    a=[[x%p for x in v] for v in rows]; piv=[]; r=0
    for c in range(n):
        q=next((q for q in range(r,len(a)) if a[q][c]),None)
        if q is None:continue
        a[r],a[q]=a[q],a[r]
        v=pow(a[r][c],-1,p);a[r]=[(v*x)%p for x in a[r]]
        for q in range(len(a)):
            if q==r:continue
            v=a[q][c]
            if v:a[q]=[(x-v*y)%p for x,y in zip(a[q],a[r])]
        piv.append(c);r+=1
    return a,piv

def hulls(form,n,p,w=4):
    groups=defaultdict(list)
    for c in form:
        s=tuple(sorted({abs(l)-1 for l in c}))
        if len(s)<=w:groups[s].append(c)
    out=[]
    for s,cs in groups.items():
        allowed=[]
        for t in bits(len(s)):
            a=[0]*n
            for j,v in zip(s,t):a[j]=v
            if sat(cs,a):allowed.append(t)
        if not allowed:return [[0]*n+[1]]
        root=allowed[0]; k=len(s)
        mat,piv=rref([[x-y for x,y in zip(t,root)] for t in allowed],k,p)
        for f in range(k):
            if f in piv:continue
            v=[0]*k;v[f]=1
            for row,pivot in zip(mat,piv):v[pivot]=-row[f]%p
            coeff=[0]*n
            for j,x in zip(s,v):coeff[j]=x
            out.append(coeff+[sum(x*y for x,y in zip(v,root))%p])
    return out

def solve(form,n,primes=(2,3,5,7)):
    best=None
    for p in primes:
        rows,piv=rref(hulls(form,n,p),n,p)
        if any(not any(row[:n]) and row[n] for row in rows):return None,-1
        if best is None or len(piv)>len(best[2]):best=(p,rows,piv)
    p,rows,piv=best; free=[i for i in range(n) if i not in piv]
    for t in bits(len(free)):
        a=[0]*n
        for i,x in zip(free,t):a[i]=x
        for row,j in zip(rows,piv):a[j]=(row[n]-sum(row[i]*a[i] for i in free))%p
        if all(x in (0,1) for x in a) and sat(form,a):return tuple(a),len(free)
    return None,len(free)

def forbids(s,predicate):
    return [tuple(-(j+1) if x else j+1 for j,x in zip(s,t)) for t in bits(len(s)) if not predicate(t)]

rng=random.Random(1468);count=0
for n in range(1,8):
 for _ in range(150):
  form=[]
  for _ in range(rng.randrange(15)):
   k=rng.randrange(min(4,n)+1)
   form.append(tuple((j+1)*(1 if rng.randrange(2) else -1) for j in rng.sample(range(n),k)))
  witness,k=solve(form,n)
  assert (witness is not None)==any(sat(form,a) for a in bits(n))
  if witness is not None:assert sat(form,witness)
  count+=1
# Exact high-rank affine inflation; nontrivial core formula plus parity gates.
inflations=0
for _ in range(50):
 core=3;n=8;form=[(1,2),(-1,3)]
 for y in range(core,n):
  k=min(y,2); xs=rng.sample(range(y),k); b=rng.randrange(2)
  form+=forbids(tuple(xs)+(y,),lambda t,b=b:(sum(t[:-1])+b)%2==t[-1])
 w,k=solve(form,n);assert w is not None and k<=core
 inflations+=1
# Prime-specific hull: weight 0 or 3 in four bits, full mod2 but nontrivial mod3.
f=forbids(tuple(range(4)),lambda t:sum(t) in (0,3))
assert len(rref(hulls(f,4,2),4,2)[1])==0
assert len(rref(hulls(f,4,3),4,3)[1])==1
# Local affine consistency is not global satisfiability.
f=[(1,),(-5,)]+[(-i,i+1) for i in range(1,5)]
assert all(not any(not any(r[:5]) and r[5] for r in rref(hulls(f,5,p),5,p)[0]) for p in (2,3,5,7))
a,k=solve(f,5);assert a is None and k==3
print(f'{count} exact residual-vs-bruteforce controls; {inflations} affine-inflation controls; 2 prime-rank checks; 1 false-local-consistency check')
