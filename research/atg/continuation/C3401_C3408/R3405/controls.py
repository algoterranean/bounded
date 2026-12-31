"""Fused compression/isolation finite controls, noncryptographic toy maps."""
from pathlib import Path
from itertools import product
from collections import Counter
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
rng=random.Random(3405)
def f(x):
    out=[]
    for j in range(0,len(x)-1,2):out.extend((x[j]&x[j+1],x[j]^x[j+1]))
    if len(x)%2:out.append(x[-1])
    return tuple(out)
def affine(m,r):return [(tuple(rng.randrange(2) for _ in range(m)),rng.randrange(2)) for _ in range(r)]
def app(h,x):return tuple((sum(a*b for a,b in zip(row,x))+c)%2 for row,c in h)
def candidates(X,h,g,a,k):
    n=len(X[0]);return [x for x in X if app(h[:k+6],f(x))==a[:k+6] and not any(app(g[:n-k+2],x))]
def wire(n,h,g,a,k,i,x):
    C=[];v=list(x)
    def gate(a,b,op):
        z=len(v)
        for u,w in product(range(2),repeat=2):
            out=(u&w) if op=='AND' else (u^w)
            C.append([(a,1-u),(b,1-w),(z,out)])
        v.append((v[a]&v[b]) if op=='AND' else (v[a]^v[b]))
        return z
    zero=len(v);v.append(0);C.append([(zero,0)])
    one=len(v);v.append(1);C.append([(one,1)])
    outs=[]
    for j in range(0,n-1,2):outs.extend((gate(j,j+1,'AND'),gate(j,j+1,'XOR')))
    if n%2:outs.append(n-1)
    def par(row,inds):
        mask,c=row;z=one if c else zero
        for b,j in zip(mask,inds):
            if b:z=gate(z,j,'XOR')
        return z
    for row,b in zip(h[:k+6],a):C.append([(par(row,outs),b)])
    for row in g[:n-k+2]:C.append([(par(row,range(n)),0)])
    C.append([(i,1)])
    # All primitive input names included, even if hash does not use one.
    C += [[(j,0),(j,1)]for j in range(n)]
    raw=N.encode_formula(C)
    return N.raw_verify(raw,tuple(v)),len(raw)
total=good=disjoint=bits=val=rawbits=0
for n in range(1,7):
    X=list(product(range(2),repeat=n));counts=Counter(map(f,X))
    K=n.bit_length();I=(n-1).bit_length()
    for y,count in counts.items():
        k=n-(count-1).bit_length()
        assert (1<<k)*count<=1<<n and (1<<(k+1))*count>1<<n
        for t in range(300):
            h=affine(n,n+6);g=affine(n,n+2)
            a=app(h[:k+6],y)+tuple(rng.randrange(2)for _ in range(n-k))
            cs=candidates(X,h,g,a,k)
            total+=1
            if len(cs)==1 and f(cs[0])==y:
                good+=1
                assert all(f(x)==y for x in cs);disjoint+=1
                recovered=tuple(int(any(x[i] for x in cs))for i in range(n))
                assert recovered==cs[0] and f(recovered)==y;bits+=n
                # Actual Val checks for each candidate seed and bit on sparse good fixtures.
                if t%71==0 and n<=4:
                    for i in range(n):
                        for x in X:
                            b,l=wire(n,h,g,a,k,i,x)
                            assert b==(x in cs and x[i]==1)
                            val+=1;rawbits+=l
print('hash trials',total,'good unique',good,'disjoint good',disjoint,'bit recovery',bits,'actual Val',val,'raw bits',rawbits)
