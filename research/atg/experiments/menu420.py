"""L420 finite Boolean interpolator and exact dual inconsistency controls."""
from itertools import combinations, product
from random import Random
r=Random(420)

def mons(y,d,t):
    out=0; bit=0
    for j in range(min(d,t)+1):
        for idx in combinations(range(d),j):
            if all((y>>v)&1 for v in idx): out |= 1<<bit
            bit+=1
    return out,bit

def rank(rows):
    b={}
    for w in rows:
        while w:
            j=w.bit_length()-1
            if j in b:w^=b[j]
            else:b[j]=w; break
    return len(b)

def parity(x):return x.bit_count()&1

checks=0; duals=0; coeffs=0; dups=0
for d in range(1,4):
    for t in range(d+1):
        for _ in range(60):
            p=list(range(1<<d));r.shuffle(p)
            xs=[r.randrange(1<<d) for i in range(r.randint(1,min(7,1<<d)+2))]
            ys=[p[x] for x in xs]
            rows=[mons(y,d,t)[0] for y in ys]; M=mons(0,d,t)[1]
            consistent=(rank(rows)==rank([a|(x<<M) for a,x in zip(rows,xs)]))
            witnesses=[]
            for j in range(d):
                sol=next((c for c in range(1<<M) if all(parity(a&c)==((x>>j)&1) for a,x in zip(rows,xs))),None)
                if sol is not None:witnesses.append(sol)
                else:
                    for lam in range(1<<len(rows)):
                        v=0; b=0
                        for i,(a,x) in enumerate(zip(rows,xs)):
                            if lam>>i&1:v^=a; b^=(x>>j)&1
                        if v==0 and b==1:duals+=1; break
                    else:raise AssertionError('missing dual')
            assert consistent==(len(witnesses)==d)
            if consistent:
                for a,x,y in zip(rows,xs,ys):
                    z=sum(parity(a&c)<<j for j,c in enumerate(witnesses))
                    assert z==x and p[z]==y
                    coeffs+=1
            if len(set(ys))<len(ys):dups+=1
            checks+=1
# Noninjective exception: f(x)=0 for x=0,1; known seed outputs contradictory,
# but constant inverter 0 correctly inverts every listed image.
a=1; assert rank([a,a])==1 and rank([a,a|(1<<1)])==2
print('L420 menu interpolation',checks,'dual columns',duals,'checked inverse evaluations',coeffs,'duplicate-image controls',dups,'noninjective exception 1')
