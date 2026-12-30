from itertools import product
from random import Random
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,parse,width,verify,mark,tag,DELIM
R=Random(1607)
def dot(a,b):return (a&b).bit_count()%2
def image(rows,x,b):
    return tuple(dot(row,x)^c for row,c in zip(rows,b))
def solve(rows,b,k,m):
    a=[[row,x^c] for row,x,c in zip(rows,k,b)]
    piv=[];r=0
    for j in range(m):
        i=next((i for i in range(r,len(a)) if a[i][0]>>j&1),None)
        if i is None:continue
        a[r],a[i]=a[i],a[r]
        for i in range(len(a)):
            if i!=r and a[i][0]>>j&1:
                a[i][0]^=a[r][0];a[i][1]^=a[r][1]
        piv.append((r,j));r+=1
    if any(row==0 and rhs for row,rhs in a):return None
    return sum(a[i][1]<<j for i,j in piv)
maps=fibers=raw=0
for _ in range(300):
    m=R.randrange(1,9);k=R.randrange(1,7)
    rows=[R.randrange(1<<m) for i in range(k)];b=tuple(R.randrange(2) for i in range(k))
    G=encode((((0,1),),((m,0),(m,1)))) # hidden x0=1, arbitrary m-bit actual padding
    actual={}
    for y in range(1<<m):
        w=mark((1,)+tuple((y>>i)&1 for i in range(m)))
        assert verify(G,w)
        K=image(rows,y,b);actual.setdefault(K,[]).append(y)
    for K in product((0,1),repeat=k):
        y=solve(rows,b,K,m)
        assert (y is not None)==(K in actual)
        if y is None:continue
        assert image(rows,y,b)==K
        # Marked exact raw terminal: taut header contains observed key.
        # Unit on second var; submitted candidate bit determined by key, not hidden witness.
        salt=sum(K)%2
        F=encode(tuple(tag(t) for t in K)+(DELIM,((1,1),)))
        cand=mark((0,salt));pol=verify(F,cand)
        assert pol==bool(salt)
        for z in actual[K]:
            assert verify(G,mark((1,)+tuple((z>>i)&1 for i in range(m))))
            K2=image(rows,z,b);assert K2==K
            assert encode(tuple(tag(t) for t in K2)+(DELIM,((1,1),)))==F
            assert verify(F,mark((0,sum(K2)%2)))==pol
            raw+=1
        fibers+=1
    maps+=1
# Fake observation fixture: prior unit x, later marked tautology with same raw K.
G=encode((((0,1),),))
K=encode((((0,1),(0,0)),))
assert verify(G,mark((1,))) and not verify(G,mark((0,)))
# Candidate on genuine observation 1 valid; on fake 0 intentionally bad width.
def submitted(obs):return mark((1,)) if obs else mark(())
assert verify(K,submitted(1)) and not verify(K,submitted(0))
# Affine raw key constant on both observations; section 0 is not saturated.
assert solve([],(),(),1)==0
print('fresh Gaussian image maps',maps,'actual nonempty sections',fibers,
      'marked genuine padded prefix and terminal relations',raw,'false saturation counterexample',1)
