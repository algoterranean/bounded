"""Actual structured linear Toeplitz hash, polynomial row relations,
old native image fixture and exact strong-extractor error controls."""
from pathlib import Path
import sys,collections,itertools,random
from fractions import Fraction
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2673_C2680/D2674'))
from finite_state import *
from arith_compiler import *
from compiler import physical

def gf2rank(rs):
    basis={}
    for x in rs:
        v=x
        while v:
            k=v.bit_length()-1
            if k in basis:v^=basis[k]
            else:basis[k]=v;break
    return len(basis)
def rows(ys,m):return [y<<i for y in ys for i in range(m)]
def poly_mul(a,y):
    out=0
    while a:
        b=a&-a;out^=y<<(b.bit_length()-1);a^=b
    return out

def h(y,r,m):return sum((((y<<i)&r).bit_count()&1)<<i for i in range(m))

# Exact union bound for dependence among shifted polynomial row blocks.
checks=0
for d,m,R in [(4,2,2),(5,2,2),(6,2,2),(6,3,2),(5,1,3)]:
    D=1<<d;bad=0;nonzero=0;relchecks=0
    for ys in itertools.product(range(D),repeat=R):
        rs=rows(ys,m);rank=gf2rank(rs);bad+=rank<R*m
        # independently find polynomial dependence for small tuple, not all.
        if checks%7==0:
            found=False
            for coeff in range(1,1<<(R*m)):
                value=0
                for j,y in enumerate(ys):value^=poly_mul((coeff>>(j*m))&((1<<m)-1),y)
                if value==0:found=True;break
            assert found==(rank<R*m);relchecks+=1
        checks+=1
    assert Fraction(bad,D**R)<=Fraction((1<<(R*m))-1,D)
    print('uniform polynomial row rank',d,m,R,'failure',Fraction(bad,D**R),'bound',Fraction((1<<(R*m))-1,D),'relation crosses',relchecks)

# Actual native total generator tiny image including malformed codes.
N,G,m=2,1,4;w=(N+G).bit_length();I=set()
for c in range(1<<(2*w*G)):
    I.add(sum(physical(N,G,c,x)<<x for x in range(m)))
d,R=9,2;ys=[1,1<<(d-1)] # actually disjoint shift intervals
assert gf2rank(rows(ys,m))==R*m
H=collections.Counter();good=0;physical_checks=0;D=d+m-1
# Actual row circuit dot of full y and seed r, using literal NAND XOR.
def toe_native_circuit(y,i):
    c=DAG(D);z,o=c.consts();v=z
    for j in range(d):
        if y>>j&1:v=c.xor(v,i+j)
    v=c.band(v,o)
    return c,v
cs=[toe_native_circuit(y,i) for y in ys for i in range(m)]
for r in range(1<<D):
    outs=tuple(h(y,r,m) for y in ys);H[outs]+=1;good+=all(o in I for o in outs)
    for j,(c,v) in enumerate(cs):
        y=physical(D,len(c.rows),c.pack(len(c.rows)),r)
        assert y==(outs[j//m]>>(j%m)&1);physical_checks+=1
assert len(H)==1<<(R*m) and set(H.values())=={1<<(D-R*m)}
assert Fraction(good,1<<D)==Fraction(len(I),1<<m)**R
print('native TT image',len(I),'of',1<<m,'Toeplitz joint targets',len(H),'fiber',next(iter(H.values())),'good fraction',Fraction(good,1<<D),'actual NAND dot checks',physical_checks)

# Hyperplane source lower bound on average TV for a linear family that
# includes deficient rank seeds. For each v≠0 choose uniform x ⊥ v.
d,m=4,2;D=d+m-1;tvsum=Fraction(0);min_bound=Fraction((1<<m)-1,2*((1<<d)-1));maxerr=Fraction(0)
for v in range(1,1<<d):
    xs=[x for x in range(1<<d) if ((v&x).bit_count()&1)==0];err=Fraction(0)
    for r in range(1<<D):
        dist=collections.Counter(h(x,r,m) for x in xs)
        tv=sum(abs(Fraction(dist[y],len(xs))-Fraction(1,1<<m)) for y in range(1<<m))/2
        # If hash deficient, TV≥1/2. If full and v in row span, likewise.
        coeff=[sum((r>>(i+j)&1)<<j for j in range(d)) for i in range(m)]
        inspan=gf2rank(coeff+[v])==gf2rank(coeff)
        if gf2rank(coeff)<m or inspan:assert tv>=Fraction(1,2)
        err+=tv/Fraction(1<<D)
    maxerr=max(maxerr,err);tvsum+=err
assert tvsum/((1<<d)-1)>=min_bound and maxerr>=min_bound
print('strong linear extractor actual hyperplane TV average',tvsum/((1<<d)-1),'lower bound',min_bound,'max',maxerr)

# Exact exponent contradiction δ upper bound vs ε lower bound.
count=0
for N in [1<<j for j in range(5,16)]:
 for k in [1,2,3,4]:
  m=N**(k+1);G=N**k;B=2*G*(N+G).bit_length();lam=N.bit_length()
  for mult in [3,7,20,100]:
   d=mult*m;R=(d-lam)//m
   for q in [1,2,5]:
    if B<=m and lam+R*B+2<q*m:
        assert R*(m-B)+q*m>d-m+2;count+=1
print('exact density/error incompatible exponent checks',count)
