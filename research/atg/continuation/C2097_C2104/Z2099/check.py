from solve import *
from random import Random
from itertools import product
rng=Random(2099)
stats={'cases':0,'yes':0,'no':0,'unknown':0}
for _ in range(300):
    n=rng.randrange(0,7)
    C=[tuple(rng.choice((-1,1))*rng.randrange(1,n+1) for j in range(rng.randrange(0,5))) if n else () for i in range(rng.randrange(0,11))]
    truth=any(yes(C,dict(enumerate(w,1))) for w in product((0,1),repeat=n))
    s,w,st=solve(C,n,cap=64,k0=5)
    assert (s!='no' if truth else s!='yes')
    if s=='yes':assert yes(C,dict(enumerate(w,1)))
    stats['cases']+=1;stats[s]+=1
print('exact original CNF controls',stats)
# Independent components with 8 forbidden 4-bit patterns (balanced signs,
# non-affine complement) each. No origin or component metadata supplied.
forbidden=[0,1,3,6,8,10,13,15]
C=[]
for g in range(6):
    for z in forbidden:
        C.append(tuple((4*g+j+1)*(1 if not(z>>j&1) else -1) for j in range(4)))
st,w,S=solve(C,24,cap=16)
assert st=='yes' and yes(C,dict(enumerate(w,1)))
assert S['components']==6 and S['max_component']==4
print('high total rank independently recovered',S)
# A dead component: all 16 forbidden patterns, despite arbitrary unrelated rows.
D=C+[tuple((25+j)*(1 if not(z>>j&1) else -1) for j in range(4)) for z in range(16)]
assert solve(D,28,cap=16)[0]=='no'
print('independent dead component exact UNSAT PASS')
# Non-coordinate affine row decomposition: two different actual forms with
# dependency within each component and disjoint combined spans.
forms={1:(0b0011,0),2:(0b0010,1),3:(0b0001,0),4:(0b1100,0),5:(0b1000,1),6:(0b0100,0)}
co,B,R=direct_components([(1,2),(3,-1),(4,5),(-6,4)],forms)
assert sorted(len(I) for I,*_ in co)==[2,2] and len(B)==4
print('noncoordinate intrinsic direct-sum decomposition PASS')
# Failure to meet cap remains unknown, not an assertion of UNSAT.
assert solve(C[:8],4,cap=1,k0=6)[0]=='unknown'
print('strict cap miss stays unknown PASS')
# Verify actual basis subset representation and independent component
# factorization across random dense affine observations.
for _ in range(100):
    r=rng.randrange(1,7);m=rng.randrange(1,7)
    forms={i:(rng.randrange(1<<r),rng.randrange(2)) for i in range(1,m+1)}
    cs=[tuple(rng.choice((-1,1))*rng.randrange(1,m+1) for j in range(rng.randrange(1,4))) for i in range(rng.randrange(1,7))]
    comps,B,rows=direct_components(cs,forms)
    truth=any(yes(cs,{v:((a&u).bit_count()%2)^b for v,(a,b) in forms.items()}) for u in range(1<<r))
    if comps is None:assert not truth;continue
    for v,(a,b) in rows.items():
        x=0
        for j,y in enumerate(B):
            if a>>j&1:x^=y
        assert (x,b)==forms[v]
    assert truth==all(any(all(any(w[abs(l)-1]==int(l>0) for l in c) for c in cc) for w in (tuple(((a&u).bit_count()%2)^b for a,b in ch) for u in range(1<<len(I)))) for I,V,cc,ch in comps)
print('100 dense affine independent-component exact checks PASS')
