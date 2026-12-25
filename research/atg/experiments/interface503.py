"""G503 anchored graph and actual PV-term constructor signature controls."""
from itertools import product,combinations
from math import prod
import random
from interface495 import partitions,glue,matrixrank
rng=random.Random(503)
def falling(q,b):return prod(q-i for i in range(b))
# Exact anchored graph signature spectrum and labeled count relation.
for trial in range(60):
    n=rng.randrange(2,6);b=rng.randrange(min(2,n)+1)
    E=set(combinations(range(b),2))
    E|={(i,j) for i,j in combinations(range(n),2) if rng.randrange(3)==0}
    coeff=[0]*(n+1)
    for p in partitions(n):
        if all(p[i]!=p[j] for i,j in E):coeff[len(set(p))-b]+=1
    for q in range(max(1,b),max(1,b)+3):
        anchored=sum(all(p[i]!=p[j] for i,j in E) for rest in product(range(q),repeat=n-b)
                     for p in [tuple(range(b))+rest])
        assert anchored==sum(a*falling(q-b,k) for k,a in enumerate(coeff))
        full=sum(all(p[i]!=p[j] for i,j in E) for p in product(range(q),repeat=n))
        assert full==falling(q,b)*anchored

def shared(maxnum,inputs):
    terms=['0'];names={'0':0};apps=[]
    for i in range(1,maxnum+1):
        p=i//2;fn='s1' if i%2 else 's0'
        s=f'{fn}({terms[p]})';terms.append(s);names[s]=i;apps.append((fn,(p,),i))
    ds={i:f'max({terms[i]},0)' for i in inputs}
    for i,d in ds.items():names[d]=i;apps.append(('max',(i,0),i))
    return names,apps,terms,ds
# Concrete finite fragment: actual length identities among chosen actual numeral inputs,
# no numerical length pinning yet; all outputs private and not used as arguments.
nums=(2,3,4,5,8,9)
def lengthloc(side,p):
    names,apps,terms,ds=shared(9,nums)
    for j,i in enumerate(nums):
        x=terms[i] if side==0 else ds[i]
        names[f'len({x})']=10+p[j];apps.append(('len',(i,),10+p[j]))
    return names,apps,[]
parts=list(partitions(6));stages=[parts]
stages.append([p for p in parts if p[0]==p[1] and p[2]==p[3] and p[4]==p[5]])
stages.append([p for p in stages[-1] if p[0]!=p[2] and p[2]!=p[4]])
stages.append([p for p in stages[-1] if p[0]!=p[4]])
assert [len(s) for s in stages]==[203,5,2,1]
assert nums[0].bit_length()==nums[1].bit_length() and nums[2].bit_length()==nums[3].bit_length() and nums[4].bit_length()==nums[5].bit_length()
assert len({nums[j].bit_length() for j in (0,2,4)})==3
join_tests=0
# All diagonal candidates and actual pair join checks on all stages (including initial).
for S in stages:
    ls=[lengthloc(0,p) for p in S];rs=[lengthloc(1,p) for p in S]
    for i,l in enumerate(ls):
        for j,r in enumerate(rs):
            assert glue(l,r)==(i==j);join_tests+=1

# Actual constructor-generated finite fragment. Base len calls deliberately not
# constrained by their numerical defining equations; all tower calls use true
# concrete placeholder arithmetic and all relevant recorded equations.
def tower(side,values,D,L=5):
    r=len(values);inp=tuple(range(1,r+1));names,apps,terms,ds=shared(max(r,L+D+1),inp)
    # set shared numerical labels (all small, all distinct where needed)
    base=[]
    for i,v in enumerate(values,1):
        name=f'len({terms[i] if side==0 else ds[i]})'
        names[name]=v;apps.append(('len',(i,),v));base.append((name,v))
    descendants=[];mapval={}
    for i,(name,v) in enumerate(base):
        level=[('',name,v)]
        for t in range(D+1):
            nxt=[]
            for w,x,xx in level:
                descendants.append((i,w,x,xx));mapval[i,w]=xx
                ln=f'len({x})';names[ln]=xx.bit_length();apps.append(('len',(xx,),xx.bit_length()))
                if t==D:continue
                for bit in (0,1):
                    y=f's{bit}({x})';yy=2*xx+bit;names[y]=yy;apps.append((f's{bit}',(xx,),yy))
                    # Actual half/bit ground identities and applications.
                    hn=f'half({y})';bn=f'bit({y})'
                    names[hn]=xx;names[bn]=bit
                    apps.extend([('half',(yy,),xx),('bit',(yy,),bit)])
                    assert yy//2==xx and yy%2==bit and yy.bit_length()==xx.bit_length()+1
                    nxt.append((w+str(bit),y,yy))
            level=nxt
    # Every term value is recorded; ordinary exact local application congruence.
    seen={}
    for f,aa,y in apps:
        if (f,aa) in seen:assert seen[f,aa]==y
        seen[f,aa]=y
    return (names,apps,[]),descendants,mapval
r=4;D=3;L=5;tparts=list(partitions(r));assert len(tparts)==15
LT=[];RT=[]
for p in tparts:
    values=[(1<<(L-1))+j for j in p]
    l,dl,ml=tower(0,values,D,L);rr,dr,mr=tower(1,values,D,L)
    assert len(dl)==r*((1<<(D+1))-1)==60
    sd={v for k,v in shared(L+D+1,tuple(range(1,r+1)))[0].items()}
    assert all(xx not in sd for i,w,name,xx in dl)
    for i,w,n,x in dl:
        assert x.bit_length()==L+len(w)
        for j,v,n2,y in dl:
            assert (x==y)==(w==v and p[i]==p[j])
    LT.append(l);RT.append(rr)
M=[[glue(l,rr) for rr in RT] for l in LT]
assert all(M[i][j]==(i==j) for i in range(15) for j in range(15)) and matrixrank(M)==15
# Genuine constructor properties alone do not prohibit cross-depth collisions.
l,dl,ml=tower(0,[16,32],1,5);rr,dr,mr=tower(1,[16,33],1,5)
assert ml[0,'0']==ml[1,''] and mr[0,'0']!=mr[1,'']
assert not glue(l,rr)
print(f"passed 60 anchored graph spectra; {join_tests} genuine length-fragment weak joins with ranks 203→5→2→1; 225 constructor-tower joins with 60 private keys/base rank15; actual missing length-stratum counterexample")
# Check the generated *formal* interface really covers every recorded actual
# operation tuple, not merely the descendant equality matrix.
def formal_U(loc,r,D,L=5):
    names,apps,rels=loc;table={(f,aa):out for f,aa,out in apps}
    shared_names,shared_apps,terms,ds=shared(max(r,L+D+1),tuple(range(1,r+1)))
    vals=[names[t] for t in shared_names]
    seen={(f,aa) for f,aa,out in shared_apps}
    for i in range(1,r+1):
        key=('len',(names[terms[i]],));v=table[key];seen.add(key)
        level=[v]
        for depth in range(D+1):
            nxt=[]
            for x in level:
                vals.append(x);key=('len',(x,));vals.append(table[key]);seen.add(key)
                if depth==D:continue
                for b in (0,1):
                    key=(f's{b}',(x,));y=table[key];seen.add(key)
                    for fn,expected in (('half',x),('bit',b)):
                        key=(fn,(y,));assert table[key]==expected;seen.add(key);vals.append(table[key])
                    nxt.append(y)
            level=nxt
    assert set(vals)==set(names.values()) and seen==set(table)
    ids={};return tuple(ids.setdefault(x,len(ids)) for x in vals)
for i,l in enumerate(LT):
    for j,rr in enumerate(RT):
        assert (formal_U(l,4,3)==formal_U(rr,4,3))==(i==j)
print("verified common formal generated interface covers every actual recorded operation key in all 225 tower comparisons")
