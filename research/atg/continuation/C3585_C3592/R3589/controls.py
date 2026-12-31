"""Actual raw Val normalization, separator-component products, and witness lift.
Finite controls; not an arbitrary source compiler or a compact EXP algorithm."""
from itertools import product,combinations
from pathlib import Path
import random,sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
calls=0
def V(F,w):
    global calls
    calls+=1
    return N.raw_verify(F,w)
def parse(F):
    if len(F)%3:return None
    ts=[4*F[i]+2*F[i+1]+F[i+2]for i in range(0,len(F),3)]
    i=0;width=0;cs=[]
    while i<len(ts):
        if ts[i]!=0:return None
        i+=1;c=[]
        while i<len(ts)and ts[i]!=1:
            if ts[i]not in (2,3):return None
            sign=ts[i]==2;i+=1;start=i
            while i<len(ts)and ts[i]==4:i+=1
            if i==start or i>=len(ts)or ts[i]!=5:return None
            j=i-start-1;width=max(width,j+1);c.append((j,sign));i+=1
        if i==len(ts):return None
        i+=1;cs.append(tuple(c))
    return tuple(cs),width
def clean(cs):
    out=set()
    for c in cs:
        c=set(c)
        if any((i,not b)in c for i,b in c):continue
        out.add(tuple(sorted(c)))
    return tuple(sorted(c for c in out if not any(set(other)<set(c)for other in out)))
def restrict(cs,fix):
    out=[]
    for c in cs:
        if any(i in fix and fix[i]==b for i,b in c):continue
        out.append(tuple((i,b)for i,b in c if i not in fix))
    return tuple(out)
def normalize(cs,fix=None):
    fixed=dict(fix or {})
    cs=restrict(clean(cs),fixed)
    while True:
        if () in cs:return None,fixed
        # deterministic forced units first, then pure literals
        units=sorted(c[0]for c in cs if len(c)==1)
        pol={}
        for c in cs:
            for i,b in c:pol.setdefault(i,set()).add(b)
        pure=sorted((i,next(iter(bs)))for i,bs in pol.items()if len(bs)==1)
        if not units and not pure:return cs,fixed
        i,b=(units or pure)[0];assert i not in fixed
        fixed[i]=int(b);cs=restrict(cs,{i:b})
def active(cs):
    return sorted({i for c in cs for i,b in c})if cs is not None else []
def factors(cs):
    if cs is None:return None
    groups=[];todo=set(active(cs))
    while todo:
        g={min(todo)}
        while True:
            aug=g|{i for c in cs if any(j in g for j,b in c)for i,b in c}
            if aug==g:break
            g=aug
        todo-=g;I=tuple(sorted(g));mp={v:i for i,v in enumerate(I)}
        local=[[(mp[i],b)for i,b in c]for c in cs if c and c[0][0]in g]
        assert all(all(i in g for i,b in c)for c in cs if c and c[0][0]in g)
        F=N.encode_formula(local)
        S=tuple(w for w in product((0,1),repeat=len(I))if V(F,w))
        groups.append((I,F,S))
    return tuple(groups)
def lift(width,fix,groups,ws):
    w=[0]*width
    used=set(fix)
    for i,b in fix.items():w[i]=int(b)
    for (I,F,S),x in zip(groups,ws):
        assert not (set(I)&used);used.update(I)
        assert len(I)==len(x)
        for i,b in zip(I,x):w[i]=b
    return tuple(w)
def teach(S,n):
    for k in range(n+1):
        for I in combinations(range(n),k):
            cnt={}
            for w in S:
                bits=tuple(w[i]for i in I);cnt[bits]=cnt.get(bits,0)+1
            if 1 in cnt.values():return k
def smallmask(F,S,n,K):
    if not S:return None
    for k in range(min(K,n)+1):
        for I in combinations(range(n),k):
            for bits in product((0,1),repeat=k):
                def now():
                    return [w for w in product((0,1),repeat=n)
                            if V(F,w) and all(w[i]==b for i,b in zip(I,bits))]
                # exact separate existence/two/bit tests on fixed mask
                if now() and len(now())==1:
                    w=tuple(int(any(z[i]for z in now()))for i in range(n))
                    assert V(F,w);return w
    return None
rng=random.Random(3589)
forms=[[],[[]],[[(7,True)]],[[(0,True)],[(0,False)]]]
for t in range(50):
    size=rng.randrange(1,6)
    f=[[(rng.randrange(size),bool(rng.randrange(2)))for _ in range(rng.randrange(0,4))]
       for j in range(rng.randrange(1,7))]
    forms.append(f)
# disjoint XOR pairs with tautological edges that must be removed
disjoint=[]
for i in range(4):
    disjoint.extend([[(2*i,True),(2*i+1,True)],[(2*i,False),(2*i+1,False)]])
disjoint.append([(0,True),(0,False),(6,True)])
forms.append(disjoint)
# Connected through c=0; either value splits into four XOR components
center=[]
for i in range(4):
    a,b=2*i+1,2*i+2
    for s in (False,True):
        center.extend([[(0,s),(a,True),(b,True)],[(0,s),(a,False),(b,False)]])
forms.append(center)

q=1
rs=tuple(N.Row(q,(0,0,0,0,0)+(1,)*6)for _ in range(4*3**5))
E=N.serialize(rs,q,5);assert N.parse(E,5)==(q,rs)
masks=components=lifts=normal=qc=trace=slot=0
for fi,orig in enumerate(forms):
    F=tuple(N.encode_formula(orig));cs,n=parse(F)
    U=list(product((0,1),repeat=n));S={w for w in U if V(F,w)}
    base,bfix=normalize(cs)
    if base is None:
        assert not S;normal+=1;continue
    I=active(base);eligible={w for w in S if all(w[v]==b for v,b in bfix.items())}
    assert bool(eligible)==bool(S)
    got=None
    for k in range(min(1,len(I))+1):
        for J in combinations(I,k):
            for bs in product((0,1),repeat=k):
                mask=dict(zip(J,bs))
                residual,fix=normalize(base,{**bfix,**mask})
                prior={w for w in eligible if all(w[v]==b for v,b in mask.items())}
                masks+=1
                if residual is None:
                    assert not prior;continue
                groups=factors(residual);components+=len(groups)
                activeSet=set(active(residual));free=set(range(n))-set(fix)-activeSet;slot+=len(free)
                productWords={lift(n,fix,groups,ws)
                              for ws in product(*(g[2]for g in groups))}
                reference={w for w in prior if all(w[v]==b for v,b in fix.items())
                            and all(w[v]==0 for v in free)}
                assert bool(prior)==bool(productWords)
                assert productWords==reference
                assert all(V(F,w)for w in productWords);lifts+=len(productWords)
                if productWords:
                    bits=tuple(smallmask(g[1],g[2],len(g[0]),1)for g in groups)
                    if all(w is not None for w in bits):
                        w=lift(n,fix,groups,bits);assert V(F,w)
                        if got is None:got=w
                if fi==len(forms)-1 and k==1 and J==(0,):
                    assert len(groups)==4 and all(teach(g[2],len(g[0]))==1 for g in groups)
    if got is not None:
        M=N.Machine(F,5,q,lambda s,i,w:rs[N.scan_index(s,i,w)])
        snaps=[P.snap(M)];M.step();snaps.append(P.snap(M))
        rec=P.build(E,F,snaps,1,got);assert rec.yes
        assert P.check_q(E,P.mark(F),P.mark((1,)),P.mark(()),rec,(q,rs))
        qc+=1;trace+=len(rec.trace)
    if fi==2:assert len(S)==128 and got==(0,)*7+(1,)
    if fi==len(forms)-2:
        assert len(S)==16 and teach(S,n)==4 and got is not None
    if fi==len(forms)-1:
        assert len(S)==32 and teach(S,n)==5 and got is not None
    normal+=1
print('actual raw inputs',normal,'Val evaluations',calls,'separator masks',masks,
      'residual components',components,'exact product lifts',lifts,'normalized free slots',slot)
print('padding fixture 128→1; disjoint XOR global teaching4/local1; connected center global5/cut-local1')
print('actual original full Q checks',qc,'packed trace bits',trace)

# Syntactically connected redundant-implication construction with no
# literal subsumption by the equality-chain clauses. Four independent
# equality triples, all 16 actual choices. Any one-coordinate mask
# forces one triple, leaving three connected triples and teaching 3.
k=4;eq=[]
for j in range(k):
    x,y,z=3*j,3*j+1,3*j+2
    eq.extend([[(x,False),(y,True)],[(x,True),(y,False)],
               [(y,False),(z,True)],[(y,True),(z,False)]])
for i,j in combinations(range(k),2):
    eq.append([(3*i,False),(3*i+2,True),(3*j,False),(3*j+2,True)])
F=tuple(N.encode_formula(eq));cs,n=parse(F);base,fix=normalize(cs)
assert n==12 and base is not None and len(fix)==0
g=factors(base);assert len(g)==1 and len(g[0][2])==16
assert teach(g[0][2],12)==4
blocked=0
for v in range(n):
    for b in (0,1):
        residual,fix=normalize(base,{v:b})
        assert residual is not None and len(fix)==3
        g=factors(residual);assert len(g)==1 and len(g[0][0])==9
        S=g[0][2];assert len(S)==8 and teach(S,9)==3
        for w in S:assert V(F,lift(n,fix,g,(w,)))
        blocked+=1
assert V(F,(0,)*n)
print('redundant equality triples original teaching4, all',blocked,
      'one-bit masks leave connected width9/teaching3; easy all-zero witness')
print('total actual Val evaluations with obstruction',calls)
