"""Scattered gate acquisition and conservative spatial certificate controls."""
import itertools,random,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import cnf,parse,V
rng=random.Random(391)

def norm(c):return tuple(sorted(c))
def block(op,u,v,z):
    if op=='and':return [(-u,-v,z),(u,-z),(v,-z)]
    return [(u,v,-z),(u,-v,z),(-u,v,z),(-u,-v,-z)]
def anchor(c):
    if len(c)!=3:return None
    z=max(map(abs,c))
    zg=[l for l in c if abs(l)==z]
    if len(zg)!=1:return None
    lo=[l for l in c if abs(l)<z]
    if len(lo)!=2:return None
    if zg[0]>0 and all(l<0 for l in lo):op='and'
    elif zg[0]<0 and all(l>0 for l in lo):op='xor'
    else:return None
    u,v=sorted(map(abs,lo)); return z,(op,u,v,z)
def acquire(F,A):
    names={abs(l) for c in F for l in c}
    choices={}
    for c in F:
        a=anchor(c)
        if a:
            z,g=a; choices.setdefault(z,[])
            if g not in choices[z] and len(choices[z])<A:choices[z].append(g)
    seen={norm(c) for c in F}
    good={z:next(g for g in gs if all(norm(c) in seen for c in block(*g)))
          for z,gs in choices.items() if any(all(norm(c) in seen for c in block(*g)) for g in gs)}
    return good,sorted(names-good.keys())
def verify(F,x):
    return all(any(x[abs(l)-1]==(l>0) for l in c) for c in F)
def solve(F,A,m,prefix=()):
    good,free=acquire(F,A);out=set()
    for bits in itertools.product((0,1),repeat=len(free)):
        seed=dict(zip(free,bits));x=[]
        for z in range(1,m+1):
            if z in seed:x.append(seed[z])
            elif z in good:
                op,u,v,_=good[z]
                x.append((x[u-1]&x[v-1]) if op=='and' else (x[u-1]^x[v-1]))
            else:x.append(prefix[z-1] if z<=len(prefix) else 0)
        if tuple(x[:len(prefix)])==prefix and verify(F,x):out.add(tuple(x))
    return out
def certificate(F,A,W):
    a=0;closed=0;credited=set(); active={}
    for c in F:
        ent=anchor(c)
        if ent:
            z,g=ent
            if z<=closed:return None
            if z>a:
                a=z; limit=max(0,a-W-1)
                for i in sorted(list(active)):
                    if i<=limit:
                        if any(all(norm(e) in seen for e in block(*g0)) for g0,seen in active[i]):credited.add(i)
                        del active[i]
                closed=limit
            records=active.setdefault(z,[])
            if all(g0!=g for g0,_ in records) and len(records)<A:records.append((g,set()))
        if len(c) in (2,3):
            z=max(map(abs,c))
            for g,seen in active.get(z,[]):
                if norm(c) in {norm(e) for e in block(*g)}:seen.add(norm(c))
    for i,rec in active.items():
        if any(all(norm(e) in seen for e in block(*g)) for g,seen in rec):credited.add(i)
    m=max((abs(l) for c in F for l in c),default=0)
    return m-len(credited),credited

checks=certchecks=0
for _ in range(600):
    k=rng.randrange(1,4);m=k+rng.randrange(0,6);A=rng.randrange(1,4)
    F=[]
    for z in range(k+1,m+1):
        F.extend(block(rng.choice(('and','xor')),rng.randrange(1,z),rng.randrange(1,z),z))
    F.extend((i,-i) for i in range(1,m+1))
    for j in range(rng.randrange(7)):
        F.append(tuple(rng.choice((-1,1))*rng.randrange(1,m+1) for i in range(rng.randrange(1,5))))
    F=[tuple(rng.sample(c,len(c))) for c in F]
    if _%2:rng.shuffle(F)
    raw=cnf(F);ff,mm=parse(raw);F=list(map(tuple,ff));assert mm==m
    prefix=tuple(rng.randrange(2) for j in range(rng.randrange(m+2)))
    expected={x for x in itertools.product((0,1),repeat=m) if x[:len(prefix)]==prefix and verify(F,x)}
    got=solve(F,A,m,prefix)
    assert got==expected
    for x in got:assert V(raw,"".join(map(str,x)))
    good,free=acquire(F,A)
    for W in range(4):
        r=certificate(F,A,W)
        if r is not None:
            n,credited=r
            assert credited<=good.keys() and n>=len(free)
            certchecks+=1
    checks+=1
# Gaps and absent names can be assigned arbitrary values; preserve frozen prefix bits.
F=[(3,),(-3,-3,8),(3,-8),(3,-8),(8,)]
p=(1,0,1,1,0,1)
assert solve(F,1,8,p)=={(1,0,1,1,0,1,0,1)}
print(f"passed {checks} scattered chart/actual raw controls, {certchecks} accepted certificate comparisons, sparse-name prefix case")
