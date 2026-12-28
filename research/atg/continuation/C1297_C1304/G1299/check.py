"""Finite controls for G1299, not a native replay or proof of independence."""
from random import Random
from itertools import product

rng=Random(1299)

def pc_xor(p,q): return p^q
# multilinear F2 polynomials as sets of monomial variable bitmasks

def mul(p,q):
    out=set()
    for a in p:
        for b in q:
            t=a|b
            if t in out: out.remove(t)
            else: out.add(t)
    return out

def indicator(bits):
    p={0}
    for i,b in enumerate(bits):
        p=mul(p,{1<<i} if b else {0,1<<i})
    return p

checks=0
for arity,g,pol in [(2,lambda x:x[0]&x[1],{4,3}),
                    (2,lambda x:x[0]^x[1],{4,1,2}),
                    (1,lambda x:1-x[0],{2,1,0}),
                    (1,lambda x:x[0],{2,1})]:
    p=set()
    for line in product((0,1),repeat=arity+1):
        if line[-1]!=g(line[:-1]): p ^= indicator(line)
    assert p==pol; checks+=1
for a,b,c,d in product((0,1),repeat=4):
    assert ((a&b)^(c&d))==(((a^c)&b)^(c&(b^d))); checks+=1

def reduce(x,bs):
    while x:
        p=x.bit_length()-1
        if p not in bs: return x
        x ^= bs[p]
    return 0

def add(x,bs):
    x=reduce(x,bs)
    if not x:return False
    bs[x.bit_length()-1]=x; return True

def parity(x): return x.bit_count()&1

systems=0; pairs=0; determined=0
for _ in range(250):
    s=rng.randint(2,7); seed=rng.randrange(1<<s)
    eq=[(a,parity(a&seed)) for a in (rng.randrange(1<<s) for _ in range(rng.randrange(8)))]
    gates=[(z,u,v) for _ in range(rng.randrange(10)) for z,u,v in [(rng.randrange(s),rng.randrange(s),rng.randrange(s))] if ((seed>>z)&1)==(((seed>>u)&1)&((seed>>v)&1))]
    bs={}
    for a,_ in eq:add(a,bs)
    changed=True
    while changed:
        changed=False
        for z,u,v in gates:
            if reduce(1<<u,bs)==reduce(1<<v,bs)==0: changed |= add(1<<z,bs)
    fixed=[j for j in range(s) if reduce(1<<j,bs)==0]; determined+=len(fixed)
    valid=[x for x in range(1<<s) if all(parity(a&x)==b for a,b in eq) and all(((x>>z)&1)==(((x>>u)&1)&((x>>v)&1)) for z,u,v in gates)]
    assert seed in valid
    for x in valid:
        for y in valid:
            pairs+=1
            assert all((x^y)&(1<<j)==0 for j in fixed)
    systems+=1

def mv(a,x): return sum(parity(r&x)<<i for i,r in enumerate(a))
def mm(a,b):
    out=[]
    for r in a:
        acc=0
        for j,row in enumerate(b):
            if r>>j&1:acc ^= row
        out.append(acc)
    return out

def power(a,h,x):
    while h:
        if h&1:x=mv(a,x)
        a=mm(a,a);h//=2
    return x

blocks=0
for _ in range(300):
    q=rng.randint(1,9); h=rng.randrange(500)
    a=[rng.randrange(1<<(q+1)) for _ in range(q)]+[1<<q]
    x=rng.randrange(1<<q)|(1<<q)
    y=x
    for _ in range(h):y=mv(a,y)
    assert y==power(a,h,x); blocks+=1
print(f'local gate/identity checks={checks}; closure systems={systems}; solution-pair checks={pairs}; fixed coordinates={determined}; affine block powers={blocks}')
