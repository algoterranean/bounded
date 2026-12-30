"""Exact finite F2 ordinary PC saturation and rectangular splitting controls."""
from itertools import product
from random import Random
R=Random(1411)

def add(a,b):return a^b

def mul(a,b):
    out=set()
    for x in a:
        for y in b:
            z=tuple(i+j for i,j in zip(x,y))
            if z in out:out.remove(z)
            else:out.add(z)
    return out

def mon(n,i=None):return {tuple(int(i==j) for j in range(n))}
def clause_poly(c,n):
    p=mon(n)
    for i,sg in c:p=mul(p,(mon(n)^mon(n,i)) if sg else mon(n,i))
    return p

def axioms(f,n):
    ax=[]
    for c in f:
        c=set(c)
        if any((i,not sg) in c for i,sg in c):continue
        ax.append(clause_poly(c,n))
    for i in range(n):ax.append(mul(mon(n,i),mon(n,i))^mon(n,i))
    return ax

def monomials(n,d):
    return [p for p in product(range(d+1),repeat=n) if sum(p)<=d]

def pc_refutes(blocks,ds):
    ns=[n for f,n in blocks];N=sum(ns);offs=[0]
    for n in ns:offs.append(offs[-1]+n)
    mons=[sum(ms,()) for ms in product(*(monomials(n,d) for n,d in zip(ns,ds)))];idx={m:i for i,m in enumerate(mons)}
    B={}
    def insert(v):
        while v:
            h=v.bit_length()-1
            if h in B:v^=B[h]
            else:B[h]=v;return True
        return False
    for t,(f,n) in enumerate(blocks):
        for a in axioms(f,n):
            ap=[(0,)*offs[t]+m+(0,)*(N-offs[t+1]) for m in a]
            if all(m in idx for m in ap):insert(sum(1<<idx[m] for m in ap))
    one=1<<idx[(0,)*N]
    def contains(v):
        while v:
            h=v.bit_length()-1
            if h not in B:return False
            v^=B[h]
        return True
    masks=[];shift=[]
    for t,n in enumerate(ns):
        hi=sum(1<<j for j,m in enumerate(mons) if sum(m[offs[t]:offs[t+1]])==ds[t]);masks.append(hi)
        for i in range(offs[t],offs[t+1]):
            shifts={j:idx[tuple(k+(a==i) for a,k in enumerate(m))] for j,m in enumerate(mons) if not (hi>>j&1)}
            shift.append(shifts)
    def low_basis(mask):
        piv={};out=[]
        for v in B.values():
            while v&mask:
                h=(v&mask).bit_length()-1
                if h in piv:v^=piv[h]
                else:piv[h]=v;break
            else:
                if v:out.append(v)
        return out
    while True:
        if contains(one):return True
        changed=False
        for t,n in enumerate(ns):
            if ds[t]==0:continue
            lows=low_basis(masks[t])
            for i in range(offs[t],offs[t+1]):
                for v in lows:
                    w=0
                    while v:
                        l=v&-v;j=l.bit_length()-1;v^=l;w^=1<<shift[i][j]
                    changed|=insert(w)
        if not changed:return False

def random_f(n):
    return [[(R.randrange(n),bool(R.randrange(2))) for _ in range(R.randrange(3))] for _ in range(R.randrange(5))]
checks=0
for _ in range(90):
    n=R.randrange(1,3);m=R.randrange(1,3);A=random_f(n);B=random_f(m)
    for D,E in product(range(4),repeat=2):
        a=pc_refutes([(A,n)],[D]);b=pc_refutes([(B,m)],[E]);a_b=pc_refutes([(A,n),(B,m)],[D,E])
        assert a_b==(a or b);checks+=1
print(f'exact finite dynamic PC rectangular splitting controls={checks}')

# Check recursively expanded terminal degree and definition-clause vanishing for mixed gates.
weighted_checks=0
for n in range(1,5):
    for _ in range(25):
        polys=[mon(n,i) for i in range(n)]+[mon(n) if R.randrange(2) else set() for _ in range(3)]
        weights=[1]*n+[0]*3
        gates=[]
        for j in range(8):
            a,b=R.randrange(len(polys)),R.randrange(len(polys));op=R.randrange(4)
            pa,pb=polys[a],polys[b];da,db=weights[a],weights[b]
            if op==0:p=mul(pa,pb);d=da+db
            elif op==1:p=pa^pb;d=max(da,db)
            elif op==2:p=pa^mon(n);d=da
            else:p=pa^pb^mul(pa,pb);d=da+db
            assert all(sum(m)<=d for m in p);z=len(polys);polys.append(p);weights.append(d);gates.append((a,b,z,op))
        for a in product((0,1),repeat=n):
            def ev(p):return sum(all(not e or x for e,x in zip(m,a)) for m in p)%2
            val=list(map(ev,polys))
            for x,y,z,op in gates:
                g=[val[x]&val[y],val[x]^val[y],val[x]^1,val[x]|val[y]][op]
                assert val[z]==g;weighted_checks+=1
print(f'weighted terminal extension-gate substitution controls={weighted_checks}')
