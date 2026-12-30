from random import Random
from itertools import product
R=Random(1745)
def parity(x): return x.bit_count()%2
def rref(rows, width, pivcols=None):
    a=list(rows); k=0; piv=[]
    for j in (range(width) if pivcols is None else pivcols):
        hit=next((i for i in range(k,len(a)) if a[i]>>j&1),None)
        if hit is None: continue
        a[k],a[hit]=a[hit],a[k]
        for i in range(len(a)):
            if i!=k and a[i]>>j&1:a[i]^=a[k]
        piv.append(j);k+=1
    return a,piv,k
def resid(rows,m,q):
    a,piv,k=rref(rows,m+q+1,range(q))
    W=rref([v>>q for v in a[k:]],m+1)[0]
    return tuple(v for v in W if v),a,piv
# Rows are [y lower bits | x middle bits | rhs high bit]
def satrows(rows,z,mq):
    return all(parity(v&z)==(v>>mq&1) for v in rows)
def lift(x,a,piv,q,m):
    z=x<<q
    for row,j in reversed(list(zip(a,piv))):
        if parity(row&z)!=(row>>(q+m)&1):z|=1<<j
    return z
class CNF:
    def __init__(self,n):self.n=n;self.cl=[];self.gates=[]
    def xor(self,a,b):
        self.n+=1;c=self.n;self.gates.append((c,a,b))
        self.cl += [(a,b,-c),(-a,-b,-c),(a,-b,c),(-a,b,c)]
        return c
    def row(self,row,width):
        vs=[j+1 for j in range(width) if row>>j&1]
        rhs=row>>width&1
        if not vs:
            if rhs:self.cl.append(())
            return
        v=vs[0]
        for u in vs[1:]:v=self.xor(v,u)
        self.cl.append((v if rhs else -v,))
    def extend(self,z):
        for c,a,b in self.gates:
            if ((z>>(a-1))^(z>>(b-1)))&1:z|=1<<(c-1)
        return z
    def val(self,z):return all(any(bool(z>>(abs(l)-1)&1)==(l>0) for l in clause) for clause in self.cl)
cases=0; fibres=0; enc=0; equiv=0
for _ in range(1000):
    q=R.randrange(0,5);m=R.randrange(1,5);k=R.randrange(0,9)
    rows=[R.randrange(1<<(q+m+1)) for _ in range(k)]
    W,a,piv=resid(rows,m,q)
    other=rows[:]
    for _ in range(10):
        if len(other)>1:
            i,j=R.sample(range(len(other)),2);other[i]^=other[j]
    R.shuffle(other)
    assert resid(other,m,q)[0]==W;equiv+=1
    F=CNF(q+m); G=CNF(m)
    # Actual core clause x_1 OR not x_m (can be tautological for m=1).
    F.cl.append((q+1,-(q+m)));G.cl.append((1,-m))
    for row in rows:F.row(row,q+m)
    for row in W:G.row(row,m)
    for x in range(1<<m):
        good=G.val(G.extend(x));found=False
        for y in range(1<<q):
            z=(x<<q)|y
            expected=satrows(rows,z,q+m) and bool((x&1) or not (x>>(m-1)&1))
            assert F.val(F.extend(z))==expected;enc+=1
            if expected:found=True
        assert good==found;fibres+=1
        if good:
            z=lift(x,a,piv,q,m)
            assert z>>q==x and F.val(F.extend(z))
    cases+=1
spaces=0; graphs=0
for d in range(1,4):
    listed=set()
    for rows in product(range(1<<d),repeat=d):
        W=tuple(v for v in rref(rows,d)[0] if v);listed.add(W)
    # Every subset of all vectors generates a space, for d <=3.
    independent={tuple(v for v in rref([j for j in range(1<<d) if mask>>j&1],d)[0] if v)
                 for mask in range(1<<(1<<d))}
    assert listed==independent;spaces+=len(listed)
for d in range(1,9):
    l=d//2; r=d-l
    g={tuple((1<<i)|(v<<l) for i,v in enumerate(rows)) for rows in product(range(1<<r),repeat=l)}
    assert len(g)==1<<(l*r);graphs+=len(g)
print(f'PASS {cases} random affine fibers; {fibres} projected core assignments; {enc} actual XOR CNF marked extensions; {equiv} row rewrite invariance; {spaces} enumerated subspaces; {graphs} graph subspaces')

# Enumerate exact determinantal low-displacement chart in small dimensions.
chart_cases=0;chart_mats=0;chart_graphs=0
for a,b in [(2,2),(2,3),(3,2),(3,3)]:
    for rho in range(1,min(a,b)+1):
        expected=set()
        for cols in product(range(1<<b),repeat=a):
            rank=rref(cols,b)[2]
            if rank<=rho:expected.add(cols)
        listed=set()
        for A in product(range(1<<b),repeat=rho):
            for B in product(range(1<<rho),repeat=a):
                D=[]
                for col in B:
                    v=0
                    for i in range(rho):
                        if col>>i&1:v^=A[i]
                    D.append(v)
                listed.add(tuple(D))
        assert listed==expected
        L0=tuple(R.randrange(1<<b) for _ in range(a))
        gs={tuple((1<<i)|((L0[i]^D[i])<<a) for i in range(a)) for D in listed}
        assert len(gs)==len(listed)
        assert len(gs)>=1<<(rho*max(a,b))
        chart_cases+=1;chart_mats+=len(listed);chart_graphs+=len(gs)
print(f'PASS {chart_cases} determinantal charts; {chart_mats} exact low-rank displacements; {chart_graphs} distinct moved graphs')
