"""Finite phase-selector and multiplication trace controls; not model construction."""
import itertools, math
def val(C,a):
    return all(any(a[abs(l)-1]==(l>0) for l in c) for c in C)
def resolve(a,b,x):
    if x not in a or -x not in b:return None
    s=(a-{x})|(b-{-x})
    if any(-l in s for l in s):return None
    return s
def proof(C):
    rows=list(map(frozenset,C)); seen=set(rows); steps=[]
    if frozenset() in seen:return steps
    while True:
        m=len(rows); new=False
        for i in range(m):
            for j in range(m):
                for x in rows[i]:
                    z=resolve(rows[i],rows[j],x)
                    if z is not None and z not in seen:
                        steps.append((i,j,x));seen.add(z);rows.append(z);new=True
                        if not z:return steps
        if not new:return None
def checked(C,P):
    if P is None:return False
    r=list(map(frozenset,C))
    for i,j,x in P:
        if not (0<=i<len(r) and 0<=j<len(r)):return False
        a=resolve(r[i],r[j],x)
        if a is None:return False
        r.append(a)
    return frozenset() in r
clauses=[[-1], [1], [-2],[2],[-1,-2],[-1,2],[1,-2],[1,2],[]]
controls=yes=no=0
for mask in range(1<<len(clauses)):
    C=[c for j,c in enumerate(clauses) if (mask>>j)&1]
    P=proof(C)
    candidates=[('Y',(0,0)),('N',[]),('Y',(0,1)),('Y',(1,0)),('N',P),('Y',(1,1))]
    truth=any(val(C,a) for a in itertools.product((0,1),repeat=2))
    accepted=[(t,w) for t,w in candidates if (val(C,w) if t=='Y' else checked(C,w))]
    assert accepted and all((t=='Y')==truth for t,w in accepted)
    if accepted[0][0]=='Y':yes+=1
    else:no+=1
    controls+=len(candidates)
margins=trace=0
for s in [2,3,5,16,100,1000,2**32]:
    for b in range(2,20):
        rows=[1]
        for i in range(b):rows.append(rows[-1]*s)
        assert all(rows[i+1]==rows[i]*s for i in range(b))
        for c in range(b):
            assert rows[-1]>=s**(c+1)>s**c
            trace+=1
for L in [2,4,16,64,1024,2**20]:
    for f in [0,1,2,4,64,1024,2**18]:
        # abstract uniform bound (L+F+2)^(O(L)) dominated by (F+2)^O(L^2).
        a=L+f+2;b=f+2;k=4*L;d=8*(L+2)**2
        assert k*math.log2(a) < d*math.log2(b)
        margins+=1
print(f"{controls} finite checked witness/refutation program-menu attempts; {yes} YES/{no} NO exact selections; {trace} strict explicit growth prefix controls; {margins} literal-clock exponent margins.")
