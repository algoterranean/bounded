"""Actual deterministic sparse F2 Nullstellensatz packet for dense CP.
The caller pays dimension data, dense T and unary k. Monomials are sorted
repeated 0-based variable indices, so every exponent unit is physically paid.
No formal-to-Boolean reduction in the verifier.
"""
from itertools import product

def gamma(n):
    assert type(n) is int and n>=0
    b=bin(n+1)[2:]
    return (0,)*(len(b)-1)+tuple(map(int,b))

def encode(coeffs,n):
    out=[]
    out.extend(gamma(len(coeffs)))
    for P in coeffs:
        rows=sorted(P)
        assert len(rows)==len(set(rows))
        out.extend(gamma(len(rows)))
        for row in rows:
            assert tuple(sorted(row))==tuple(row)
            assert all(type(i) is int and 0<=i<n for i in row)
            out.extend(gamma(len(row)))
            for i in row:out.extend(gamma(i))
    out.append(1)
    return bytes(out)

def decode(packet,n,m):
    # Exact cursor and bounded physical counts; huge gamma numbers never
    # control unbounded loops. Python integer arithmetic on paid bit length.
    L=len(packet)
    if not L or packet[-1]!=1 or any(b not in (0,1) for b in packet):return None
    j=0;end=L-1
    def nat():
        nonlocal j
        z=0
        while j<end and packet[j]==0:j+=1;z+=1
        if j+z>=end:raise ValueError
        x=0
        for b in packet[j:j+z+1]:x=2*x+b
        j+=z+1;return x-1
    def count():
        k=nat()
        if k>end-j:raise ValueError
        return k
    try:
        if count()!=m:return None
        out=[]
        for _ in range(m):
            P=[];prev=None
            for _ in range(count()):
                row=tuple(nat() for _ in range(count()))
                if any(i>=n for i in row) or tuple(sorted(row))!=row:return None
                if prev is not None and row<=prev:return None
                P.append(row);prev=row
            out.append(tuple(P))
        if j!=end:return None
        return tuple(out)
    except (ValueError,IndexError):
        return None

def geometry(d,k):
    a,b,c=d;L=a+b+c
    if not all(type(t) is int and t>=1 for t in d) or type(k) is not int or k<0:raise ValueError
    n=k*L
    mon=[tuple((l*L+i,l*L+a+j,l*L+a+b+h) for l in range(k))
         for i,j,h in product(range(a),range(b),range(c))]
    return n,mon

def toggle(P,m):
    if m in P:P.remove(m)
    else:P.add(m)

def eqpoly(T,d,k):
    # Shape check BEFORE any enumeration; huge claimed dimensions on a
    # short malformed dense tensor must be rejected without expansion.
    a,b,c=d
    if not all(type(t) is int and t>=1 for t in d) or a*b*c!=len(T) or any(v not in (0,1) for v in T):raise ValueError
    n,mon=geometry(d,k)
    eq=[tuple(ts)+( ((),) if bit else () ) for bit,ts in zip(T,mon)]
    eq.extend(((j,j),(j,)) for j in range(n))
    return n,eq

def verify(T,d,k,packet):
    try:n,eq=eqpoly(T,d,k)
    except (ValueError,TypeError):return False
    coeff=decode(packet,n,len(eq))
    if coeff is None:return False
    result=set()
    for G,p in zip(coeff,eq):
        for a in G:
            for b in p:toggle(result,tuple(sorted(a+b)))
    return result=={()}

def verify_paid(T,d,marked_unary_k,packet):
    # Original physical threshold lane: k ones plus its final true marker.
    if not marked_unary_k or any(b!=1 for b in marked_unary_k):return False
    return verify(T,d,len(marked_unary_k)-1,packet)

def multilinear(mask,vs):
    # Exact formal multilinear indicator: Mobius transform of Boolean table.
    # Variable lists are sorted, inputs are table row bits in same order.
    r=len(vs);a=[(mask>>j)&1 for j in range(1<<r)]
    for i in range(r):
        step=1<<i
        for base in range(0,1<<r,2*step):
            for j in range(step):a[base+step+j]^=a[base+j]
    return {tuple(vs[j] for j in range(r) if i>>j&1) for i,b in enumerate(a) if b}

def partition(T,d,k):
    n,mon=geometry(d,k);N=len(T)
    if N!=len(mon) or any(v not in (0,1) for v in T):raise ValueError
    groups=[[] for _ in T]
    # Exponential general completeness construction, not verifier cost.
    for u in range(1<<n):
        failed=next((i for i,(bit,ts) in enumerate(zip(T,mon))
                     if bit^(sum(all(u>>j&1 for j in t) for t in ts)&1)),None)
        if failed is None:return 'yes',tuple((u>>j)&1 for j in range(n))
        groups[failed].append(u)
    coeff=[set() for _ in range(N+n)];vs=tuple(range(n))
    for i,us in enumerate(groups):
        if not us:continue
        coeff[i]=multilinear(sum(1<<u for u in us),vs)
        for a,b,c in mon[i]:
            for j,req,tail in ((a,(),(b,c)),(b,(a,),(c,)),(c,(a,b),())):
                mask=0
                for u in us:
                    if all(u>>r&1 for r in req):
                        v=(u&((1<<j)-1))|((u>>(j+1))<<j)
                        mask^=1<<v
                for monom in multilinear(mask,tuple(v for v in vs if v!=j)):
                    toggle(coeff[N+j],tuple(sorted(monom+tail)))
    packet=encode(coeff,n)
    assert verify(T,d,k,packet)
    return 'no',packet

def pc_expand(T,d,k,packet):
    """Explicit sparse polynomial calculus derivation, input/variable
    multiplication/addition; every line's full monomial list is supplied.
    PC is PCR using no complement variables."""
    if not verify(T,d,k,packet):return None
    n,eq=eqpoly(T,d,k);coeff=decode(packet,n,len(eq))
    lines=[]
    def put(op,args,p):
        lines.append((op,tuple(args),tuple(sorted(p))))
        return len(lines)-1
    total=None
    for i,G in enumerate(coeff):
        if not G:continue
        A=put('ax',(i,),eq[i])
        for m in G:
            I=A
            for j in m:
                P=[tuple(sorted(a+(j,))) for a in lines[I][2]]
                I=put('mul',(I,j),P)
            if total is None:total=I
            else:
                P=set(lines[total][2])^set(lines[I][2])
                total=put('add',(total,I),P)
    assert total is not None and total==len(lines)-1 and lines[-1][2]==((),)
    return lines

def pc_check(T,d,k,lines):
    try:n,eq=eqpoly(T,d,k)
    except (TypeError,ValueError):return False
    db=[]
    try:
        for op,args,p in lines:
            if tuple(sorted(set(p)))!=p:return False
            if any(tuple(sorted(a))!=a or any(not 0<=j<n for j in a) for a in p):return False
            if op=='ax':
                i,=args
                if not 0<=i<len(eq):return False
                q=tuple(sorted(eq[i]))
            elif op=='mul':
                i,j=args
                if not 0<=i<len(db) or not 0<=j<n:return False
                q=tuple(sorted(tuple(sorted(a+(j,))) for a in db[i]))
            elif op=='add':
                i,j=args
                if not 0<=i<len(db) or not 0<=j<len(db):return False
                q=tuple(sorted(set(db[i])^set(db[j])))
            else:return False
            if q!=p:return False
            db.append(p)
        return bool(db) and db[-1]==((),)
    except (ValueError,TypeError,IndexError):return False
