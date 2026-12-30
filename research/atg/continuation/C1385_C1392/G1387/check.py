"""F2 affine chart pullbacks, augmented RREF, actual raw CNF lift/projection.
Finite controls only, no native compiler claim and no cryptographic test.
"""
from itertools import product
from random import Random
from math import isqrt
R=Random(1387)

def pairs(q):return [(i,j) for i in range(q) for j in range(i,q)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))%2
def mv(A,v):return [dot(r,v) for r in A]
def mm(A,B):return [[dot(r,c) for c in zip(*B)] for r in A]
def eye(q):return [[int(i==j) for j in range(q)] for i in range(q)]
def rref(A,n=None):
    A=[r[:] for r in A];k=0;n=len(A[0]) if n is None and A else (n or 0)
    for j in range(n):
        p=next((i for i in range(k,len(A)) if A[i][j]),None)
        if p is None:continue
        A[k],A[p]=A[p],A[k]
        for i in range(len(A)):
            if i!=k and A[i][j]:A[i]=[a^b for a,b in zip(A[i],A[k])]
        k+=1
    return [r for r in A if any(r)]
def inv(T):
    q=len(T);A=rref([r+s for r,s in zip(T,eye(q))],q)
    assert [r[:q] for r in A]==eye(q)
    return [r[q:] for r in A]
def pull(rows,T):
    q=len(T);P=pairs(q);idx={a:i for i,a in enumerate(P)};out=[]
    for row in rows:
        coeff=[0]*len(P)
        for bit,(i,j) in zip(row[:-1],P):
            if bit:
                for a in range(q):
                    for b in range(q):coeff[idx[min(a,b),max(a,b)]]^=T[i][a]&T[j][b]
        out.append(coeff+[row[-1]])
    return out

def descriptor(rows,T):
    q=len(T);s=[0]*(len(pairs(q))+1);s[0]=s[-1]=1
    return rref(pull(rows,T)+[s])
def sat_rows(rows,v):
    mon=[v[i]*v[j] for i,j in pairs(len(v))]
    return all(dot(r[:-1],mon)==r[-1] for r in rows)
P=((0,True),(0,False));Q=tuple(reversed(P))
def raw(clauses):
    out=[]
    for c in clauses:
        out += [0,0,0]
        for j,s in c:out += [0,1,0 if s else 1]+[1,0,0]*(j+1)+[1,0,1]
        out += [0,0,1]
    return tuple(out+[1])
def data_bits(ns,q,T,rows,tag):
    # Finite reference self-delimiting payload; prod layout checks all dimensions.
    return [1]*ns+[0]+[1]*q+[0]+[b for r in T for b in r]+[1]*len(rows)+[0]+[b for r in rows for b in r]+[1]*len(tag)+[0]+tag

def compile_cnf(ns,q,T,rows,tag):
    data=data_bits(ns,q,T,rows,tag)
    clauses=[P]*len(data)+[Q]+[P if bit==0 else Q for bit in data]+[((0,True),)]
    gates=[];nextvar=q;products=[]
    for a,b in pairs(q):
        z=nextvar;nextvar+=1;products.append(z);gates.append((z,a,b,'and'))
        clauses += [((a,False),(b,False),(z,True)),((a,True),(z,False)),((b,True),(z,False))]
    for r in rows:
        args=[z for z,c in zip(products,r[:-1]) if c]
        if not args:
            if r[-1]:clauses.append(())
            continue
        a=args[0]
        for b in args[1:]:
            z=nextvar;nextvar+=1;gates.append((z,a,b,'xor'))
            for av,bv,zv in product((0,1),repeat=3):
                if zv!=(av^bv):clauses.append(((a,not av),(b,not bv),(z,not zv)))
            a=z
        clauses.append(((a,bool(r[-1])),))
    return clauses,gates,nextvar

def lift(v,gates):
    a=v[:]
    for z,x,y,op in gates:
        assert z==len(a);a.append((a[x]&a[y]) if op=='and' else (a[x]^a[y]))
    return a+[1]
def verify(clauses,w):
    width=max((j+1 for c in clauses for j,p in c),default=0)
    return len(w)==width+1 and w[-1]==1 and all(any(bool(w[i])==p for i,p in c) for c in clauses)

def randomT(q):
    T=eye(q)
    for _ in range(q*q):
        i=R.randrange(1,q);j=R.choice([j for j in range(q) if i!=j]);T[i]=[a^b for a,b in zip(T[i],T[j])]
    return T
cc=0;vc=0;rc=0
for q in range(2,6):
    d=len(pairs(q))
    for j in range(50):
        rows=[[R.randrange(2) for _ in range(d+1)] for _ in range(R.randrange(1,7))]
        T=randomT(q);Ti=inv(T);new=pull(rows,Ti)
        # invertible elementary row ops, append redundant combinations, shuffle
        if len(new)>1:
            for _ in range(4):
                a,b=R.sample(range(len(new)),2);new[a]=[x^y for x,y in zip(new[a],new[b])]
        new.append([x^y for x,y in zip(new[0],new[-1])]);R.shuffle(new)
        assert descriptor(rows,eye(q))==descriptor(new,T);cc+=1
        c1,g1,_=compile_cnf(1,q,eye(q),rows,[0,1]);c2,g2,_=compile_cnf(1,q,T,new,[1,0,1,j%2]);assert raw(c1)!=raw(c2)
        for u in ([1]+list(a) for a in product((0,1),repeat=q-1)):
            v=mv(T,u);assert mv(Ti,v)==u and v[0]==1;vc+=1
            good=sat_rows(rows,u);assert sat_rows(new,v)==good
            assert verify(c1,lift(u,g1))==good and verify(c2,lift(v,g2))==good;rc+=2
print(f'canonical augmented row-space controls={cc}; affine chart roundtrips={vc}; actual marked raw generated witness checks={rc}')

def parse_raw(z):
    i=0;clauses=[]
    while z[i:]!=(1,):
        assert z[i:i+3]==(0,0,0);i+=3;c=[]
        while z[i:i+3]!=(0,0,1):
            assert z[i:i+2]==(0,1);sg=not z[i+2];i+=3;j=0
            while z[i:i+3]==(1,0,0):j+=1;i+=3
            assert j>0 and z[i:i+3]==(1,0,1);i+=3;c.append((j-1,sg))
        i+=3;clauses.append(tuple(c))
    return clauses

def recognize(z):
    try:
        c=parse_raw(z);k=0
        while k<len(c) and c[k]==P:k+=1
        assert k<len(c) and c[k]==Q and k+1+k<=len(c)
        ds=[]
        for a in c[k+1:k+1+k]:
            assert a in (P,Q);ds.append(int(a==Q))
        i=0
        def unary():
            nonlocal i
            j=i
            while i<len(ds) and ds[i]:i+=1
            assert i<len(ds);n=i-j;i+=1;return n
        def take(n):
            nonlocal i
            assert i+n<=len(ds);r=ds[i:i+n];i+=n;return r
        ns=unary();q=unary();assert q>=2
        T=[take(q) for _ in range(q)];assert T[0]==eye(q)[0];inv(T)
        nr=unary();rows=[take(len(pairs(q))+1) for _ in range(nr)]
        nt=unary();tag=take(nt);assert i==len(ds)
        f,g,w=compile_cnf(ns,q,T,rows,tag);assert raw(f)==z
        return ns,q,descriptor(rows,T)
    except (AssertionError,IndexError):return None
parse_checks=0
for q in range(2,5):
    d=len(pairs(q))
    for _ in range(12):
        rows=[[R.randrange(2) for _ in range(d+1)] for _ in range(3)];T=randomT(q);new=pull(rows,inv(T))
        f,_,_=compile_cnf(1,q,eye(q),rows,[0,1]);g,_,_=compile_cnf(1,q,T,new,[1]*4)
        assert recognize(raw(f))==recognize(raw(g))==(1,q,descriptor(rows,eye(q)));parse_checks+=2
        assert recognize(raw(f)[:-1]+(0,)) is None
        assert recognize(raw(g)[:-7]+(1,)) is None;parse_checks+=2
print(f'exact marked raw compiler recognition/rejection controls={parse_checks}')
