"""Actual raw marked CNF, literal packed IPS arithmetic circuit and extension checks.
Small controls, not asymptotic PIT derandomization or proof-size lower bounds."""
from pathlib import Path
import sys,itertools,random
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
rng=random.Random(3051)

def enc(ws):
    z=(1,)
    for w in reversed(ws):z=(1,)*len(w)+(0,)+tuple(w)+z+(1,)
    return z
def dec(w):
    L=[]
    while w!=(1,):
        if not w or not w[-1]:return None
        t=w[:-1]
        try:n=t.index(0)
        except ValueError:return None
        t=t[n+1:]
        if n>len(t):return None
        L.append(t[:n]);w=t[n:]
    return L
def bits(n,k):return tuple((n>>j)&1 for j in range(k))
def val(w):return sum(b<<j for j,b in enumerate(w))
def code(gates):return enc([enc([bits(op,3),bits(a,max(1,a.bit_length())),bits(b,max(1,b.bit_length()))]) for op,a,b in gates])
def parser(w,dim):
    t=dec(w)
    if not t:return None
    G=[]
    for row in t:
        v=dec(row)
        if v is None or len(v)!=3 or len(v[0])!=3:return None
        op,a,b=map(val,v)
        if op in (0,1):
            if a or b:return None
        elif op==2:
            if a>=dim or b:return None
        elif op in (3,4):
            if max(a,b)>=len(G):return None
        else:return None
        G.append((op,a,b))
    return G

def mod(a,f):
    while a.bit_length()>=f.bit_length():a^=f<<(a.bit_length()-f.bit_length())
    return a
def mul(a,b,f):
    r=0
    while b:
        if b&1:r^=a
        a<<=1;b>>=1
    return mod(r,f)
def gcd(a,b):
    while b:a,b=b,mod(a,b)
    return a
def irr(f,m):
    if f.bit_length()!=m+1 or not(f&1):return False
    x=mod(2,f);y=x
    for j in range(1,m+1):
        y=mul(y,y,f)
        if j<=m//2 and gcd(y^x,f)!=1:return False
    return y==x
def getirr(m):
    while True:
        f=(1<<m)|rng.getrandbits(m)|1
        if irr(f,m):return f

def evalg(G,x,f):
    a=[]
    for op,i,j in G:
        if op<=1:v=op
        elif op==2:v=x[i]
        elif op==3:v=a[i]^a[j]
        else:v=mul(a[i],a[j],f)
        a.append(v)
    return a[-1]
def clauses(F):
    # input fixture already literal normalized; erase tautologies and duplicate clauses
    out=[]
    for c in F:
        d=dict(c)
        if any(d.get(v)!=b for v,b in c):continue
        out.append(sorted(set(c)))
    return out
def pols(F,x,f):
    r=[]
    for c in F:
        a=1
        for v,b in c:a=mul(a,(x[v]^1) if b else x[v],f)
        r.append(a)
    return r+[mul(z,z,f)^z for z in x]
def builder(F,n):
    G=[]
    def node(op,a=0,b=0):
        G.append((op,a,b));return len(G)-1
    zero=node(0);one=node(1)
    X=[node(2,v) for v in range(n)]
    Z=[node(2,n+i) for i in range(len(F)+n)]
    neg=[node(3,v,one) for v in X]
    acc=zero
    for a in itertools.product((0,1),repeat=n):
        ii=next(i for i,c in enumerate(F) if all(bool(a[v])!=b for v,b in c))
        used={v for v,b in F[ii]}
        w=Z[ii]
        for j in range(n):
            if j not in used:w=node(4,w,X[j] if a[j] else neg[j])
        acc=node(3,acc,w)
    assert acc==len(G)-1
    return G

cases=[
 (1,[[(0,True)],[(0,False)]]),
 (2,[[(0,True),(1,True)],[(0,True),(1,False)],[(0,False)]]),
 (3,[[(0,True)],[(0,False)],[(1,True),(2,False)]]),
 (3,[list(zip(range(3),map(bool,a))) for a in itertools.product((0,1),repeat=3)]),
]
cnt=checks=reject=0;maxwire=0
for n,F0 in cases:
    F=clauses(F0)
    raw=N.encode_formula(F)
    # actual raw parser Val exhaustive
    for w in itertools.product((0,1),repeat=n):
        assert not N.raw_verify(raw,w)
    G=builder(F,n); wire=code(G); assert parser(wire,n+len(F)+n)==G
    m=len(G)+(len(raw)+2).bit_length()+3;f=getirr(m)
    field=bits(f,m+1)
    pkt=enc([wire,field])
    assert dec(pkt)==[wire,field] and irr(val(field),m)
    assert (1<<m) > 4*((len(raw)+2)*(1<<len(G)))
    maxwire=max(maxwire,len(pkt))
    # exact symbolic multilinear product partition is checked by exhaustive
    # Boolean rows plus separate randomized extension identities
    for _ in range(64):
        x=[rng.getrandbits(m) for _ in range(n)]
        assert evalg(G,x+[0]*(len(F)+n),f)==0
        assert evalg(G,x+pols(F,x,f),f)==1
        checks+=1
        # mutate certificate to C+1, which fails BOTH actual required identities
        bad=G+[(1,0,0),(3,len(G)-1,len(G))]
        assert evalg(bad,x+[0]*(len(F)+n),f)==1
        reject+=1
    # SAT formula with same number clauses: all clauses x0 true etc, choose full true witness
    SF=[[(j%n,True)] for j in range(len(F))]
    # ensure full native width n even if fewer clauses
    SF[-1]=[(n-1,True)]
    satraw=N.encode_formula(SF)
    assert N.raw_verify(satraw,(1,)*n)
    x=[1]*n
    assert all(z==0 for z in pols(SF,x,f))
    assert evalg(G,x+pols(SF,x,f),f)==0
    assert not irr(f^1,m)
    assert parser(wire[:-1],n+len(F)+n) is None
    cnt+=1
print("actual raw IPS cases",cnt,"extension point pairs",checks,"mutated identity rejects",reject,
      "SAT substitution/common zero controls",cnt,"max packed certificate bits",maxwire)
