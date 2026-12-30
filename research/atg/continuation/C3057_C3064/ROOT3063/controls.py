"""Actual dense F2 CP rank equations, cubic telescoping/Boolean ideal IPS.
Imports historical literal packet/field parser; previous controls print separately.
"""
from pathlib import Path
import itertools,sys,random
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3049_C3056/Z3051'))
import ips as P
rng=random.Random(3063)
def dims_eq(d,k):
    a,b,c=d
    triples=list(itertools.product(range(a),range(b),range(c)))
    # variables grouped by rank term, then three vectors
    L=a+b+c
    mon=[[ (l*L+i,l*L+a+j,l*L+a+b+h) for l in range(k)] for i,j,h in triples]
    return k*L,mon
def eval_p(T,mon,x,f):
    return [v^sumxor(P.mul(P.mul(x[i],x[j],f),x[h],f) for i,j,h in ts) for v,ts in zip(T,mon)] + [P.mul(z,z,f)^z for z in x]
def sumxor(it):
    v=0
    for t in it:v^=t
    return v
def evalbool(T,mon,w):
    return [v^sumxor(w[i]&w[j]&w[h] for i,j,h in ts) for v,ts in zip(T,mon)]
def cert(T,mon,n):
    G=[]
    def g(op,a=0,b=0):
        G.append((op,a,b));return len(G)-1
    zero=g(0);one=g(1)
    X=[g(2,j) for j in range(n)]
    Y=[g(2,n+j) for j in range(len(mon))]
    Z=[g(2,n+len(mon)+j) for j in range(n)]
    NX=[g(3,v,one) for v in X]
    def prod(L):
        v=one
        for a in L:v=g(4,v,a)
        return v
    def add(a,b):return g(3,a,b)
    def times(a,b):return g(4,a,b)
    acc=zero;rows=0
    for w in itertools.product((0,1),repeat=n):
        p=evalbool(T,mon,w); idx=p.index(1)
        lit=[X[i] if w[i] else NX[i] for i in range(n)]
        I=prod(lit);piece=times(I,Y[idx])
        for a,b,c in mon[idx]:
            # Cubic telescope D_a=X_b X_c, D_b=w_a X_c, D_c=w_a w_b.
            factors=[(a,times(X[b],X[c])),(b,X[c] if w[a] else zero),
                     (c,one if w[a] and w[b] else zero)]
            for j,d in factors:
                if d==zero:continue
                It=prod([v for k,v in enumerate(lit) if k!=j])
                piece=add(piece,times(times(It,d),Z[j]))
        acc=add(acc,piece);rows+=1
    assert acc==len(G)-1
    return G,rows
def syn_degree(G):
    d=[]
    for op,a,b in G:
        d.append(0 if op in (0,1) else 1 if op==2 else max(d[a],d[b]) if op==3 else d[a]+d[b])
    return d[-1]
cases=[
 ((1,1,1),0,(1,)),
 ((1,2,2),1,(1,0,0,1)),
 ((2,2,2),1,(1,0,0,0,0,0,0,1)),
]
total_rows=total_tests=mutated=common=0;maxbits=0
for dim,k,T in cases:
    n,mon=dims_eq(dim,k)
    assert all(any(evalbool(T,mon,w)) for w in itertools.product((0,1),repeat=n))
    G,rows=cert(T,mon,n);wire=P.code(G);assert P.parser(wire,n+len(mon)+n)==G
    D=3*syn_degree(G);m=max(4,(D+1).bit_length()+3);f=P.getirr(m)
    assert P.irr(f,m) and (1<<m)>8*D
    packet=P.enc([wire,P.bits(f,m+1)])
    assert P.dec(packet)==[wire,P.bits(f,m+1)]
    for _ in range(32):
        x=[rng.getrandbits(m) for i in range(n)]
        assert P.evalg(G,x+[0]*(len(mon)+n),f)==0
        assert P.evalg(G,x+eval_p(T,mon,x,f),f)==1
        bad=G+[(1,0,0),(3,len(G)-1,len(G))]
        assert P.evalg(bad,x+[0]*(len(mon)+n),f)==1
        total_tests+=1;mutated+=1
    # Same shape and threshold: zero tensor (genuine zero decomposition) is common zero.
    x=[0]*n;T0=(0,)*len(T)
    assert not any(evalbool(T0,mon,x))
    assert all(v==0 for v in eval_p(T0,mon,x,f))
    assert P.evalg(G,x+eval_p(T0,mon,x,f),f)==0
    common+=1
    total_rows+=rows;maxbits=max(maxbits,len(packet))
    print('rank query',dim,k,'factor variables',n,'honest IPS gates',len(G),'m',m,'formal degree bound',D,'paid bits',len(packet))
print('new tensor IPS cases',len(cases),'exact Boolean rows',total_rows,'extension identity pairs',total_tests,'mutated rejects',mutated,'SAT common zero',common,'max packet bits',maxbits)
