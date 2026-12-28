"""Padded actual raw ER and literal block-neighbor simulation controls.
Not an emitted whole native checker or ordinary PV kernel derivation."""
from pathlib import Path
from itertools import product
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1139_corrected_bound_bridge'))
from native_wrapper1130 import encode_formula,raw_verify
R=Random(1691)
def unary(n):return (1,)*n+(0,)
def hot(i,N):
    assert 0<=i<N
    return tuple(int(j==i) for j in range(N))
def signed(i):return 2*(abs(i)-1)+(i<0)
def invsign(i):return (-1 if i%2 else 1)*(i//2+1)
def rawparse(F):
    if len(F)%3:return None
    ts=[4*F[i]+2*F[i+1]+F[i+2] for i in range(0,len(F),3)]
    i=0;rows=[];starts=[];v=0
    while i<len(ts):
        if ts[i]!=0:return None
        starts.append(i);i+=1;C=set()
        while i<len(ts) and ts[i]!=1:
            if ts[i] not in (2,3):return None
            sg=1 if ts[i]==2 else -1;i+=1;j=i
            while i<len(ts) and ts[i]==4:i+=1
            if i==j or i==len(ts) or ts[i]!=5:return None
            a=i-j;v=max(v,a);C.add(sg*a);i+=1
        if i==len(ts):return None
        i+=1;rows.append(frozenset(C))
    return v,starts,rows
def construct(F,E,rs):
    v,starts,rows=rawparse(F);m,k,r=len(rows),len(E),len(rs);s=v+k;h=m+3*k+r
    for t,(a,b) in enumerate(E):
        z=v+t+1;assert abs(a)<z and abs(b)<z
        rows.extend(map(frozenset,[[-z,a],[-z,b],[z,-a,-b]]))
    for i,j,p in rs:
        assert p in rows[i] and -p in rows[j]
        rows.append((rows[i]-{p})|(rows[j]-{-p}))
    return (unary(v)+unary(m)+unary(k)+unary(r)+
      tuple(x for q in starts for x in hot(q,len(F)//3))+
      tuple(x for C in rows for x in (int(invsign(i) in C) for i in range(2*s)))+
      tuple(x for a,b in E for q in (a,b) for x in hot(signed(q),2*s))+
      tuple(x for i,j,p in rs for H in (hot(i,h),hot(j,h),hot(signed(p),2*s)) for x in H))
def verify(F,pi):
    j=0
    def get(n):
        nonlocal j
        if j+n>len(pi):raise ValueError
        a=pi[j:j+n];j+=n;return a
    def un():
        nonlocal j
        n=0
        while j<len(pi) and pi[j]==1:j+=1;n+=1
        if j==len(pi):raise ValueError
        j+=1;return n
    def oh(n):
        x=get(n)
        if sum(x)!=1:raise ValueError
        return x.index(1)
    try:
        v,m,k,r=(un() for _ in range(4));s=v+k;h=m+3*k+r
        if h<1 or 2*s*h>len(pi):return False
        parsed=rawparse(F)
        if parsed is None:return False
        V,starts,C=parsed
        if V!=v or len(C)!=m:return False
        if [oh(len(F)//3) for _ in range(m)]!=starts:return False
        A=[get(2*s) for _ in range(h)]
        def same(i,cl):return all(A[i][q]==int(invsign(q) in cl) for q in range(2*s))
        for i,cl in enumerate(C):
            if not same(i,cl):return False
        for t in range(k):
            a,b=(invsign(oh(2*s)) for _ in range(2));z=v+t+1
            if max(abs(a),abs(b))>=z:return False
            if not all(same(m+3*t+d,c) for d,c in enumerate([{-z,a},{-z,b},{z,-a,-b}])):return False
        for t in range(r):
            row=m+3*k+t;i=oh(h);l=oh(h);p=oh(2*s)
            if max(i,l)>=row or not A[i][p] or not A[l][p^1]:return False
            if any(A[row][q]!=int((A[i][q] and q!=p) or (A[l][q] and q!=(p^1))) for q in range(2*s)):return False
        return j==len(pi) and any(not any(row) for row in A)
    except (ValueError,IndexError):return False
valid=reject=mutations=bits_tested=0
for trial in range(100):
    v=R.randrange(1,5);F=encode_formula([[(i,1-b) for i,b in enumerate(w)] for w in product((0,1),repeat=v)])
    E=[]
    for j in range(R.randrange(0,5)):
        E.append(tuple(R.choice([-1,1])*R.randrange(1,v+j+1) for _ in range(2)))
    rs=[];idx=list(range(2**v));nextrow=2**v+3*len(E)
    for p in range(v,0,-1):
        nxt=[]
        for a,b in zip(idx[::2],idx[1::2]):
            rs.append((a,b,p));nxt.append(nextrow);nextrow+=1
        idx=nxt
    pi=construct(F,E,rs);assert verify(F,pi);valid+=1;bits_tested+=len(pi)
    assert not any(raw_verify(F,w) for w in product((0,1),repeat=v))
    assert not verify(F,pi+(1,));reject+=1
    for i in R.sample(range(len(pi)),min(40,len(pi))):
        bad=pi[:i]+(1-pi[i],)+pi[i+1:]
        # every accepted mutation must still use a genuinely UNSAT raw F;
        # not all mutations destroy validity (e.g. irrelevant good gate choice).
        if not verify(F,bad):reject+=1
        mutations+=1
    G=encode_formula([[(v-1,1)]])
    assert not verify(G,pi);reject+=1
# Exact block-neighbor logical transition compared with direct tape writes/moves.
local=flag=0
for _ in range(1000):
    k=R.randrange(1,7);H=R.randrange(1,15)
    A=[[R.randrange(3) for _ in range(k)] for j in range(H)]
    heads=[R.randrange(H) for _ in range(k)]
    writes=[R.randrange(3) for _ in range(k)]
    moves=[R.choice([-1,0,1]) for _ in range(k)]
    newheads=[max(0,h+d) for h,d in zip(heads,moves)]
    H2=max(H,max(newheads)+1)
    direct=[x[:] for x in A]+[[0]*k for _ in range(H2-H)]
    for t in range(k):direct[heads[t]][t]=writes[t]
    def sy(j,t):return A[j][t] if 0<=j<H else 0
    def hd(j,t):return 0<=j<H and heads[t]==j
    for j in range(H2):
        for t in range(k):
            d=moves[t]
            out=writes[t] if hd(j,t) else sy(j,t)
            h=(d==0 and hd(j,t)) or (d==1 and hd(j-1,t)) or (d==-1 and (hd(j+1,t) or (j==0 and hd(j,t))))
            assert out==direct[j][t];local+=1
            assert h==(newheads[t]==j);flag+=1
print('padded actual ER',valid,'certificate bits',bits_tested,'mutations',mutations,'rejected controls',reject,'block symbol controls',local,'head flag controls',flag)
