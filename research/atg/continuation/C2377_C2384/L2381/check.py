"""Actual native absolute-overwrite versus relative-XOR trace forms."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2297_C2304/L2302'))
from portfolio import N,P,Q,compile_portfolio,enc,run_portfolio

def strip(rows):
    H=[r[:4] for r in rows]
    W=[]
    for a,b in zip(rows,rows[1:]):
        W.append(tuple(dict(b[4][j]).get(a[3][j],0) for j in range(5)))
    return H,W

def at(H,W,t,j,i):
    # Last *absolute*, including zero, write to this cell.
    return next((W[s][j] for s in range(t-1,-1,-1) if H[s][3][j]==i),0)

def expand(H,W):
    T=len(W)
    return [(*h,tuple(tuple((i,v) for i in range(T+1) if (v:=at(H,W,t,j,i)))
                      for j in range(5))) for t,h in enumerate(H)]

def check_sparse(E,raw,H,W,ep,yes):
    q,tracks=ep;T=len(W)
    assert len(H)==T+1 and T>=1 and H[0]==(0,0,0,(0,)*5)
    for t in range(T):
        i,s,h,HH=H[t]
        assert i==t and s<q and 0<=h<=len(raw)+1 and len(HH)==5 and all(0<=k<=T for k in HH)
        w=tuple(at(H,W,t,j,HH[j]) for j in range(5))
        rr=tracks[N.scan_index(s,N.read_input(raw,h),w)]
        assert tuple(rr.actions[:5])==W[t]
        b=rr.actions
        assert H[t+1]==(t+1,rr.dest,min(len(raw)+1,N.move(h,b[5])),
                         tuple(N.move(HH[j],b[j+6]) for j in range(5)))
    assert H[-1][1]==q+(not yes)

def run(E,ep,F):
    q,rr=ep;raw=tuple(Q.unmark(F))
    m=N.Machine(raw,5,q,lambda s,a,w:rr[N.scan_index(s,a,w)])
    rows=[P.snap(m)]
    while m.s<q:
        m.step();rows.append(P.snap(m))
        assert m.t<10000
    return rows

count=bits=coord=0
A=((0,0),(1,0))
E,ep,u=compile_portfolio(A)
for b in product((0,1),repeat=2):
    F=enc([[(0,b[0])],[(1,b[1])]])
    z,w,t=run_portfolio(E,ep,u,A,F)
    rows=run(E,ep,F);H,W=strip(rows);raw=tuple(Q.unmark(F))
    check_sparse(E,raw,H,W,ep,w is not None)
    rows2=expand(H,W);assert rows2==rows
    z2=Q.packet(P.build(E,raw,rows2,len(Q.unmark(u)),w))
    assert z2==z and Q.qcheck(E,u,F,bytearray(),z2,ep)
    count+=1;bits+=len(z);coord+=5*(t+1)**2
    if W:
        corrupt=list(W);corrupt[0]=((W[0][0]+1)%3,*W[0][1:])
        try:check_sparse(E,raw,H,corrupt,ep,w is not None)
        except AssertionError:pass
        else:raise AssertionError('accepted corrupt sparse')
print('portfolio byte-identical packets',count,'bits',bits,'workspace symbol coordinates',coord)

# Fixed literal machine: one nonterminal state, terminal NO, write binary parity
# on cell zero, every input head movement depends only on the marker.
q=1;rs=[]
for s,a,w in product(range(q),range(4),product(range(3),repeat=5)):
    val=(w[0] % 2) ^ int(a==2)
    rs.append(N.Row(q+1 if a==3 else 0,(val,0,0,0,0,1 if a==3 else 2,1,1,1,1,1)))
rs=tuple(rs);E=N.serialize(rs,q,5);ep=N.parse(E,5);assert ep==(q,rs)
u=Q.mark((1,1));count=bits=coords=0
for n in range(1,7):
 for x in product((0,1),repeat=n):
    F=Q.mark(x);rows=run(E,ep,F);H,W=strip(rows);check_sparse(E,x,H,W,ep,False)
    rows2=expand(H,W);assert rows2==rows
    z=Q.packet(P.build(E,x,rows2,2,None));assert Q.qcheck(E,u,F,bytearray(),z,ep)
    toggles=tuple(W[s][0]^at(H,W,s,0,0) for s in range(len(W)))
    assert toggles==(0,*x,0)
    assert all(H[s][1]==(0 if s<len(W) else q+1) and H[s][3]==(0,)*5 for s in range(len(H)))
    assert [H[s][2] for s in range(len(H))]==list(range(n+2))+[n+1]
    assert all(at(H,W,s,0,0)==sum(toggles[:s])%2 for s in range(len(H)))
    count+=1;bits+=len(z);coords+=len(H)
print('fixed toggle-machine native Q packets',count,'bits',bits,'parity prefix controls',coords)
# The same obstruction on syntactically formed UNSAT raw CNF, not only marked
# arbitrary input. Fixed contradictory clauses plus variable-sign clauses.
count=bits=0
for n in range(1,4):
 for x in product((0,1),repeat=n):
    F=enc([[(0,0)],[(0,1)]]+[[(0,b)] for b in x])
    F0=enc([[(0,0)],[(0,1)]]+[[(0,0)] for b in x])
    raw=tuple(Q.unmark(F));r0=tuple(Q.unmark(F0))
    assert len(raw)==len(r0) and sum(a!=b for a,b in zip(raw,r0))==sum(x)
    assert not Q.val(F,Q.mark((0,))) and not Q.val(F,Q.mark((1,)))
    rows=run(E,ep,F);H,W=strip(rows);check_sparse(E,raw,H,W,ep,False)
    rows2=expand(H,W);assert rows2==rows
    assert at(H,W,len(W),0,0)==(sum(r0)+sum(x))%2
    z=Q.packet(P.build(E,raw,rows2,2,None));assert Q.qcheck(E,u,F,bytearray(),z,ep)
    count+=1;bits+=len(z)
print('formed UNSAT parity projection packets',count,'bits',bits)
