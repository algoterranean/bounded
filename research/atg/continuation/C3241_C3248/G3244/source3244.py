"""Physical immediate-YES seed/output carrier and literal NW-coordinate fixture.
The toy f=xor and tiny designs are controls, not a hard NW generator."""
from pathlib import Path
import sys
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2009_C2016'/'G2012'))
import outer as O
N=O.N;P=O.P
def raw(F):return tuple(N.encode_formula([list(c)for c in F]))

def carrier(x,b):
    data=tuple(x)+tuple(b);q=1+len(data);rows=[]
    for s in range(q):
        if s==0:d=q
        else:d=data[s-1] # physically present unreachable row destinations
        rows.extend([N.Row(d,(0,)*5+(1,)*6)]*972)
    E=N.serialize(rows,q,5);ep=(q,tuple(rows))
    assert N.parse(E,5)==ep
    return E,ep
def decode_carrier(E,ep,n,m):
    q,rows=ep
    assert q==1+n+m and rows[0].dest==q
    data=tuple(rows[972*s].dest for s in range(1,q))
    assert all(z in (0,1)for z in data)
    return data[:n],data[n:]

def real_reply(E,ep,d,F,a):
    q,rows=ep;M=N.Machine(F,5,q,lambda s,x,w:rows[N.scan_index(s,x,w)])
    H=[P.snap(M)];M.step();H.append(P.snap(M));assert M.s==q and M.t==1
    z=O.packet(P.build(E,F,H,d,a))
    ok=O.qcheck(E,O.mark((1,)*d),O.mark(F),O.mark(()),z,ep)
    return z,ok

def xor_gate(i,j,k):
    return [tuple((l,1-v)for l,v in zip((i,j,k),a))
            for a in product((0,1),repeat=3)if a[2]!=(a[0]^a[1])]
def coord_formula(x,J,b,i):
    a,c=x[J[i][0]],x[J[i][1]]
    C=xor_gate(0,1,2)+[((0,a),),((1,c),),((2,b[i]),)]
    return raw(C),(a,c,b[i])

def padded_formula(b,tail):
    """Toy g_l(seed)=seed || xor(seed0,seed1), h appends free tail.
       Exact same gate assignment plus one literal forced variable per tail bit."""
    l=len(b)-1
    C=xor_gate(0,1,l)+[((i,v),)for i,v in enumerate(b)]
    C += [((l+1+j,v),)for j,v in enumerate(tail)]
    return raw(C)
def product_formula(bs):
    l=len(bs[0])-1;w=l+1;C=[]
    for j,b in enumerate(bs):
        assert len(b)==w
        sh=j*w
        C += xor_gate(sh,sh+1,sh+l)
        C += [((sh+i,v),)for i,v in enumerate(b)]
    return raw(C)
def g(x):return tuple(x)+(x[0]^x[1],)
