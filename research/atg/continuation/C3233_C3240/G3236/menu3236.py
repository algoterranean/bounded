"""Exact native immediate-YES menu replay, genuine raw Val and Q fibers."""
from pathlib import Path
import sys
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2009_C2016'/'G2012'))
import outer as O
N=O.N;P=O.P
q=1;rows=[N.Row(q,(0,)*5+(1,)*6)for _ in range(972)]
E=N.serialize(rows,q,5);ep=(q,rows);u=O.mark((1,))
assert N.parse(E,5)==(q,tuple(rows))

def raw(F):return tuple(N.encode_formula([list(c)for c in F]))
def gf(a):return a[0],a[1],a[0]^a[1]
def core(b):
    # exact generator output formula: two seed variables+ XOR gate output.
    C=[]
    for x,y,z in product((0,1),repeat=3):
        if z!=(x^y):C.append(tuple((i,1-v)for i,v in enumerate((x,y,z))))
    C.extend([((i,v),)for i,v in enumerate(b)])
    return tuple(C)

def route(prefix,nb):
    # Arbitrary actual prefix-dependent control, including full paid packet lengths.
    if not prefix:return 0,[(0,1)],(1,0,0)
    F=O.fields(prefix[-1]);a=O.unmark(F[4]);assert a is not None
    j=(sum(a)+sum(map(len,prefix)))%nb
    swaps=[(0,2)]if a[0]else [(1,2)]
    if len(prefix)%2:swaps.append((0,1))
    return j,swaps,(a[1],a[2],len(prefix)%2)

def transform(F,a,swaps,flips):
    # new index π(i), transport the same field of the assignment and literal sign.
    pi=list(range(len(a)))
    for i,j in swaps:pi[i],pi[j]=pi[j],pi[i]
    b=[0]*len(a)
    for i,j in enumerate(pi):b[j]=a[i]^flips[i]
    C=tuple(tuple((pi[i],v^flips[i])for i,v in row)for row in F)
    return C,tuple(b)

def record(F,a):
    M=N.Machine(F,5,q,lambda s,b,w:rows[N.scan_index(s,b,w)])
    H=[P.snap(M)];M.step();H.append(P.snap(M));assert M.s==q
    return O.packet(P.build(E,F,H,1,a))

def play(menu,As,rounds):
    prefix=[];selected=[];actual=[];used=[]
    for i in range(rounds):
        j,swaps,flips=route(prefix,len(menu))
        b=As[j];F,a=transform(menu[j],b,swaps,flips)
        f=raw(F);z=record(f,a)
        v=N.raw_verify(raw(menu[j]),b)
        got=O.qcheck(E,u,O.mark(f),O.mark(()),z,ep)
        assert got==bool(v)==bool(N.raw_verify(f,a))
        prefix.append(z);selected.append(v);actual.append(got);used.append(j)
    return all(actual),tuple(used),tuple(actual),prefix
