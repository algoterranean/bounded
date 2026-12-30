"""Actual raw parser and exact Less comparator fixture; no full native checker claim."""
from pathlib import Path
import sys, importlib.util, struct
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(spec);sys.modules[spec.name]=P;spec.loader.exec_module(P)
sk=Ed25519PrivateKey.generate();pk=sk.public_key()
def msg(F):return b'G1916'+struct.pack('>I',len(F))+bytes(F)
def sign(F):return sk.sign(msg(F))
def valid(F,c):pk.verify(c,msg(F));return True
def less(F,w):
    C=list(P.parse(F));b=P.unmark(w);n=len(b);C.append(tuple((n+i,1) for i in range(n)))
    for i in range(n):
        s=n+i
        if not b[i]:C.append(((s,0),));continue
        C.append(((s,0),(i,0)))
        for j in range(i):C.append(((s,0),(j,b[j])))
    return P.encode(tuple(C))
def mark(n,j):return P.mark(tuple((j>>(n-1-i))&1 for i in range(n)))
def lift(F,w,z):
    x=P.unmark(z);y=P.unmark(w);i=next(i for i,(a,b) in enumerate(zip(x,y)) if a!=b)
    assert x[:i]==y[:i] and x[i]==0 and y[i]==1
    v=P.mark(x+tuple(int(j==i) for j in range(len(x))))
    assert P.verify(less(F,w),v);return v
moves=neg=minimum=0
for n in range(1,11):
    F=P.encode((((n-1,0),(n-1,1)),))
    assert P.width(P.parse(F))==n
    c=sign(F);w=mark(n,2**n-1)
    assert P.verify(F,w) and valid(F,c);moves+=1;neg+=1
    for j in range(2**n-1,0,-1):
        w=mark(n,j);z=mark(n,j-1);L=less(F,w);v=lift(F,w,z);c=sign(L)
        assert P.verify(F,w) and P.verify(F,z) and P.verify(L,v) and valid(L,c)
        assert P.unmark(z)<P.unmark(w)
        moves+=1
    w=mark(n,0);L=less(F,w);c=sign(L)
    assert P.verify(F,w) and valid(L,c)
    C=P.parse(L); assert C[1]==tuple((n+i,1) for i in range(n))
    assert tuple(C[2:])==tuple(((n+i,0),) for i in range(n))  # selector contradiction, all widths
    minimum+=1
    assert (2**n-1)+1==2**n
# Query a discarded NEG on actual F, then retain only a true MIN on same F.
fresh_tests=0
for n in range(1,11):
    F=P.encode((((n-1,0),(n-1,1)),));w=mark(n,0);L=less(F,w)
    speculative=[(F,sign(F))];retained=[(L,sign(L))]
    pair=speculative[0];assert F!=L and P.verify(F,w)
    assert valid(*pair) and F not in [x[0] for x in retained] and pair not in retained
    assert F in [x[0] for x in speculative+retained] and pair in speculative+retained
    fresh_tests+=1
print(f'{neg} actual signed NEG contrary witnesses; {moves-neg} actual exact signed MIN predecessor/comparator contrary witnesses; {moves} total candidate replacements.')
print(f'{minimum} actual terminal MIN-zero controls; {fresh_tests} discarded exact signed literal/pair real-log freshness controls.')
print('Actual marked parser and Less syntax, deterministic Ed25519 literal signatures; no arbitrary-native checker, full security, or independence assertion from tests.')
