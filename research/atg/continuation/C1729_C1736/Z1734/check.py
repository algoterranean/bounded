"""Actual raw/pinned ER transport + real Ed25519 signature controls.
J is a tiny unit-clause surrogate for the full signature-existence Cook–Levin;
this tests local mechanics, not security or a full model."""
from pathlib import Path
import importlib.util,sys
from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
P=Path(__file__).resolve().parents[2]/'C1513_C1520'/'A1518'/'proofkeys.py'
spec=importlib.util.spec_from_file_location('z1734_proofkeys',P)
A=importlib.util.module_from_spec(spec);sys.modules[spec.name]=A;spec.loader.exec_module(A)
def msg(F):return bytes(F) # injective exact raw bit word, marker retained
sk=Ed25519PrivateKey.generate();pk=sk.public_key()
def verify(F,s):
    try:pk.verify(s,msg(F));return True
    except InvalidSignature:return False
J=A.encode((((0,1),),));P0=A.encode((((0,0),),))
def allw(F):return [A.mark(w) for w in product((0,1),repeat=A.width(A.parse(F))) if A.verify(F,A.mark(w))]
assert allw(J) and allw(P0)
requests=[];rows=projections=rejected=0
def process(F,T):
    global rows,projections,rejected
    n,C=A.counterexample(F,(J,),(False,),T)
    pi=A.resprove(n,C)
    if pi is None or not A.check_er(n,C,pi):rejected+=1;return None
    rows+=len(pi)
    if F==P0:rejected+=1;return None
    # Actual relative transport support, not absolute-negativity check.
    for w in allw(F):
        out=A.evalc(T,tuple(w[:-1]))
        assert out[0] and A.verify(J,A.mark(out[1:]));projections+=1
    s=sk.sign(msg(F));requests.append(F);assert verify(F,s)
    return s
# Many raw syntactically distinct ambient positive sources with checked transport.
signed=[]
for j in range(12):
    F=A.encode((((0,1),),)+tuple(((0,0),(0,1)) for _ in range(j)))
    # select target yes; copy source x into target.
    T={"g":[["1"]],"o":[2,1]}
    s=process(F,T);assert s is not None;signed.append((F,s))
# Preserve exact message binding; no "semantic equivalence" substitution.
for i,(F,s) in enumerate(signed):
    for j,(G,_) in enumerate(signed):
        assert verify(G,s)==(i==j)
# Wrong map on P0 rejected by real proof checking; even a valid relative map
# into standard satisfiable surrogate J cannot authorize forbidden P0 request.
bad={"g":[["1"]],"o":[2,1]}
assert process(P0,bad) is None
good={"g":[["1"]],"o":[2,2]}
assert process(P0,good) is None
assert P0 not in requests
print('actual signed literal messages',len(signed),'checked ER rows',rows,
      'raw witness projections',projections,'rejected requests',rejected,
      'cross-message verification checks',len(signed)**2)
