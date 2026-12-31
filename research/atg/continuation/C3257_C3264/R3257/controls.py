"""Actual native Val signed roster fixture, not cryptographic model proof."""
from pathlib import Path
from itertools import product
import sys
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
from outer import N,mark,unmark,val
sys.path.insert(0,str(R/'C3137_C3144/Z3139'))
from st_tensor import parse_raw

def query(level,p,seed):
    b=(level+p+seed)%3!=0
    C=[[(0,True)],[(0,b)]]+[
        [(i,True),(i,False)] for i in range(1,1+(level+p)%3)
    ]
    return mark(N.encode_formula(C))
def sat(F):
    n,_=parse_raw(unmark(F))
    return next((mark(x) for x in product((0,1),repeat=n)if val(F,mark(x))),None)
def nxt(p,b,l):return (2*p+b+l)%3
sk=Ed25519PrivateKey.from_private_bytes(bytes(range(32)));pk=sk.public_key()
signed=pos=checks=edges=0
for L,seed in product((4,8,16,32),range(3)):
    rows={(l,p):query(l,p,seed) for l,p in product(range(L),range(3))}
    pack={}
    for key,F in rows.items():
        w=sat(F)
        if w is not None:
            assert val(F,w);pack[key]=(True,w);pos+=1
        else:
            msg=bytes(F);sig=sk.sign(msg);pk.verify(sig,msg)
            pack[key]=(False,sig);signed+=1
    p=seed%3
    for l in range(L):
        F=rows[l,p];b,w=pack[l,p]
        assert b==(sat(F)is not None)
        if b:assert val(F,w)
        else:pk.verify(w,bytes(F))
        checks+=1;p=nxt(p,b,l);edges+=1
# Oracle-uniform tree lower bound: for each depth d and each omitted node i,
# choose all ancestors' bits leading to i, then flip it. Two total oracles
# agree at every other node yet lead to distinct terminal paths.
def leaf(a,d):
    i=0
    for _ in range(d):i=2*i+1+a[i]
    return i
pairs=0
for d in range(1,11):
    m=(1<<d)-1
    for i in range(m):
        a=[0]*m;j=i
        while j:
            par=(j-1)//2;a[par]=(j-1)%2;j=par
        b=a.copy();b[i]^=1
        assert leaf(a,d)!=leaf(b,d) and sum(x!=y for x,y in zip(a,b))==1
        pairs+=1
print("signed actual DAG roster positive rows",pos,"signed negatives",signed,"actual adaptive reply checks",checks,"edges",edges)
print("binary tree omitted-node distinguishing oracle pairs",pairs,"max depth",10)
