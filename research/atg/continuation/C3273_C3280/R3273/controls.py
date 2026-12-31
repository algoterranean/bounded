"""Actual signed adaptive dictionary fixture. Tiny exhaustive Val labels only;
the test is not a proof of OWF or the statistical type."""
from pathlib import Path
from itertools import product
from random import Random
import sys
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
from outer import N,mark,unmark,val
sys.path.insert(0,str(R/'C3137_C3144/Z3139'))
from st_tensor import parse_raw
sk=Ed25519PrivateKey.from_private_bytes(bytes(range(32)));pk=sk.public_key()
rng=Random(3273)
def raw(C):return tuple(mark(N.encode_formula(C)))
def sat(F):
    v,_=parse_raw(unmark(F))
    return next((tuple(mark(a)) for a in product((0,1),repeat=v) if val(F,mark(a))),None)
def sign(F,R):
    msg=len(F).to_bytes(8,'little')+bytes(F)+R
    s=sk.sign(msg);pk.verify(s,msg);return s

def prefix_query(target,h,i):
    # Fixed unique-SAT formula and actual prefix+next bit 1.
    return raw([[(j,b)]for j,b in enumerate(target)]+[[(j,b)]for j,b in enumerate(h)]+[[(i,1)]])
def switch_query(d,h,i):
    # d stable switches; all payloads positive but keyed by current switched mask.
    if i<d:return raw([[(i,True)]])
    if i==d:return raw([[(j,b)]for j,b in enumerate(h)]+[[(d,True)]])
    return raw([[]]+[[(j,b)]for j,b in enumerate(h[:d])])

def run(query,r,B,mode):
    # Explicit metadata cap in actual bits for tiny fixtures. Controller never
    # sees nonce/signature. Fixed path labels (revision,position).
    H=8*(B+1)*(r+3)**3 # nonce bytes, conservative predeclared
    old={};D={};all_raw=set();all_tokens={};counts=[0,0,0,0]
    for rev in range(B+1):
        h=[];path=[];survive=[]
        for i in range(r):
            F=query(tuple(h),i);all_raw.add(F);path.append(F)
            b=F in D;h.append(int(b))
            if b:assert val(F,D[F])
            else:
                R=rng.randbytes(H);s=sign(F,R);all_tokens[(rev,i)]=(F,R,s)
                survive.append((rev,i));counts[1]+=1
        # Toy candidate plan with complete tiny assignment search.
        # Prefer deepest actual positive NO, to maximize revision/abandonment.
        add=next(((F,sat(F))for F,b in reversed(list(zip(path,h)))if not b and sat(F)is not None),None)
        if add is None:
            # These exact tentative bytes are final, no resampling.
            meta=sum(len(f)+len(w) for f,w in D.items())+r+len(survive)*((B+1).bit_length()+r.bit_length())
            assert meta+1<8*H
            counts[0]=rev;counts[2]=len(survive)
            hh=[]
            for i in range(r):
                F=query(tuple(hh),i);hh.append(int(F in D))
                assert F==path[i] and hh[-1]==h[i]
                if not hh[-1]:
                    f,R,s=all_tokens[(rev,i)];assert f==F and sign(F,R)==s
                    assert sat(F)is None
            abandoned=set(D)-set(path);counts[3]=len(abandoned)
            assert len(D)<=B and len(survive)<=r
            assert all(a[0] <= B for a in all_tokens)
            print(mode,"positive additions",counts[0],"tentative signed",counts[1],"retained negative",counts[2],"abandoned positives",counts[3],"distinct raws visited",len(all_raw))
            return counts
        F,w=add;assert F not in D and val(F,w);D[F]=w
        assert len(D)==rev+1
    raise AssertionError("positive budget violated")
tot=[0,0,0,0]
for n in (3,5,7):
    target=tuple(int(j%2==0)for j in range(n))
    c=run(lambda h,i:prefix_query(target,h,i),n,n,"unique-prefix")
    tot=[a+b for a,b in zip(tot,c)]
for n in (2,3,5):
    c=run(lambda h,i:switch_query(n,h,i),n+2,2*n+1,"switch-payload")
    assert c[3]>=1
    tot=[a+b for a,b in zip(tot,c)]
print("actual positive additions, signed tentative records, final negative receipts reproduced, retained abandoned positives",tot)
