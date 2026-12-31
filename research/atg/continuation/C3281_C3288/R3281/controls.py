"""Small actual native improvement-query CNFs, signed final-state fixture.
Exhaustive tiny checking is not the general model sampler."""
from pathlib import Path
from itertools import product
from random import Random
from functools import lru_cache
import sys
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3217_C3224/D3218'))
from rank_sat import CNF,N
sk=Ed25519PrivateKey.from_private_bytes(bytes(range(32)));pk=sk.public_key();rng=Random(3281)
def switch(j):
    return N.encode_formula([[(0,True)]]+ [[(0,True),(0,False)]]*(j+1))
def payload(h,bits):
    f=[[(0,True)]]
    if (sum(h)+sum(bits))%2:f.append([(0,False)])
    f += [[(0,True),(0,False)]if b else [(0,False),(0,True)]for b in h+bits]
    return N.encode_formula(f)
def score(d,ctx,v):
    return sum(v[:d]) if ctx[0]==0 else 2*sum(v[:d])+v[-2]
def valid(d,ctx,v):
    h=tuple(v[:d]);w=v[d:2*d];b,z=v[-2:]
    if not all(not b0 or N.raw_verify(switch(j),(w[j],))for j,b0 in enumerate(h)):return False
    if ctx[0]==0:return b==0
    return not b or N.raw_verify(payload(ctx[1],h),(z,))
def improve_cnf(d,ctx,old):
    C=CNF(2*d+2);c=2*d;z=c+1
    def NOT(a):return C.XOR(a,C.one)
    def OR(a,b):return C.XOR(C.XOR(a,b),C.AND(a,b))
    for j in range(d):C.clauses.append([(j,False),(d+j,True)])
    dp=[C.one]+[C.zero]*d;par=C.one if sum(ctx[1])%2 else C.zero
    for j in range(d):
        dp=[OR(C.AND(dp[k],NOT(j)),C.AND(dp[k-1],j) if k else C.zero) for k in range(d+1)]
        par=C.XOR(par,j)
    if ctx[0]==0:
        C.clauses.append([(c,False)])
        C.clauses.append([(dp[a],True) for a in range(d+1)if a>old])
    else:
        C.clauses.extend([[(c,False),(par,False)],[(c,False),(z,True)]])
        opts=[C.AND(dp[a],c if b else NOT(c))for a,b in product(range(d+1),(0,1))if 2*a+b>old]
        C.clauses.append([(v,True)for v in opts])
    C.clauses.extend([[(j,True),(j,False)]for j in range(C.next)])
    return C,N.encode_formula(C.clauses)
def sign(raw,nonce):
    msg=len(raw).to_bytes(8,'little')+bytes(raw)+nonce
    s=sk.sign(msg);pk.verify(s,msg);return s
@lru_cache(None)
def row_test(d,c,old):
    C,raw=improve_cnf(d,c,old)
    vals=list(product((0,1),repeat=2*d+2))
    better=tuple(v for v in vals if valid(d,c,v) and score(d,c,v)>old)
    # Small actual gate/Val checks of boundary candidates, all-zero,
    # all-one, and if present first/last/middle genuine improvements.
    samples=[vals[0],vals[-1]]
    if better:samples += [better[0],better[-1],better[len(better)//2]]
    for v in dict.fromkeys(samples):
        assert N.raw_verify(raw,C.eval(v))==(v in better)
    return raw,better,len(set(samples))

def run(d,t):
    D={};zero=(0,)*(2*d+2);Bcap=d+t*(d+1)*(2*d+1)
    T={};hits=checks=abandoned=0
    for rev in range(Bcap+1):
        root=(0,());h=tuple(D.get(root,zero)[:d]);ctx=[root]+[(i,h)for i in range(1,t+1)]
        rawrows=[]
        for i,c in enumerate(ctx):
            old=score(d,c,D.get(c,zero));raw,better,num=row_test(d,c,old)
            nonce=rng.randbytes(256);sig=sign(raw,nonce);T[rev,i]=(raw,nonce,sig)
            checks+=num
            rawrows.append((c,raw,better))
        # prefer latter groups and the smallest strict improvement, creating old contexts
        chosen=next(((c,min(vs,key=lambda v:score(d,c,v))) for c,raw,vs in reversed(rawrows)if vs),None)
        if chosen is None:
            assert all(valid(d,c,D.get(c,zero)) for c in ctx)
            for i,(c,raw,vs) in enumerate(rawrows):
                F,_,_=row_test(d,c,score(d,c,D.get(c,zero)))
                f,R,s=T[rev,i];assert F==raw==f and sign(F,R)==s and not vs
            assert len(D)<=1+t*(d+1)
            abandoned=len(set(D)-set(ctx));return rev,len(T),len(rawrows),abandoned,checks
        c,v=chosen;assert score(d,c,v)>score(d,c,D.get(c,zero));D[c]=v;hits+=1
    raise AssertionError
tot=[0]*5
for d,t in [(2,2),(2,3),(3,2)]:
    z=run(d,t);print("actual profile context",d,t,"updates/signed/final/abandoned/Val checks",z)
    tot=[a+b for a,b in zip(tot,z)]
print("total profile upgrades/signed improvement raws/final reproduced/abandoned contexts/row-check uses",tot,"distinct rows",row_test.cache_info().misses)
