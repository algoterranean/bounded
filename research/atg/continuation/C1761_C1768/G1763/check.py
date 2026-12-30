from random import Random
from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
rng=Random(1763)
# Pinned-style 3-bit literal grammar: clause opener 0, closer 1,
# sign 2/3, one or more unary name 4, literal closer 5.
def bits(tokens):return ''.join(f'{t:03b}' for t in tokens)
T=bits([0,2,4,5,3,4,5,1])
Talt=bits([0,2,4,4,5,3,4,4,5,1])
P0=bits([0,2,4,5,1])
def forbidden(F):return F==P0 or (len(F)>0 and len(F)%len(T)==0 and F==T*(len(F)//len(T)))
def P(B):return T*max(1,(B+len(P0)+1+len(T)-1)//len(T))
def E(raw,B):
    # Syntax/padding fixture, NOT a complete Cook readout compiler.
    s=raw+Talt
    while len(s)<max(B,len(P0)+1): s+=T
    return s
def msg(j,F):return f'{j}|{len(F)}|{F}'.encode()
sk=Ed25519PrivateKey.generate();pk=sk.public_key()
namespace=0;auths=0;mut=0
for B in [0,1,2,8,16,64,128,256,1024]:
    target=P(B);assert forbidden(target) and len(target)>=B+len(P0)+1
    namespace+=1
    for raw in [T,T*3,P0,'']:
        e=E(raw,B)
        assert not forbidden(e) and len(e)>=max(B,len(P0)+1)
        namespace+=1
        for j in [0,1,2,31,255,2**80+1]:
            s=sk.sign(msg(j,e));pk.verify(s,msg(j,e));auths+=1
            try:pk.verify(s,msg(j+1,e));raise AssertionError('grade mutation')
            except InvalidSignature:mut+=1
# Finite simultaneous eligibility truth tables and actual tag-specific tokens.
eligible=0;empty=0
for mask in range(256):
    certs={j for j in range(8) if mask>>j&1}
    if not certs:empty+=1
    for j in certs:
        q=E(T*(mask+1),8)
        assert not forbidden(q)
        s=sk.sign(msg(j,q));pk.verify(s,msg(j,q));eligible+=1
# State (layer,index): ordinary ranked > every base authority.
# Base can never return to ranked and numeric tag is unconstrained.
runs=0;steps=0;switch=0;tag_up=0
for _ in range(6000):
    layer=rng.randrange(2);i=rng.randrange(1,60);tag=rng.randrange(1<<20)
    while i:
        if layer==1 and rng.randrange(4)==0:
            nxt=(0,rng.randrange(1,100))
            switch+=1
        elif rng.randrange(6)==0:break
        else:nxt=(layer,rng.randrange(i))
        assert nxt<(layer,i)
        newtag=rng.randrange(1<<20)
        tag_up+=int(newtag>tag)
        layer,i=nxt;tag=newtag;steps+=1
    runs+=1
print(f'PASS {namespace} forbidden/padding syntax cases; {auths} actual Ed25519 tag authorizations; {mut} signature grade mutation rejects; {eligible} simultaneous eligibility cases; {empty} empty filters')
print(f'PASS {runs} two-layer authority runs; {steps} strict source descents; {switch} graded-to-base switches; {tag_up} increasing arbitrary numeric tags')
