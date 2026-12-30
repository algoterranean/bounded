"""Actual raw padding and finite variable-depth authenticated-trie cost controls."""
from pathlib import Path
from itertools import product
from random import Random
from hashlib import sha256
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1139_corrected_bound_bridge'))
from native_wrapper1130 import encode_formula,raw_verify
r=Random(1726)
tau=encode_formula([[(0,0),(0,1)]])
assert len(tau)==24
controls=pads=0
for _ in range(400):
    v=r.randrange(0,6)
    if v:
        f=[[(v-1,0),(v-1,1)]]
        f += [[(r.randrange(v),r.randrange(2)) for _ in range(r.randrange(0,4))] for __ in range(r.randrange(0,5))]
    else:f=[]
    F=encode_formula(f)
    n=r.randrange(0,500)
    k=max(0,(n-(len(F)+1)+23)//24)
    G=F+tau*k
    assert len(G)+1>=n and len(G)+1<=max(n,len(F)+1)+24
    vg=max(v,1) if k else v
    for w in product((0,1),repeat=vg):
        assert raw_verify(G,w)==raw_verify(F,w[:v]);controls+=1
    pads+=1
def H(b,l,r):
    return sha256(bytes([b])+l+r).digest()
def trie(depth):
    T={}
    for d in range(depth,-1,-1):
        for u in product((0,1),repeat=d):
            label=r.randrange(2)
            l=T[u+(0,)][3] if d<depth else bytes(32)
            rr=T[u+(1,)][3] if d<depth else bytes(32)
            T[u]=(label,l,rr,H(label,l,rr))
    return T
def path(T,u):
    b,l,rr,_=T[u];up=[]
    for j in range(len(u)-1,-1,-1):
        prev=u[:j];lab,l0,r0,_=T[prev]
        up.append((lab,r0 if u[j]==0 else l0))
    return b,l,rr,up
def verify(root,u,p):
    b,l,rr,up=p
    if len(up)!=len(u):return False
    v=H(b,l,rr)
    for bit,(lab,sibling) in zip(reversed(u),up):
        v=H(lab,v,sibling) if bit==0 else H(lab,sibling,v)
    return v==root
trials=bad=total=0
for depth in range(1,9):
    T=trie(depth)
    for u in T:
        p=path(T,u);assert verify(T[()][3],u,p);trials+=1
        size=65+33*len(u);assert size<=65+33*depth;total+=size
        b,l,rr,up=p
        assert not verify(T[()][3],u,(1-b,l,rr,up));bad+=1
print('actual raw padding cases',pads,'raw witness equivalences',controls,
      'variable-depth trie path checks',trials,'flipped label rejections',bad,'explicit proof bytes',total)
