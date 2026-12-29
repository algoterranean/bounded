"""Actual raw Tseitin dual mask and Ed25519 token normalization fixture.
Signature check circuit is external here, not a full Cook signature compiler.
"""
from pathlib import Path
import importlib.util,sys,itertools,hashlib
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
P=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
s=importlib.util.spec_from_file_location("d1825pinned",P)
A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
def mask_eval(t,gates,mask):
    vals=list(mask)
    for op,i,j in gates:vals.append((vals[i] and vals[j]) if op=="and" else (vals[i] or vals[j]))
    return tuple(map(int,vals))
def tseitin(t,gates):
    C=[]
    for z,(op,i,j) in enumerate(gates,t):
        if op=="and":C.extend((((z,0),(i,1)),((z,0),(j,1)),((z,1),(i,0),(j,0))))
        else:C.extend((((z,1),(i,0)),((z,1),(j,0)),((z,0),(i,1),(j,1))))
    C.append(((t+len(gates)-1,1),));return A.encode(tuple(C))
def fold(op,ids,gates,t):
    r=ids[0]
    for x in ids[1:]:gates.append((op,r,x));r=t+len(gates)-1
    return r
def rows_dual(t,rows):
    gates=[];terms=[fold("or",list(r),gates,t) for r in rows];fold("and",terms,gates,t);return gates
def greedy(t,gates,active):
    m=list(active);assert mask_eval(t,gates,m)[-1]
    for i in range(t):
        if m[i]:
            m[i]=0
            if not mask_eval(t,gates,m)[-1]:m[i]=1
    assert all(not mask_eval(t,gates,m[:i]+[0]+m[i+1:])[-1] for i in range(t) if m[i])
    return tuple(m)
key=Ed25519PrivateKey.from_private_bytes(bytes(range(32)));pk=key.public_key()
def atom(i):return A.encode((((i,1),),))
def frame(G,r):return len(G).to_bytes(8,"big")+bytes(G)+r
def tokens(t):
    a=[]
    for i in range(t):
        G=atom(i);r=hashlib.sha256(bytes(G)).digest();sig=key.sign(frame(G,r));a.append((G,r,sig))
    return a
def build(t,gates,m,bank):
    w=A.mark(mask_eval(t,gates,m));return (w,tuple(bank[i] for i in range(t) if m[i]))
def valid(F,t,gates,rec,bank):
    w,ts=rec
    if not A.verify(F,w):return False
    m=A.unmark(w)[:t];indices=[i for i in range(t) if m[i]]
    if len(ts)!=len(indices):return False
    try:
        for i,(G,r,s) in zip(indices,ts):
            if G!=bank[i][0]:return False
            pk.verify(s,frame(G,r))
    except Exception:return False
    return True
def normalize(F,t,gates,rec,bank,active):
    assert valid(F,t,gates,rec,bank)
    m=A.unmark(rec[0])[:t];indices=[i for i in range(t) if m[i]]
    for i,(G,r,s) in zip(indices,rec[1]):
        assert active[i] and (G,r)==bank[i][:2] # exact active message, no resurrection
    # Can choose complete active set, but never access inactive memo tokens.
    z=greedy(t,gates,active)
    out=build(t,gates,z,bank);assert valid(F,t,gates,out,bank)
    return out
checks=profiles=0
for rows in (((0,1,2,3,4,5),),((0,1,2),(2,3,4),(1,4,5))):
    t=6;gates=rows_dual(t,rows);F=tseitin(t,gates);bank=tokens(t);outcomes=set()
    for active in itertools.product((0,1),repeat=t):
        if not mask_eval(t,gates,active)[-1]:continue
        expected=None
        for m in itertools.product((0,1),repeat=t):
            if any(x and not y for x,y in zip(m,active)) or not mask_eval(t,gates,m)[-1]:continue
            rec=build(t,gates,m,bank);new=normalize(F,t,gates,rec,bank,active)
            if expected is None:expected=new
            assert new==expected;checks+=1
        z=A.unmark(expected[0])[:t]
        assert sum(z)<=len(rows)
        outcomes.add(z)
    profiles+=len(outcomes)
    assert len(outcomes)<=sum(__import__("math").comb(t,i) for i in range(len(rows)+1))
# Exponential minterm family with one per pair.
m=8;t=2*m;g=rows_dual(t,tuple((2*i,2*i+1) for i in range(m)))
count=0
for choices in itertools.product((0,1),repeat=m):
    active=tuple(int(j%2==choices[j//2]) for j in range(t))
    assert greedy(t,g,active)==active;count+=1
assert count==2**m
print(dict(actual_mask_and_signature_normalizations=checks,canonical_profiles=profiles,
           exponential_pair_family_minterms=count,full_signature_Cook_compiler=False))
