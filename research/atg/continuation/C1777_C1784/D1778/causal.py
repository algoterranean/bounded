"""Finite causal rollback with actual raw CNF/Ed25519 signatures; fixture only."""
from pathlib import Path
import importlib.util,sys,itertools,hashlib
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives import serialization
P=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
s=importlib.util.spec_from_file_location("d1778pinned",P)
A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
def raw(c):return A.encode(c)
pos=raw((((0,1),),));neg=raw(((),));zero=raw((((0,0),),));two=raw((((0,1),),((1,0),)))
P0=Ed25519PrivateKey.from_private_bytes(bytes(range(32)));pk=P0.public_key()
def msg(F,r):return len(F).to_bytes(8,"big")+bytes(F)+len(r).to_bytes(8,"big")+r
issued={};counter=0
def issue(F):
    global counter
    counter+=1;r=hashlib.sha256(counter.to_bytes(8,"big")).digest()
    sig=P0.sign(msg(F,r));pk.verify(sig,msg(F,r))
    issued[(F,r)]=sig
    return (F,0,r,sig)
def actualw(F):
    # Tiny test fixture terms, not general oracle: recognize named positive keys.
    return A.mark((1,)) if F==pos else A.mark((0,)) if F==zero else A.mark((1,0)) if F==two else None
def key(i,prefix):
    if i==0:return pos
    if i==1:return zero if prefix[0][1]==0 else neg
    # Third key can drift with slot1, and is independently positive.
    return two if prefix[1][1]==0 else pos
def fill(S):
    while len(S)<3:S.append(issue(key(len(S),S)))
S=[];fill(S);events=[];discard=0;drifts=0
while True:
    old=tuple(x[1] for x in S)
    candidates=[]
    for i,x in enumerate(S):
        if x[1]:continue
        # This source test may read all later signatures (here no leak).
        w=actualw(x[0])
        if w is not None and A.verify(x[0],w):candidates.append((i,w))
    if not candidates:break
    i,w=max(candidates,key=lambda x:x[0])
    before=S[:];discard+=len(S)-i
    S=S[:i]+[(S[i][0],1,w,b"")]
    fill(S);new=tuple(x[1] for x in S)
    assert old<new;events.append((old,new))
    drifts+=sum(a[0]!=b[0] for a,b in zip(before,S))
for i,x in enumerate(S):
    assert x[0]==key(i,S[:i])
    if x[1]:assert A.verify(x[0],x[2])
    else:pk.verify(x[3],msg(x[0],x[2]));assert actualw(x[0]) is None
# Exact counting illustration: a 10-bit erased nonce can only be recovered
# from a promoted earlier witness in four possible values, irrespective of width.
n=10;choices=4
recover=sum(1 for r in range(2**n) if r==(r%choices))
assert recover==choices
print(dict(fresh_actual_signature_issues=counter,causal_rollbacks=len(events),discarded_slots=discard,
           raw_key_drifts=drifts,final_status=tuple(x[1] for x in S),exact_count=(recover,2**n),
           cryptographic_security_test=False))
