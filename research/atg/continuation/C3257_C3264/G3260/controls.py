from lift3260 import *
from random import Random
rng=Random(3260)
J=[(0,1),(1,2),(2,3),(0,3),(0,2)]
x=(0,1,1,0);truth=tuple(x[i]^x[j]for i,j in J)
# Test both genuinely matched cores and false cores for strict one-way lift.
proofs=records=pb=rb=vals=0;strict=0;native=0
for B in (1,2,3):
 for flip in (0,1):
    b=tuple(v^(flip and i==0)for i,v in enumerate(truth))
    C,a=coord_core(x,J,b,tuple(range(B)));F,G=target(C,len(a))
    C0=raw(C);F0=raw(F);R,z,r=miter(C,len(a),F,G)
    proofs+=1;records+=r;pb+=len(z);rb+=len(R)
    for t in product((0,1),repeat=len(a)):
        cv=N.raw_verify(C0,t);fv=N.raw_verify(F0,H(t));assert not cv or fv;vals+=1
    E,ep=carrier(x,b)
    _,ok=real_reply(E,ep,len(x),F0,H(a));native+=1
    assert ok==N.raw_verify(F0,H(a))
    if flip:
        # Core UNSAT: fixed x and flipped expected XOR bit.
        assert not any(N.raw_verify(C0,t)for t in product((0,1),repeat=len(a)))
        # Target still SAT: selector=0, z=1, unconditional gates satisfied.
        u=(0,1,0)+(0,)*(len(a)-3);alt=u+(0,1,0)
        assert N.raw_verify(F0,alt)
        _,ok=real_reply(E,ep,1,F0,alt);assert ok;native+=1;strict+=1
print('actual one-way ER miters',proofs,'proof records',records,'raw bits',rb,'proof bits',pb,'Val implications',vals,'strict non-equivalence cases',strict,'native Q',native,flush=True)
# Adaptive use: select true-coordinate block based on actual full prefix.
b=truth;E,ep=carrier(x,b);prefix=[];idxs=[]
for j in range(4):
 i=(sum(map(len,prefix))+sum(x)+j)%len(J);idx=(i,(i+1)%len(J))
 C,a=coord_core(x,J,b,idx);F,G=target(C,len(a))
 T,pr,r=miter(C,len(a),F,G);proofs+=1
 z,ok=real_reply(E,ep,len(x),raw(F),H(a));assert ok
 prefix.append(z);idxs.append(idx);native+=1
print('actual adaptive one-way lift paths',idxs,'genuine passing prefix records',len(prefix),'additional checked ER proofs',4,flush=True)
