from interp import *
from random import Random
I=Fixed();P=Packed(I)
print('literal fixed table states/rows/serialized bits/SHA',I.q,len(P.dst),P.bits,P.digest,flush=True)
# Actual native precompiled table lookup vs direct source run, on literal source
# transition tables that read/move/write, halt in either sign, or time out.
rng=Random(3326);tot=[0]*5;mx=0
fs=[(),N.encode_formula([[]]),N.encode_formula([[(0,1)]]),N.encode_formula([[(0,0),(1,1)],[(1,0),(0,1)]]),tuple(rng.randrange(2)for _ in range(17))]
programs=[N.constant_output([],True),N.constant_output([0],True),N.constant_output([1],True),N.constant_output([0,1],True),N.constant_output([1,0],True),N.constant_output([1,1],False)]
for q in (1,2,3,5):
 for j in range(4):
    rs=[N.Row(rng.randrange(q+2),tuple(rng.randrange(3)for _ in range(6)))for _ in range(q*36)]
    programs.append(N.serialize(rs,q,2))
# Deterministic nonterminal cycles and a moving program which reads its own
# written symbol on a later step, covering state-block lookup thoroughly.
programs.append(N.serialize([N.Row(0,(1,2,2,2,0,0))]*36,1,2))
rs=[]
for st,a,w in itertools.product(range(4),range(4),itertools.product(range(3),repeat=2)):
    if st==0:r=N.Row(1,(1,2,2,2,2,0))
    elif st==1:r=N.Row(2,(2,1,0,0,0,0))
    elif st==2:r=N.Row(3 if w==(1,2)else 5,(w[0],w[1],1,1,1,2))
    else:r=N.Row(4,(w[0],w[1],1,1,1,1))
    rs.append(r)
programs.append(N.serialize(rs,4,2))
for E in programs:
    q,rs=N.parse(E,2)
    for F in fs:
        for cap in (0,1,2,4,7):
            S=N.Machine(F,2,q,lambda s,a,w:rs[N.scan_index(s,a,w)]);S.run(cap)
            expected=S.s==q and N.raw_verify(F,tuple(S.out))
            yes,t,M=stage(E,F,cap,P);assert yes==expected,(q,F,cap,S.s,S.out,yes)
            assert M.head[:2]==S.head
            assert [{k:v for k,v in A.items()if v}for A in M.tapes[:2]]==[{k:v for k,v in A.items()if v}for A in S.tapes]
            assert sum(M.tapes[4].get(i,0)==0 for i in range(1,cap+1))==S.t
            if S.s!=q:assert M.h==S.h
            tot[0]+=1;tot[1]+=int(yes);tot[2]+=S.t;tot[3]+=int(S.s<q);tot[4]+=int(S.s==q and not expected);mx=max(mx,t)
print('physical target stage vs direct literal sources tests/YES/sim steps/timeout/wrong witness/max physical elapsed',tot,mx,flush=True)
# actual parser/loader malformed candidate rejection, independent of F.
for E in [(),(1,),programs[0][:-1],(0,)+programs[0][1:]]:
    assert stage(E,fs[2],3,P)[0] is False
print('malformed literal source code loader rejects',4,flush=True)
