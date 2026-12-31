from full import *
L=Full();P=I.Packed(L)
print('actual integrated O fixed states/rows/bits/SHA',L.q,len(P.dst),P.bits,P.digest,flush=True)
fs=[(),(0,),(1,),N.encode_formula([[(0,1)]]),N.encode_formula([[(0,0)]]),N.encode_formula([[(0,0),(0,1)]]),N.encode_formula([[(0,0)],[(1,1)]])]
for F in fs:
    M=N.Machine(F,5,L.q,P.row);stages=0;s=1;e=1;launches=0;prev=None;trace=[]
    while M.s<L.q:
        z=L.states[M.s]
        if z==('fb',B.START):
            assert M.h==0 and M.head==[0,0,0,0,s+1]
            assert all(not any(M.tapes[t].values())for t in range(4))
            assert [M.tapes[4].get(j,0)for j in range(s+2)]==[2]+[1]*s+[2]
            stages+=1;e=1
        if z==('run',I.START)and prev==('clear1back','candidate'):
            code=tuple(map(int,bin(e)[3:]))
            assert [M.tapes[3].get(j,0)for j in range(len(code)+2)]==[2,*code,2]
            assert [M.tapes[4].get(j,0)for j in range(2*s+4)]==[2]+[0]*e+[1]*(s-e)+[2]+[1]*s+[2,0]
            assert M.head==[0,0,1,0,2*s+2] and M.h==0
            launches+=1;e+=1
        if z==('f_before',)and prev==('clear1back','grow'):s+=1
        prev=z;M.step()
        assert M.t<3_000_000
    # Native truth independent direct raw validator for tiny positives/negatives.
    oracle=any(N.raw_verify(F,x)for n in range(min(len(F),3)+1)for x in itertools.product((0,1),repeat=n))
    assert (M.s==L.q)==oracle
    print('integrated raw length/sign/stages/candidate launches/elapsed',len(F),M.s==L.q,stages,launches,M.t,flush=True)
# Actual legal negative empty clause: bounded prefix only; full negative
# run is intentionally excluded from completed controls.
F=N.encode_formula([[]]);M=N.Machine(F,5,L.q,P.row);M.run(250_000)
assert M.s!=L.q
print('integrated genuine legal negative prefix steps/sign',M.t,'NO'if M.s==L.q+1 else 'still live',flush=True)
