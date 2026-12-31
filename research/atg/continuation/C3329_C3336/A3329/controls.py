from loader import *
from random import Random
L=Loop();P=I.Packed(L)
print('fixed blank-init positive enumeration table states/rows/bits/SHA',L.q,len(P.dst),P.bits,P.digest,flush=True)
F=N.encode_formula([[(0,1)]])
M=N.Machine(F,5,L.q,P.row)
s=e=1;launches=[];path=[]
while len(launches)<136: # stages1..16, inclusive
    assert M.s<L.q
    st=L.states[M.s]
    if st==('run',I.START) and (not path or path[-1]!='continuing'):
        # START may also occur within candidate after simulated step; distinguish
        # fresh loader by previous symbolic control clear1back.
        pass
    if st==('run',I.START) and path and path[-1]==('clear1back','candidate'):
        code=tuple(map(int,bin(e)[3:]))
        expected4=[2]+[0]*e+[1]*(s-e)+[2]+[1]*s+[2,0]
        assert [M.tapes[4].get(j,0)for j in range(len(expected4))]==expected4
        assert [M.tapes[3].get(j,0)for j in range(len(code)+2)]==[2,*code,2]
        assert M.head==[0,0,1,0,2*s+2]and M.h==0
        assert all(not any(M.tapes[t].values())for t in (0,1))
        assert {i:b for i,b in M.tapes[2].items()if b}=={0:2}
        launches.append((s,e,M.t));e+=1
        if e>s:s+=1;e=1
    path=[st];M.step()
    assert M.t<20_000_000
print('blank initialized numeric launches',len(launches),'through stage/code',launches[-1][:2],'elapsed',launches[-1][2],'reset layout and exact payload checks',len(launches),flush=True)

def preset(payload,cap,F,maxsteps=200000):
    """Test integrated stage entry on an arbitrary expanded word with
    finite sentinel, plus actual return to next candidate when rejected."""
    M=N.Machine(F,5,L.q,P.row);M.s=L.ids[('run',I.START)]
    M.tapes[2]={0:2};M.head[2]=1
    M.tapes[3]={j:b for j,b in enumerate([2,*payload,2])}
    M.tapes[4]={j:b for j,b in enumerate([2,0,*([1]*(cap-1)),2,*([1]*cap),2,0])};M.head[4]=2*cap+2
    prev=None
    while M.t<maxsteps and M.s<L.q:
        z=L.states[M.s]
        if z==('run',I.START)and prev==('clear1back','candidate'):
            return False,M.t,M # actual rejected candidate and reset next launch
        prev=z;M.step()
    assert M.s==L.q,(M.t,L.states[M.s])
    return True,M.t,M
def tokens(ts):return [b for x in ts for b in (x//2,x%2)]
# Truncated code, bad token, invalid unary target, nonterminal looping row
# ending at right sentinel, genuine source output correct/incorrect.
cases=[
([],2,False),
([1],2,False),
([1,1],2,False),
(tokens([0,1,1,2,0,0,1,1,1,0]),3,False), # dest2 no table blocks
(tokens([0,2,0,0,1,1,1,0]),3,False), # exact last physical row, loop to timeout
(tokens([1,2,0,0,1,1,1,2]),2,True), # incomplete table but actual valid witness
(tokens([1,2,0,0,1,1,1,1]),2,False),# output0 rejected
(tokens([2,2,0,0,1,1,1,2]),2,False)] # candidate NO cannot end global search
for payload,cap,ok in cases:
    yes,t,_=preset(payload,cap,F);assert yes==ok,(payload,cap,yes,t)
print('arbitrary expanded payload stage positive validation/timeout/reset',len(cases),'YES',sum(x[2]for x in cases),flush=True)
# Actual valid historical code via source expansion, integrated fixed row.
for v in (0,1):
    E=N.constant_output([v]);payload=I.expanded(E)[1:]
    yes,t,_=preset(payload,2,F);assert yes==bool(v)
print('actual historical full code expansion/physical stage',2,'YES',1,flush=True)
