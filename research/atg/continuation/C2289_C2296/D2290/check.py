from binwrap import *
from itertools import product
# Actual source execution at exact literal horizon and early terminal.
def raw(cs):return tuple(N.encode_formula(tuple(cs)))
F=raw((((0,1),),((1,0),)))
E=N.constant_output((1,0))
checks=bits=0
for B,target in ((1,False),(2,True),(3,True),(16,True),(2**20,True)):
    W,E5,z,u,ep,steps,r=run(E,B,F)
    assert r.yes==target and steps==min(2,B)
    assert Q.qcheck(E5,u,Q.mark(F),Q.mark((1,0)),z,ep)==target
    if B==2**20:assert r.t<500 and r.t<B
    if target:assert r.assignment==Q.mark((1,0))
    checks+=1;bits+=len(z)
    print('native binary fuel',B,'bits',W.L,'source steps',steps,'physical elapsed',r.t,'YES',r.yes)
# Actual never-halting source times out precisely after B source steps.
EL=N.serialize([N.Row(0,(0,0,1,1,1,0))]*36,1,2)
for B in (1,2,5,8):
    W,E5,z,u,ep,steps,r=run(EL,B,())
    assert steps==B and not r.yes
    checks+=1;bits+=len(z)
# Source gives wrong output: actual archived verifier rejects.
W,E5,z,u,ep,steps,r=run(N.constant_output((0,0)),4,F)
assert not r.yes and steps==2
checks+=1;bits+=len(z)
print('actual binary wrapper local fixtures',checks,'Q bits',bits)
# Actual validating source trie from deterministic rank-certified
# row-tree repairs rather than brute-force truth table.
sys.path.insert(0,str(ROOT/'C2281_C2288/D2282'))
from hit import tapes
sys.path.insert(0,str(ROOT/'C2273_C2280/D2274'))
from localslice import repair,balanced,makeRaw
F0=makeRaw(1,[((0,1),)]);F1=makeRaw(1,[((0,0),)]);F2=makeRaw(1,[((0,1),),((0,0),)])
keys=[F0,F1,F2];Wds={}
for Fk in keys:
    v,st=repair(Fk,(0,),0,0,(0,),0,balanced([(0,)]),tapes(1,1),2,0)
    Wds[Fk]=v
assert Wds[F0] is not None and Wds[F1] is not None and Wds[F2] is None
E=source_trie({tuple(Q.unmark(F)):(None if v is None else tuple(Q.unmark(v))) for F,v in Wds.items()})
B=2**14;W=BinaryWrapper(E,B);tab=W.table();E5=bytes(N.serialize(tab,W.q,5));ep=(W.q,tab);u=Q.mark((1,)*W.degree())
# Code-dependent initial key and actual full-history-dependent later
# selection, including duplicate returned with newly valid challenge.
first=(F0,F1)[sum(E5)%2];other=F1 if first==F0 else F0
seen={};seq=[];bits=0
for j in range(4):
    if j==0:k=first;challenge=b''
    elif j==1:
        assert Q.fields(seq[-1][1])[1]==b'\x01'
        k=other;challenge=b''
    elif j==2:
        assert Q.decode(E5,seq[-1][0],u,seq[-1][1],ep).yes
        k=F2;challenge=Q.mark((1,))
    else:
        assert Q.fields(seq[-1][1])[1]==b'\x00'
        k=seq[0][0];challenge=Wds[k]
    if k not in seen:
        M=N.Machine(Q.unmark(k),5,W.q,lambda z,a,w:tab[N.scan_index(z,a,w)])
        h=[P.snap(M)]
        while M.s<W.q:M.step();h.append(P.snap(M))
        rec=P.build(E5,Q.unmark(k),h,W.degree(),())
        if rec.yes:
            rec.assignment=extract_out(rec);assert rec.assignment==Wds[k]
        z=bytes(Q.packet(rec));seen[k]=z;bits+=len(z)
        assert rec.t<B
    z=seen[k];assert Q.qcheck(E5,u,k,challenge,z,ep);seq.append((k,z))
assert seq[0]==seq[-1]
print('actual rank-repaired binary-fuel validating source, code/history-dependent fixture',len(seen),'records',len(seq),'passes',bits,'Q bits')
