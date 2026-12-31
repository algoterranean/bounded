"""Actual separate tentative decision-sign stage from A3326 table.
Host YES means completed source sign, never formula accepted. The
completion bit on its physical output lane is the actual source sign."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3321_C3328/A3326'))
import interp as I
N=I.N
class DecisionFixed(I.Fixed):
    def row(self,z,a,w):
        st=self.states[z]
        # final action of a selected literal source row: intercept
        # source terminal tag only after valid bit-pair decode.
        if st[0]=='low' and w[3] in (0,1):
            token=2*st[1]+w[3];ct=st[2]
            if token<=2 and ct[0]=='act' and ct[2]==5 and ct[1] in (1,2):
                d,act=I.symbolic(st,a,w)
                A=list(act);A[2]=int(ct[1]==1);A[8]=1
                return N.Row(self.q,tuple(A))
        return super().row(z,a,w)
def run(E,F,cap,ik):
    code=I.expanded(E)
    if code is None:return None,0
    M=N.Machine(F,5,ik.q,ik.row)
    M.tapes[2][0]=2;M.head[2]=1
    M.tapes[3]=dict(enumerate(code))
    M.tapes[4]={0:2,**{j:1 for j in range(1,cap+1)},cap+1:2};M.head[4]=cap+1
    limit=(cap+1)*(4*len(code)+4*cap+100)+100
    M.run(limit);assert M.s>=M.q
    return (bool(M.tapes[2].get(M.head[2],0)) if M.s==M.q else None),M.t
if __name__=='__main__':
    Ik=I.Packed(DecisionFixed())
    tests=complete=0
    for sign in (False,True):
        for q in (1,2):
            rs=[N.Row((s+1 if s+1<q else q+(not sign)),(1,2,1,2,0,2))for s,a,w,v in product(range(q),range(4),range(3),range(3))]
            E=N.serialize(rs,q,2)
            for F in ((),N.encode_formula([[]])):
                for cap in (0,1,2,3):
                    d,t=run(E,F,cap,Ik)
                    assert d==(sign if cap>=q else None)
                    tests+=1;complete+=d is not None
    # Actual source may incorrectly YES on contradictory raw; explicitly
    # tentative and cannot be accepted by the universal solver.
    assert not N.raw_verify(N.encode_formula([[]]),())
    print('actual decision-stage materialized rows',len(Ik.dst),'bits',Ik.bits,'SHA',Ik.digest,flush=True)
    print('tentative decision-sign stage actual checks',tests,'completed',complete,'timeout',tests-complete,'no global Val inference',1,flush=True)
