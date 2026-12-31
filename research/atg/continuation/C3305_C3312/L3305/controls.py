"""Literal reserved action table, actual native packed receipt, physical clock."""
from pathlib import Path
from itertools import product
import sys,importlib.util
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
old=R/'C3297_C3304/L3301/controls.py'
spec=importlib.util.spec_from_file_location('old3301',old)
L=importlib.util.module_from_spec(spec);spec.loader.exec_module(L)
N=Q.N
def row(s,a,w):
    d,im,wr,mv=L.act(s,a,w[0])
    return N.Row(d%(L.Q+2),(wr%3,*w[1:],im%3,mv%3,1,1,1,1))
E=N.serialize([row(s,a,w)for s in range(L.Q)for a in range(4)for w in product(range(3),repeat=5)],L.Q,5)
parsed=N.parse(E,5);assert parsed is not None
q,table=parsed
assert q==66
F=(0,0,0,0,0,1)
M=N.Machine(F,5,q,lambda s,a,w:table[N.scan_index(s,a,w)])
rows=[Q.snap(M)]
while M.s<q:
    M.step();rows.append(Q.snap(M))
assert M.s==q+1 and M.t==1095
W=Q.pack(E,F,rows);n=len(F);t=M.t
assert len(W)==(q+2)*7+(t+1)*(q+2+n+2+15*(t+1))+1
assert len(W)>=t and Q.check_trace(E,Q.mark(F),t,W,False,parsed)
assert not Q.check_trace(E,Q.mark(F),t-1,W,False,parsed)
# Pure record clock has T=n+2 ^ d; pay actual first record and exact cap.
d=1
while (n+2)**d<t:d+=1
clock=Q.pack_clock(n,t,d)
assert Q.check_clock(n,t,d,clock)
print('actual reserved native code bits',len(E),'negative receipt bits',len(W),'elapsed',t,'degree',d,'wrong claimed elapsed reject',1)
