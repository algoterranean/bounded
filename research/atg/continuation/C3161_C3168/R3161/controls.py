from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2];sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
from hidden_witness import code,extract,dm,recover
N=Q.N;E,rows,q=code(N);assert len(E)==q+1+len(rows)*(N.width(q)+22)+1
print('fixed actual native NO witness-search code states',q,'dense bits',len(E),flush=True)
def run(F):
 M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
 H=[Q.snap(M)]
 while M.s<q:
  M.step();H.append(Q.snap(M));assert M.t<30*(len(F)+2)*(2**len(F)+1)
 return M,H
# Each G is actual SAT and width≥1; positive unit with name0 found on
# second trial, negative unit found on first; two-variable clauses exercise
# full native work-tape carry and first actual satisfying assignment.
cs=[ [[(0,False)]], [[(0,True)]], [[(1,True),(0,False)]], [[(0,True)],[(1,True)]] ]
for C in cs:
 F=tuple(N.encode_formula(C));n=1+max(i for c in C for i,_ in c)
 M,H=run(F);assert M.s==q+1
 # Actual assignment tape may have len(F) bits; first n is original width.
 w=tuple(M.tapes[0][i]-1 for i in range(1,n+1));assert N.raw_verify(F,w)
 d=20;z=Q.build(E,F,H,d,None)
 assert Q.check_q(E,Q.mark(F),Q.mark([1]*d),Q.mark(()),z,(q,rows))
 w2=extract(Q,z,n);assert w2==w and N.raw_verify(F,w2)
 assert not Q.check_q(E,Q.mark(F),Q.mark([1]*d),Q.mark(w2),z,(q,rows))
 print('actual passing NO then failed essential repeat raw',len(F),'elapsed',M.t,'witness width',n,'trace bits',len(z.trace),flush=True)
# no actual malformed proof path treated as genuine witness
for m in range(1,1000):
 assert recover(dm(m))==m and recover(dm(m)+1) is None
print('exact parameter recovery controls',1998,'actual Q checks',2*len(cs))
