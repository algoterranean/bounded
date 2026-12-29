from pathlib import Path
from itertools import product
import closure_p as C
import polynomial as P
import pc_core as G
assert Path('pc_core.py').read_text()==Path('../../C2225_C2232/G2228/check.py').read_text().split('for n in (2,3,4,8,16,32,48):')[0]
A=C.enc((((0,1),),))
cnt=0;mut=0;rawtests=0;maxraw=0;maxcert=0
for n in (2,3,4,8,16):
 m,v,E=G.chain(n,True);r,eq,proof=G.explicit_chain(n,True)
 S=C.pcE(m,v,E,proof.ops);assert S.c is not None and C.verify(A,S.F,S.c)
 assert S.F==C.mark(G.encode(m,v,E).raw())
 maxraw=max(maxraw,len(S.F));maxcert=max(maxcert,len(S.c));cnt+=1
 if n==2:
  for x in range(1<<m):
   for lab in ((x,x),(x,x^1)):
    w=C.mark(G.encode(m,v,E).assignment(G.rawlabels(m,lab)))
    assert not C.Q.val(S.F,w);rawtests+=1
 # Original graph but wrong final source proof, forward reference, and positive graph.
 assert C.pcE(m,v,E,proof.ops[:-1]).c is None;mut+=1
 assert C.pcE(m,v,E,proof.ops+[('mul',(len(proof.ops),0))]).c is None;mut+=1
 _,_,Epos=G.chain(n,False)
 assert C.pcE(m,v,Epos,proof.ops).c is None;mut+=1
 # Original exact raw mismatch
 assert not C.verify(A,C.jF(S.F),S.c);mut+=1
for n in (3,4):
 m,v,E=G.chain(n,False);sts=(n,n-1)
 r,eq,_=G.gauged(m,v,E,[(0,1<<j,0) for j in sts],2,2)
 proof=G.closure(r,eq,2);assert proof.check()
 S=C.pcE(m,v,E,proof.ops,sts);assert S.c and C.verify(A,S.F,S.c);cnt+=1
 # Literal historical G2228 compiler, recreated with exact gates.
 c=G.encode(m,v,E);a,b=sts
 lo=c.gate((a,b),lambda x,y:x^y);hi=c.gate((a,b),lambda x,y:x&y);c.C.extend((((lo,0),),((hi,1),)))
 assert S.F==C.mark(c.raw())
 if n==3:
  for x in range(1<<m):
   w=C.mark(c.assignment(G.rawlabels(m,(x,x))));assert not C.Q.val(S.F,w);rawtests+=1
 assert C.pcE(m,v,E,proof.ops).c is None;mut+=1
 assert C.pcE(m,v,E,proof.ops,(n,n)).c is None;mut+=1
 p=C.frames(C.raw.unmark(S.c))[0][4:];f=C.frames(p)
 bads=[p[:-1],p+b'\1',b''.join(C.Q.frame(x) for x in [f[0],f[1],f[2],P.U(m)+P.U(m-1),f[4]]),b''.join(C.Q.frame(x) for x in [b'',*f[1:]])]
 for bad in bads:assert P.checked_pc(bad,len(S.F)) is None;mut+=1
 maxraw=max(maxraw,len(S.F));maxcert=max(maxcert,len(S.c))
# Mixed absolute/relative case on actual raw, then compound J.
E0=C.Evidence(A,c=C.cert(C.record(C.ANCHOR)))
M=C.caseE(1,[S,E0]);assert C.verify(A,M.F,M.c)
w=C.mark((1,1)+(0,)*(C.width(M.F)-2));assert C.Q.val(M.F,w)
assert C.Q.val(A,C.project(A,M.F,M.c,w))
J=C.jE(M);wJ=C.mark((0,)+C.raw.unmark(w));assert C.verify(A,J.F,J.c) and C.Q.val(J.F,wJ)
assert C.Q.val(A,C.project(A,J.F,J.c,wJ))
print('actual PC negative leaves',cnt,'historical raw checks',rawtests,'mutations',mut,'max raw',maxraw,'max cert',maxcert)
print('mixed PC CASE/J exact raw and certificates',len(M.F),len(M.c),len(J.F),len(J.c),'anchor projections',2)
