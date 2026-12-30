from pathlib import Path
import random
from itertools import product
import closure_n as C
import nonlinear as N
import nonlinear_core as G
assert Path('nonlinear_core.py').read_text()==Path('../../C2217_C2224/G2220/check.py').read_text().split('for m in (3,4,8,12,24,48):')[0]
A=C.enc((((0,1),),))
neg=pos=rawchecks=mut=0;largest=(0,0)
for m in (3,4,8):
 for b in (False,True):
  v,E=G.figure(m,b);U=C.nonlinearE(m,v,E)
  assert U.F==N.raw_network(m,v,E)
  assert (U.c is not None)==b
  if b:
   assert C.verify(A,U.F,U.c)
   p=C.frames(C.raw.unmark(U.c))[0][4:]
   # Exact framing/selector/certificate/descriptor mutation.
   f=C.frames(p);c=bytearray(f[4]);c[-1]^=1
   bads=[p[:-1],p+b'\x01',b''.join(C.Q.frame(x) for x in f[:4]+[bytes(c)]),b''.join(C.Q.frame(x) for x in [b'',*f[1:]]),b''.join(C.Q.frame(x) for x in [f[0],f[1],f[2],f[3][:-1],f[4]])]
   for x in bads:
    assert N.checked_nonlinear(x,len(U.F)) is None;mut+=1
   assert not C.verify(A,C.jF(U.F),U.c);mut+=1
   neg+=1;largest=max(largest,(len(U.F),len(U.c)))
  else:
   assert C.Q.val(U.F,U.w);pos+=1
  if m==3:
   for z in product(range(1<<m),repeat=v):
    w=C.mark(G.encode(m,v,E).assignment(G.rawlabels(m,z)))
    assert C.Q.val(U.F,w)==G.val(E,z);rawchecks+=1
for m in (4,8):
 v,E=G.figure(m,True);E=[E[0]]+E[m-1:]
 U=C.nonlinearE(m,v,E,[1,len(E)-1]);assert C.verify(A,U.F,U.c)
 D,P,eq,ctrl=G.data(m,v,E)
 assert len(G.selector(eq,ctrl))==m-1 and len(G.selector(eq,[ctrl[1],ctrl[-1]]))==2
 neg+=1;largest=max(largest,(len(U.F),len(U.c)))
# Actual mixed relative anchor plus absolute nonlinear negative:
E0=C.Evidence(A,c=C.cert(C.record(C.ANCHOR)))
v,E=G.figure(3,True);U=C.nonlinearE(3,v,E)
M=C.caseE(1,[U,E0]);assert C.verify(A,M.F,M.c)
w=C.mark((1,1)+(0,)*(C.width(M.F)-2));assert C.Q.val(M.F,w)
assert C.Q.val(A,C.project(A,M.F,M.c,w))
J=C.jE(M);wJ=C.mark((0,)+C.raw.unmark(w));assert C.verify(A,J.F,J.c) and C.Q.val(J.F,wJ)
assert C.Q.val(A,C.project(A,J.F,J.c,wJ))
print('nonlinear leaves',neg,'positive',pos,'actual raw checks',rawchecks,'mutation guards',mut,'largest (raw,receipt)',largest)
print('mixed CASE and J raw receipt',len(M.F),len(M.c),len(J.F),len(J.c),'actual anchor projections',2)
