from pathlib import Path
from itertools import product
import closure_s as C
import symbolic as S
import symbolic_core as G
src=Path('../../C2241_C2248/G2244/check.py').read_text()
assert Path('symbolic_core.py').read_text()==src.split('rng=random.Random(2244)')[0]+'def moving'+src.split('def moving',1)[1].split('for n in (3,4,6,8,12)')[0]+'def encode'+src.split('def encode',1)[1].split('E,parsed=yes()')[0]
A=C.enc((((0,1),),))
h,m,Ps,ns,U,coords,pairs=G.moving(3);inds=tuple(range(len(Ps)))
E=C.symbolicE(h,m,Ps,ns,inds,U,coords);assert E.c and C.verify(A,E.F,E.c)
assert E.F==C.mark(G.encode(h,m,Ps,ns,True,False)[0].raw())
p=C.frames(C.raw.unmark(E.c))[0][4:];f=C.frames(p)
d=S.checked_symbolic(p,len(E.F),True)
assert d[1:]==(h,m,Ps,ns,inds,U,coords)
# Same exact current raw, mutant proof.
bad=coords.copy();bad[0,pairs[0]]=[(0,frozenset((0,1)))]
assert C.symbolicE(h,m,Ps,ns,inds,U,bad).c is None
mut=1
for i,new in ((0,b''),(3,bytes(len(Ps))),(4,b''),(5,f[5][:-1]),(2,f[2][:-1])):
 ff=f.copy();ff[i]=new;x=b''.join(C.Q.frame(z) for z in ff)
 assert S.checked_symbolic(x,len(E.F)) is None;mut+=1
# Actual altered independent-u raw witness and shared positive counterpart.
c,flag=G.encode(h,m,Ps,ns,False,False);F=c.raw()
a=c.assignment(G.prim(h,ns,[0]*(len(Ps)-1)+[1],list(pairs)+[pairs[0]],False))
assert G.N.raw_verify(F,a) and not C.verify(A,C.mark(F),E.c);mut+=1
M,parsed=G.yes();q=G.packet(M,parsed,F,a)
_,_,Ps1,ns1,_,_,_=G.moving(3,True)
c,flag=G.encode(h,m,Ps1,ns1,True,False);F=c.raw()
a=c.assignment(G.prim(h,ns1,[0]*len(Ps1),list(pairs)+[1<<3],True))
assert G.N.raw_verify(F,a) and not C.verify(A,C.mark(F),E.c);mut+=1
q=G.packet(M,parsed,F,a)
assert C.symbolicE(h,m,Ps1,ns1,inds,U,coords).c is None;mut+=1
# Small actual nonconstant lambda (1+u0) U0, including u0=1 vanishing.
U0=[{0:1,1:2}];T=G.scale(U0[0],{0,1});Ps0=[{(a,1):v for a,v in T.items()} for _ in range(2)]
cs={(i,1):[(0,frozenset((0,1)))] for i in range(2)}
V=C.symbolicE(1,2,Ps0,[1,1],(0,1),U0,cs);assert V.c and C.verify(A,V.F,V.c)
c,flag=G.encode(1,2,Ps0,[1,1],True,False);rawtests=0
for u,x,y in product((0,1),repeat=3):
 w=C.mark(c.assignment((u,x,y)));assert not C.Q.val(V.F,w);rawtests+=1
# Empty coefficient map zero vector still exact and valid rank-zero refutation.
Z=C.symbolicE(1,1,[{}],[0],(0,),[],{});assert Z.c and C.verify(A,Z.F,Z.c)
# Actual literal prefix all exact and same shared-variable IDs; previous relative decoder.
P=C.prefixE(V,C.enc((((0,1),(C.width(V.F),0)),)));assert C.verify(A,P.F,P.c)
assert C.raw.unmark(P.F)[:len(C.raw.unmark(V.F))]==C.raw.unmark(V.F)
E0=C.Evidence(A,c=C.cert(C.record(C.ANCHOR)))
K=C.caseE(1,[V,E0]);w=C.mark((1,1)+(0,)*(C.width(K.F)-2))
assert C.verify(A,K.F,K.c) and C.Q.val(K.F,w) and C.Q.val(A,C.project(A,K.F,K.c,w))
J=C.prefixE(K,C.enc((((C.width(K.F),1),),)))
wJ=C.mark(C.raw.unmark(w)+(1,));assert C.verify(A,J.F,J.c) and C.Q.val(J.F,wJ) and C.Q.val(A,C.project(A,J.F,J.c,wJ))
print('actual shared symbolic negatives',3,'native positive comparison Q',2,'raw negative checks',rawtests,'mutations',mut,'moving raw/cert',len(E.F),len(E.c))
print('literal prefix and mixed relative CASE raw/cert',len(P.F),len(P.c),len(J.F),len(J.c),'actual anchor projections',2)
