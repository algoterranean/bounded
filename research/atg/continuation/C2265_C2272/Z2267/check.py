import closure_b as C
import bank as B
import cartesian as T
import rado_core as G
# Same actual arbitrary component circuit on every bank pool and product source.
b,w,d,c,Cpad=2,1,2,1,2;gates=((3,(0,1)),(4,(3,2)),(2,(4,)));out=5
pools=((0,1,2),(2,3,1))
packed,As=B.make_bank(b,w,Cpad,pools,gates,out)
assert B.checked_bank(packed)[-1]==As
S0=((0,1),(1,2));S1=((0,0),(1,1));slots0=((0,0),(1,0));slots1=((0,2),(1,1))
Es=(C.bankE(packed,0,d,c,S0,slots0),C.bankE(packed,1,d,c,S1,slots1))
assert all(E.c and C.verify(packed,E.F,E.c) for E in Es)
def witness(S,pad):
 ans=[]
 for s in S:
  p=tuple(((s[k]&1)^pad[2*k])&(((s[k]>>1)&1)^pad[2*k+1]) for k in range(d))
  ans.append((0,p))
 return T.source_witness(b,w,d,c,S,gates,out,(pad,),tuple(ans))
trans=mut=0;ws=[];bankws=[]
for j,S in enumerate((S0,S1)):
 for mask in (0,3,9,15):
  pad=tuple((mask>>i)&1 for i in range(4));x=witness(S,pad)
  assert x and C.Q.val(Es[j].F,x)
  k,y=C.project(packed,Es[j].F,Es[j].c,x)
  assert k==j and C.Q.val(As[k],y);trans+=1
  if mask==0:ws.append(x);bankws.append(y)
 # Neither slot alone covers the target.
 for s in ((slots0 if j==0 else slots1)[:1],(slots0 if j==0 else slots1)[1:]):
  assert C.bankE(packed,j,d,c,S,s).c is None;mut+=1
# Native actual bank selected target packet.
M,p=G.yes();G.packet(M,p,C.raw.unmark(As[1]),C.raw.unmark(bankws[1]))
# Genuine ambient-positive disjoint raw branches with unequal target indices.
O=C.orE(Es[0],Es[1]);assert C.verify(packed,O.F,O.c)
P=C.prefixE(O,C.enc((((C.width(O.F),1),),)));assert C.verify(packed,P.F,P.c)
for j,x in enumerate(ws):
 a=C.raw.unmark(x);x0=C.width(Es[0].F);x1=C.width(Es[1].F)
 xx=(a+(0,)*x1) if j==0 else ((0,)*x0+a)
 y=C.mark((j,)+xx)
 assert C.Q.val(O.F,y)
 k,z=C.project(packed,O.F,O.c,y);assert k==j and C.Q.val(As[k],z)
 yp=C.mark(C.raw.unmark(y)+(1,));assert C.Q.val(P.F,yp)
 k,z=C.project(packed,P.F,P.c,yp);assert k==j and C.Q.val(As[k],z)
# Actual bank anchor tag0 canonical binary index.
A1=C.bankAnchorE(packed,1);assert C.verify(packed,A1.F,A1.c)
assert C.project(packed,A1.F,A1.c,bankws[1])==(1,bankws[1])
# Bank parameter mutations: altered raw identity and wrong metadata.
f=C.frames(packed);rs=C.frames(f[6]);ff=f.copy();ff[6]=b''.join(C.Q.frame(x) for x in reversed(rs))
assert not C.verify(b''.join(C.Q.frame(x) for x in ff),Es[0].F,Es[0].c);mut+=1
p=C.frames(C.raw.unmark(Es[0].c))[0][6:];fs=C.frames(p)
def rep(j,z):
 x=fs.copy();x[j]=z;return b''.join(C.Q.frame(u) for u in x)
for bad in (p[:-1],p+b'\1',rep(0,b'\0'),rep(0,B.index_bits(7)),rep(1,b''),rep(4,b''),rep(2,B.unary(3))):
 assert B.checked_projection(B.checked_bank(packed),bad,len(Es[0].F)) is None;mut+=1
assert not C.verify(packed,Es[1].F,Es[0].c);mut+=1
# Old symbolic absolute leaf remains accepted in bank grammar, no valid selected pair from it.
V=C.symbolicE(1,1,[{}],[0],(0,),[],{});assert V.c and C.verify(packed,V.F,V.c)
print('actual typed bank projection transports',trans,'native target Q',1,'mutations',mut,'packed bank bits',len(packed),'max raw',max(map(len,As)))
print('mixed bank OR/PREFIX actual index projections',4,'direct index anchor projection',1,'raw/cert',len(P.F),len(P.c),'old SYM compatibility PASS')
