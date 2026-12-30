from itertools import combinations
import closure_j as C
import joint as J
import bank as B
import cartesian as T
import rado_core as G
b,w,Cpad=3,1,2
gates=((3,(0,1)),(4,(4,2)),(4,(5,3)),(2,(6,)));out=7
pools=((0,1,2,4),(0,1,3,7))
packed,As=B.make_bank(b,w,Cpad,pools,gates,out);typed=B.checked_bank(packed);assert typed[-1]==As
sources0=((1,1,((0,),(1,))),(1,1,((2,),(4,))))
sources1=((1,1,((0,),(1,))),(1,1,((3,),(7,))))
slots=((0,0,0),(1,0,0))
sources=(sources0,sources1)
Es=tuple(C.jointE(packed,i,s,slots) for i,s in enumerate(sources))
assert all(E.c and C.verify(packed,E.F,E.c) for E in Es)
def child_w(s,pad):
 d,c,S=s;ans=[]
 for (r,) in S:
  x=r^pad;v=((x&1)&((x>>1)&1))^((x>>2)&1);ans.append((0,(v,)))
 return T.source_witness(b,w,d,c,S,gates,out,((pad&1,(pad>>1)&1,(pad>>2)&1),),tuple(ans))
def joint_w(s,pads):
 x,y=(child_w(q,p) for q,p in zip(s,pads));assert x and y
 return C.mark(C.raw.unmark(x)+C.raw.unmark(y)+(0,))
# Genuine strict improvement: even arbitrary shifts of EITHER individual
# two-point source cannot cover all four distinct target points with two slots.
# XOR of a pair translate invariant; XOR of union of disjoint two is zero.
oldreject=0
for i,ss in enumerate(sources):
 assert len(set(pools[i]))==4 and (pools[i][0]^pools[i][1]^pools[i][2]^pools[i][3])!=0
 for d,c,S in ss:
  N=len(T.actual_left(T.marked(T.builder(b,w,d,c,S,gates,out))))
  for shifts in combinations(range(1<<b),2):
   p=B.projection_payload(i,d,c,S,tuple((0,x) for x in shifts),b)
   assert B.checked_projection(typed,p,N) is None;oldreject+=1
trans=mut=native=0;ws=[]
for i,ss in enumerate(sources):
 for pads in ((0,0),(1,3),(7,4),(3,6)):
  x=joint_w(ss,pads);assert C.Q.val(Es[i].F,x)
  k,y=C.project(packed,Es[i].F,Es[i].c,x);assert k==i and C.Q.val(As[k],y);trans+=1
  if pads==(0,0):ws.append(x)
  if i==0 and pads==(3,6):
   M,p=G.yes();G.packet(M,p,C.raw.unmark(As[k]),C.raw.unmark(y));native+=1
 assert C.jointE(packed,i,ss,slots[:1]).c is None;mut+=1
 assert C.jointE(packed,i,ss,((0,0,0),(1,0,0),(1,0,1))).c is None;mut+=1
 p=C.frames(C.raw.unmark(Es[i].c))[0][6:];f=C.frames(p)
 def rep(j,z):ff=f.copy();ff[j]=z;return b''.join(C.Q.frame(t) for t in ff)
 for bad in (p[:-1],p+b'\1',rep(0,B.index_bits(8)),rep(1,b''),rep(2,b''),rep(5,b'\1')):
  assert J.checked_joint(typed,bad,len(Es[i].F)) is None;mut+=1
 assert not C.verify(packed,C.jF(Es[i].F),Es[i].c);mut+=1
# Genuine mixed-index OR then actual literal prefix; each branch itself
# combines two source product tasks via literal disjoint conjunction.
O=C.orE(*Es);assert C.verify(packed,O.F,O.c)
P=C.prefixE(O,C.enc((((C.width(O.F),1),),)));assert C.verify(packed,P.F,P.c)
for i,x in enumerate(ws):
 a=C.raw.unmark(x);x0=C.width(Es[0].F);x1=C.width(Es[1].F)
 data=a+(0,)*x1 if i==0 else (0,)*x0+a
 y=C.mark((i,)+data);assert C.Q.val(O.F,y)
 k,z=C.project(packed,O.F,O.c,y);assert k==i and C.Q.val(As[k],z)
 yp=C.mark(C.raw.unmark(y)+(1,));assert C.Q.val(P.F,yp)
 k,z=C.project(packed,P.F,P.c,yp);assert k==i and C.Q.val(As[k],z)
# Old 5-field bank projection and indexed anchor compatibility.
A1=C.bankAnchorE(packed,1);assert C.verify(packed,A1.F,A1.c)
_,w1=C.project(packed,Es[1].F,Es[1].c,ws[1]);assert C.project(packed,A1.F,A1.c,w1)==(1,w1)
F=C.bankE(packed,0,1,2,tuple((r,) for r in pools[0]),((0,0),));assert F.c and C.verify(packed,F.F,F.c)
print('actual joint bank transforms',trans,'old single-slot strategies rejected',oldreject,'mutations',mut,'native Q',native)
print('mixed OR/PREFIX projections',4,'indexed anchor and old projection compatible','raw/cert',len(P.F),len(P.c),'packed bank',len(packed))
# Noninitial offsets in true three-source left fold (earlier internal marker
# stays in the prefix, third source begins after that marker).
p3,A3=B.make_bank(b,w,3,((0,1,2,3,4,5),),gates,out)
ss3=((1,1,((0,),(1,))),(1,1,((2,),(3,))),(1,1,((4,),(5,))))
E3=C.jointE(p3,0,ss3,((0,0,0),(1,0,0),(2,0,0)));assert E3.c and C.verify(p3,E3.F,E3.c)
p=tuple(child_w(s,a) for s,a in zip(ss3,(1,4,7)));assert all(p)
z=C.raw.unmark(p[0])
for x in p[1:]:z=z+C.raw.unmark(x)+(0,)
w3=C.mark(z);assert C.Q.val(E3.F,w3)
i,y=C.project(p3,E3.F,E3.c,w3);assert i==0 and C.Q.val(A3[i],y)
print('three-source noninitial offset projection PASS','raw/cert',len(E3.F),len(E3.c))
