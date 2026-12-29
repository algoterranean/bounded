from itertools import product
import closure_c as C
import cartesian as T
import rado_core as G
# Actual nontrivial deterministic base verifier p = x0 AND x1,
# not toy equality p=x. Circuit output depends on both challenge and response.
b,w=2,1;gates=((3,(0,1)),(4,(3,2)),(2,(4,)));out=5
def answers(d,S,pads,idxs):
 return [(i,tuple(((s[k]>>0&1)^pads[i][2*k])&((s[k]>>1&1)^pads[i][2*k+1]) for k in range(d))) for s,i in zip(S,idxs)]
trans=mut=0;big=0;native=0
for d,c,S in ((2,2,((0,1),(1,2),(2,3))),(3,1,((0,1,2),(3,2,1)))):
 A,E=C.cartE(b,w,d,c,S,gates,out);assert E.c and C.verify(A,E.F,E.c)
 assert E.F==T.actual_left(T.marked(T.builder(b,w,d,c,S,gates,out)))
 if c==2:
  # Literal diagonal cover strictly larger than whole-row shifted counting.
  assert len(S)**d*c>(c**d)*len(S)
 for q in (0,1,2):
  pads=tuple(tuple((i+j+q)&1 for i in range(b*d)) for j in range(c));idxs=tuple((j+q)%c for j in range(len(S)))
  z=T.source_witness(b,w,d,c,S,gates,out,pads,answers(d,S,pads,idxs));assert z and C.Q.val(E.F,z)
  W=C.project(A,E.F,E.c,z);assert W and C.Q.val(A,W);trans+=1
  if d==2 and q==0:
   M,p=G.yes();G.packet(M,p,C.raw.unmark(A),C.raw.unmark(W));native+=1
  big=max(big,len(A),len(E.F))
 # exact altered anchor with changed target pad count cannot be accepted.
 Aalt=T.marked(T.builder(b,w,d,c**d+1,T.palette_rows(S,d),gates,out))
 assert not C.verify(Aalt,E.F,E.c);mut+=1
 p=C.frames(C.raw.unmark(E.c))[0][5:];f=C.frames(p)
 def rep(i,x):ff=f.copy();ff[i]=x;return b''.join(C.Q.frame(v) for v in ff)
 for bad in (p[:-1],p+b'\1',rep(0,b''),rep(5,C.Q.frame(bytes((1,1,1)))),rep(6,T.unary(100)),rep(3,T.unary(500))):
  assert T.checked_cart(A,bad,len(E.F)) is None;mut+=1
 # actual source changed term formula mismatched.
 assert not C.verify(A,C.jF(E.F),E.c);mut+=1
# Compound closure uses small source example, exact source witness projects to same anchor.
d,c,S=2,1,((0,0),(1,3));A,E=C.cartE(b,w,d,c,S,gates,out)
pads=((0,1,1,0),);z=T.source_witness(b,w,d,c,S,gates,out,pads,answers(d,S,pads,(0,0)));assert z
U=C.Evidence(A,c=C.cert(C.record(C.ANCHOR)))
K=C.caseE(1,[E,U]);x=C.raw.unmark(z);v=C.mark((0,)+x+(0,)*(C.width(K.F)-1-len(x)))
assert C.verify(A,K.F,K.c) and C.Q.val(K.F,v) and C.Q.val(A,C.project(A,K.F,K.c,v))
P=C.prefixE(K,C.enc((((C.width(K.F),1),),)));p=C.mark(C.raw.unmark(v)+(1,));assert C.verify(A,P.F,P.c) and C.Q.val(P.F,p) and C.Q.val(A,C.project(A,P.F,P.c,p))
# Old tag15 symbolic leaf still unambiguous (starts 1).
V=C.symbolicE(1,1,[{}],[0],(0,),[],{});assert V.c and C.verify(A,V.F,V.c)
print('generic actual Cartesian relative source transforms',trans,'old Q anchor packets',native,'mutations',mut,'max raw',big)
print('compound CASE/PREFIX literal raw/cert',len(K.F),len(K.c),len(P.F),len(P.c),'actual projections',2,'old SYM compatibility PASS')
