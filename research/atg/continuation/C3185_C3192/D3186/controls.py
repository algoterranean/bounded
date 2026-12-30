from invertible3186 import *
from itertools import product
import sys
sys.path.insert(0,str(base/'C3169_C3176/D3170'))
import pad_transport as P
fixtures=[[],[[]],[[(0,True)]],[[(0,True)],[(0,False)]],[[(0,True),(1,False)],[(1,True)]],[[(0,True),(0,False),(0,True)]]]
rawchecks=anti_eq=blocks=gf=pos=neg=padchecks=0;maxbits=0
for iz,F in enumerate(fixtures):
 raw=N.encode_formula(F);_,D=build(raw)
 for w,t in product(product((0,1),repeat=D.n),(0,1)):
  s,ok=evaluate(D,w,t,mul2);assert ok==N.raw_verify(raw,w);rawchecks+=1
 s4,ok=evaluate(D,[0]*D.n,2,mul4);assert ok
 R=ST.compile_system(D.eqs);hs=checked(D,R);d=R.dim
 assert len(set(hs))==len(hs)
 w4=R.witness(s4,mul4);assert valid4(R,pack4(w4));gf+=1
 anti_eq+=len(R.normalized);blocks+=len(R.blocks)
 good=next((w for w in product((0,1),repeat=D.n) if N.raw_verify(raw,w)),None)
 if good is not None:
  s2,ok=evaluate(D,good,0,mul2);assert ok and R.check_witness(R.witness(s2,mul2),mul2);pos+=1
 else:neg+=1
 # Exact square equalization, preserving rank over each field; invertible
 # combination appends identity matrix slice of the added block, or sum
 # its diagonal matrix-unit slices. Then diagonal pad append its slices.
 terms=P.unpack(w4,d);shape,core,axis=P.eq_core(d[0],d[2])
 A=P.pad(R.T,d,terms,shape,core,axis)
 assert len(set(A.d))==1
 extra=[d[2]] if d[2]>d[0] else list(range(d[2],d[2]+shape[0]))
 hsA=hs+extra
 assert rank(mat(A.T,A.d,hsA),A.d[0],A.d[1])==A.d[0]
 assert P.check(A.T,A.d,A.terms,mul4)
 dd,cc,ax=P.diag_core(2);B=P.pad(A.T,A.d,A.terms,dd,cc,ax)
 hsB=hsA+[A.d[2],A.d[2]+1]
 assert rank(mat(B.T,B.d,hsB),B.d[0],B.d[1])==B.d[0] and P.check(B.T,B.d,B.terms,mul4)
 vv,_=P.reverse(B,B.terms,mul4,lambda x:mul4(x,x));vv,_=P.reverse(A,vv,mul4,lambda x:mul4(x,x));assert P.check(R.T,d,vv,mul4)
 padchecks+=2;maxbits=max(maxbits,len(B.T))
 print('actual anti split raw',len(raw),'source equations',len(D.eqs),'normalized',len(R.normalized),'shape',d,'threshold',R.k,'invertible binary slice count',len(hs),'square+padded',B.d,'mask',len(hsB),'F2 SAT',good is not None,flush=True)
print('actual binary source checks',rawchecks,'all-false normalized equations',anti_eq,'actual invertible blocks',blocks,'supplied GF4',gf,'F2 positive',pos,'standard F2 negative',neg,'actual padded invertible/witness',padchecks,'max dense bits',maxbits,flush=True)
