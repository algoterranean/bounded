from affine_er import *
# Direct fixture-specific proof: after paying the same source projection,
# use binary equality links around a cycle rather than the zero tables.
for m in (3,8):
 C,rows,n,h=fixture(m);F,gs=formulas(C,rows,n,h)
 E=ER(signed(F),width(F));P=Proof(E)
 root,forms,free,clause_of,d,B=info(C,rows,n,h)
 P.source(gs);lift=P.map_core(rows,n,forms,free)
 for i in range(m):
  a,b=2*i,2*i+1
  x=bitlit(P.X(lift(forms[a][0])),1^forms[a][1])
  y=bitlit(P.X(lift(forms[b][0])),1^forms[b][1])
  P.eq(x,y if i<m-1 else -y,[x,y])
 first=bitlit(P.X(lift(forms[0][0])),1^forms[0][1])
 P.split((),(),[first]);t=P.rup()
 out=f"baseline_m{m}.er.json";size=writeproof(E,out,t,(),{'raw':list(raw(F)),'m':m})
 check(out,out+'.expanded')
 print('direct equality proof bytes',size,'records',len(E.rec))
