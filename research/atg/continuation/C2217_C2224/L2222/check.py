"""Actual ROOT2215 universal count formula, baseline-record charts and paired mode counts.
Direct old-Q controls, not the hypothetical full R1436 section."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Fr
import sys
root=Path(__file__).resolve().parents[2]
src=root/'C2209_C2216/ROOT2215/check.py'
env={'__file__':str(src)}
exec(src.read_text().split('rng=random.Random(2215)')[0],env)
Q,N,parser,bits,B,intbits=map(env.get,('Q','N','parser','bits','B','intbits'));P=Q.P
E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5);ep=N.parse(E,5);u=Q.mark((1,))
packets=packetbits=steps=rawchecks=phasechecks=0
invalid_varying=0;tables=[]
for T,m,rows in [
 (0,0,[()]),(0,1,[()]),
 (5,1,[N.encode_formula((((0,1),),)),N.encode_formula((((0,0),),)),tuple([1]*15)]),
]:
 c,raw,v,out=parser(T,m)
 # Pay every primary/auxiliary coordinate as literally occurring, so
 # R1436 canonical witness conventions cannot zero an unused input bit.
 raw=tuple(raw)+N.encode_formula(tuple(((j,0),(j,1)) for j in range(c.n+len(c.g))))
 assert len(raw)>0
 M=N.Machine(raw,5,1,lambda s,a,w:ep[1][N.scan_index(s,a,w)])
 hist=[P.snap(M)];M.step();hist.append(P.snap(M))
 assert M.s==1
 W=list(product((0,1),repeat=m))
 matrices=[[[[0 for _ in W] for _ in rows] for _ in range(2)] for _ in range(4)]
 valtable=[];base_sigs=[]
 def sig(z):
  # Actual baseline record assignment, not a host shadow label.
  a=tuple(Q.unmark(Q.fields(z)[-1]));assert len(a)==c.n+len(c.g)
  f=sum(a[:3*T])%2;w=sum(a[3*T:3*T+m])%2
  return f+2*(f^w)
 for i,F in enumerate(rows):
  valrow=[];sigrow=[]
  for j,w in enumerate(W):
   t=int(Q.val(bytes(Q.mark(F)),bytes(Q.mark(w))));valrow.append(t)
   accepted={}
   for x in range(5):
    a=c.assignment(tuple(F)+w+bits(3,x)+bits(3,0));assert a[v]==t
    ok=N.raw_verify(raw,a);assert ok==bool(B(t,x,0));rawchecks+=1
    if not ok:continue
    rec=P.build(E,raw,hist,1,a);z=bytes(Q.packet(rec))
    assert Q.qcheck(E,u,Q.mark(raw),b'',z,ep)
    actual=tuple(Q.unmark(Q.fields(z)[-1]));assert actual==a
    assert intbits(actual[3*T+m:3*T+m+3])==x
    accepted[x]=z;packets+=1;packetbits+=len(z);steps+=rec.t
   assert len(accepted)==2+2*t and 1 in accepted and 2 in accepted
   z0=accepted[1];s=sig(z0);sigrow.append(s)
   for h in range(4):
    # Shared baseline chart choice for BOTH actual modes.
    D=sum(1 for x,z in accepted.items() if x==1 and sig(z0)==h)
    C=sum(1 for x,z in accepted.items() if sig(z0)==h)
    matrices[h][0][i][j]=D;matrices[h][1][i][j]=C
    delta=(C-2*D)%4
    assert delta==2*int(s==h)*t;phasechecks+=1
   if not t:
    # Wrong chart: vary x on current packet rather than anchoring in z0;
    # chart x=2 has one invalid-pair baseline hit but D(x=1)=0.
    def varying(z):
     a=tuple(Q.unmark(Q.fields(z)[-1]))
     return intbits(a[3*T+m:3*T+m+3])==2
    assert sum(varying(z) for z in accepted.values())==1
    assert not varying(z0);invalid_varying+=1
  valtable.append(valrow);base_sigs.append(sigrow)
 tables.append((rows,W,valtable,base_sigs,matrices))
print('actual universal baseline modes genuine packets',packets,'physical steps',steps,'packed bits',packetbits,'raw checks',rawchecks,'chart-phase cells',phasechecks,'wrong-varying-chart false supports',invalid_varying)
# Exact finite chain-ring generators for concatenated C,-2D factors.
def gens(V,M=4):
 r=len(V[0]);H={tuple(0 for _ in range(r))}
 for v in V:
  if v not in H:H={tuple((a+k*b)%M for a,b in zip(x,v)) for x in H for k in range(M)}
 T={tuple(2*y%M for y in x) for x in H};ix=[]
 for j,v in enumerate(V):
  if v in T:continue
  old=len(T);T={tuple((a+k*b)%M for a,b in zip(x,v)) for x in T for k in range(2)}
  assert len(T)==2*old;ix.append(j)
 assert T==H and len(ix)<=r
 return ix
rows,W,V,sigs,matrices=tables[-1];a=len(rows);b=len(W)
# Direct factorization by actual input-row indicators, width 2a: this
# fixture is small; no claim arbitrary source has this width asymptotically.
advice=set();basis_count=0
for h,(D,C) in enumerate(matrices):
 cols=[tuple(C[i][j]%4 for i in range(a))+tuple(D[i][j]%4 for i in range(a)) for j in range(b)]
 I=gens(cols);basis_count+=len(I);advice.update(I)
 for i in range(a):
  hits=[j for j in range(b) if (C[i][j]-2*D[i][j])%4]
  assert all(V[i][j] for j in hits)
  assert bool(hits)==any(j in hits for j in I)
assert all(any(row)==any(row[j] for j in advice) for row in V)
print('actual paired chart ring basis union',len(advice),'generator selections',basis_count,'chart count',4)
# Expected width with genuine redundant zero factors in one chart copy.
# 16 actual chart choices, 4 per signature; one expensive padded copy.
cost=[2*a+1000*(q==15) for q in range(16)]
mean=Fr(sum(cost),len(cost));delta=Fr(1,4);cut=2*mean/delta
cheap=[q for q in range(16) if cost[q]<=cut]
assert len(cheap)==15
for i,row in enumerate(V):
 if not any(row):continue
 good=[q for q in range(16) if any(v and sigs[i][j]==q%4 for j,v in enumerate(row))]
 assert Fr(len(good),16)>=delta
 assert Fr(len(set(good)&set(cheap)),16)>=delta/2
print('actual chart average padded width',mean,'cutoff',cut,'cheap choices',len(cheap),'per-positive hit mass >=1/4, cheap hit mass >=1/8')
# Shared bad graph across charts: all mutations on one raw row or one
# actual witness word are removed once, not paid separately at each chart.
bad=[{(i,j) for i in range(a) for j in range(b) if (i==0 or j==0) and (i+j+h)%2==0} for h in range(4)]
union=set().union(*bad);assert all(i==0 or j==0 for i,j in union)
print('shared actual chart bad-cell instances',sum(map(len,bad)),'distinct crossed cells',len(union),'shared endpoint cost 2')
