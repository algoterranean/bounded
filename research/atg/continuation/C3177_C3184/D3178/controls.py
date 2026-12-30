from pathlib import Path
import sys,contextlib,io
from itertools import product
base=Path(__file__).resolve().parents[2]
prior=base/'C3137_C3144/ROOT3143/controls.py'
with contextlib.redirect_stdout(io.StringIO()):
 env={'__file__':str(prior)};exec(compile(prior.read_text().split('checks=positives=')[0],str(prior),'exec'),env)
ST=env['ST'];N=env['N'];build=env['build'];eval_source=env['eval_source'];mul4=env['mul4'];valid4=env['valid4'];pack4=env['pack4'];mul2=env['mul2']
sys.path.insert(0,str(base/'C3169_C3176/D3170'))
import pad_transport as P
def inv(a):return mul4(a,a)
def normalized(v):
 j=next(i for i,z in enumerate(v)if z);return tuple(mul4(z,inv(v[j]))for z in v)
def signature(t):
 a,b,c=t;ai=next(z for z in a if z);bi=next(z for z in b if z)
 return normalized(a),normalized(b),tuple(mul4(mul4(ai,bi),z)for z in c)
def sig(terms):return tuple(sorted(signature(t)for t in terms))
def row_kruskal(terms,R):
 cols=[[normalized(t[j]) for t in terms]for j in range(3)]
 assert len(set(cols[1]))<len(cols[1]) and len(set(cols[2]))<len(cols[2])
 # Explicit copy derivative triple row dependence.
 copy=next(iter(R.copies));aux=[i for i,v in R.auxiliaries if v==copy]
 assert len(aux)==2
 x,y,z=terms[copy][0],terms[aux[0]][0],terms[aux[1]][0]
 assert tuple(a^b for a,b in zip(y,z))==x and any(x)and any(y)and any(z)
 kr=1 if len(set(cols[0]))<len(cols[0]) else 2
 return kr,1,1
fixtures=[[],[[]],[[(0,True)]],[[(0,True)],[(0,False)]],[[(0,True),(1,False)],[(1,True)]],[[(0,True),(0,False),(0,True)]]]
count=0;ambigs=0;coord=0;padchecks=0;maxbits=0
for F in fixtures:
 raw=N.encode_formula(F);_,D=build(raw);R=ST.compile_system(D.eqs)
 d=R.dim;k=R.k;vs=sorted({i for C in F for i,p in C})
 # Every variable input on included coordinates arbitrary GF4.
 ss=set();Tterms=[];tbase=R.central[D.t];masks=[]
 for data,t in product(product(range(4),repeat=len(vs)),(2,3)):
  w=[0]*D.n
  for i,x in zip(vs,data):w[i]=x
  s,ok=eval_source(raw,D,w,t,mul4);assert ok
  fac=R.witness(s,mul4);assert valid4(R,pack4(fac));terms=P.unpack(fac,d)
  S=sig(terms);assert S not in ss;ss.add(S);count+=1
  # Absolute rank threshold and original literal term uniqueness:
  # each of d-1 derivative CP terms has unique nonconstant third index.
  tag=tuple((i,next(j for j,b in enumerate(term[2][:-1])if b),term[2][-1]) for i,term in enumerate(terms[:d[2]-1]))
  assert all(i==j for i,j,b in tag) and tag[tbase][2]==t
  for i in vs:assert tag[R.central[i]][2]==w[i]
  coord+=len(tag);masks.append(row_kruskal(terms,R))
  if len(Tterms)<2:Tterms.append(terms)
 assert len(ss)==2*4**len(vs);ambigs+=len(ss)
 # All actual derivative support avoids global pivot rows/cols mod3<2.
 piv=[i for i in range(d[0])if i%3!=2]
 for rs,cs in R.matrices:assert all(i%3==2 for i in rs)or all(j%3==2 for j in cs)
 for i,j in product(piv,repeat=2):assert R.constants[i*d[1]+j]==int(i==j)
 e=len(D.eqs);a=sum(1 if op=='const' else 2 if op=='eq' else 3 for op,*_ in D.eqs)
 dim_gap=2*k+2-sum(d);null=tuple(k-x for x in d);assert dim_gap>0 and min(null)>=1
 # Two actual distinct supplied words survive same rank-additive square
 # equalization + diagonal pad. Relative padding cannot remove ambiguity.
 sd,core,axis=P.eq_core(d[0],d[2]);A=[P.pad(R.T,d,w,sd,core,axis) for w in Tterms]
 assert A[0].T==A[1].T and sig(A[0].terms)!=sig(A[1].terms)
 dd,cc,ax=P.diag_core(1);B=[P.pad(q.T,q.d,q.terms,dd,cc,ax)for q in A]
 assert B[0].T==B[1].T and sig(B[0].terms)!=sig(B[1].terms)
 for q in B:
  assert P.check(q.T,q.d,q.terms,mul4)
  assert q.d[0]==q.d[1]==q.d[2] and len(q.terms)-q.d[0]==max(null)
  padchecks+=1
 maxbits=max(maxbits,len(B[0].T))
 print('actual ST raw',len(raw),'rank threshold',k,'nullities',null,'Kruskal dimension gap',dim_gap,'observed exact Kruskal',sorted(set(masks)),'distinct actual GF4 CP',len(ss),'padded side',B[0].d[0],'padded defect',max(null),flush=True)
print('actual CP checks',count,'unique rank-k term multisets',ambigs,'literal derivative tags',coord,'actual padded CP checks',padchecks,'max dense padded bits',maxbits,'global pivot block checked per source',len(fixtures),flush=True)
