from pathlib import Path
base=Path(__file__).resolve().parents[2];p=base/'C2137_C2144/A2141/check.py';D0={'__file__':str(p.resolve())};exec(p.read_text().split('count=0')[0],D0);globals().update({k:v for k,v in D0.items() if k not in ('__file__','__builtins__')})
A={};exec((base/'C2089_C2096/A2093/check.py').read_text().split('for n in (3,5):')[0],A)
def fixed(n,C):
 P=B.structure(C);adj=P[2];loc=P[7];H=P[8];d=len(P[6]);assert C[0]==[(1,0)] and all(h==(1,) for h in H);assert len(adj[0])==len(C)-1
 X=A['Cert'](n,C);R=X.R;L=[(1,0)];D=X.delta(L);stats=[0,0,0,0];peak=0
 def ck(c,p):assert X.calc(c)==p;return c
 def row(V,p,b):return xs(V[j] for j in bits(p)),b
 def combine(rows,cs,p):
  idx=A['span_coeff'](rows,p);assert idx is not None
  return X.vp(*(cs[i] for i in bits(idx)))
 def state(V,a,H,K):
  nonlocal peak
  J=[]
  for v in H:
   if len(dimbasis(list(K)+J+[v]))>len(K)+len(J):J.append(v)
  w=len(J);peak=max(peak,w)
  eqs=[row(V,p,parity(p&a)) for p in ann(H,d)]
  Q=[B.solve([(v,0) for v in K]+[(v,int(i==j)) for j,v in enumerate(J)]) for i in range(w)]
  assert all(q is not None for q in Q)
  def coords(s):return sum(parity(q&s)<<i for i,q in enumerate(Q))
  def label(s):return [row(V,q,parity(q&a)^((s>>i)&1)) for i,q in enumerate(Q)]
  def rep(s):return a^xs(v for i,v in enumerate(J) if (s>>i)&1)
  return dict(V=V,a=a,H=H,K=K,J=J,w=w,eqs=eqs,Q=Q,coords=coords,label=label,rep=rep)
 def local(i):
  V=tuple(loc[i]);F=[affine(L+[l],V,n) for l in C[i]];F=[v for v in F if v is not None]
  if not F:return None,X.local_pair(L,i)
  F0=coalesce(F);a=F0[0][0];H=dimbasis(v for b,J in F0 for v in list(J)+[b^a]);K=tuple(1<<j for j in range(d))
  for b,J in F0:K=B.intersect(K,J)
  Z=state(V,a,H,K);Q=Z['coords'];S=set().union(*({Q(b^a)^s for s in space(dimbasis(Q(v) for v in J))} for b,J in F0))
  Z['S']=S;hc=[]
  for target in Z['eqs']:
   p=R.lin(*target);out={n+i:R.mul(D,p)};pref=R.one
   for v,b in C[i]:
    ll=L+[(v,b)]
    e=X.deriv(ll,target) if A['consistent'](ll) else X.vm(p,X.deriv(ll,(0,1)))
    out=X.vp(out,X.vm(pref,e));pref=R.mul(pref,R.lin(v,b))
   hc.append(ck(out,R.mul(D,p)));stats[0]+=1
  Z['hc']=hc;Z['bc']={}
  for r in set(range(1<<Z['w']))-S:
   ll=L+Z['label'](r);Z['bc'][r]=ck(X.local_pair(ll,i),X.delta(ll));stats[1]+=1
  return Z,None
 def merge(A0,B0):
  V=tuple(x^y for x,y in zip(A0['V'],B0['V']));a=A0['a']^B0['a'];H=dimbasis(list(A0['H'])+list(B0['H']));K=dimbasis(list(A0['K'])+list(B0['K']))
  Z=state(V,a,H,K);Q=Z['coords'];U={Q(A0['rep'](r)^A0['a']) for r in A0['S']};W={Q(B0['rep'](r)^B0['a']) for r in B0['S']}
  Z['S']=B.conv(U,W,1<<Z['w']);rows=A0['eqs']+B0['eqs'];cs=A0['hc']+B0['hc']
  Z['hc']=[ck(combine(rows,cs,p),R.mul(D,R.lin(*p))) for p in Z['eqs']];stats[0]+=len(Z['hc']);Z['bc']={}
  for r in set(range(1<<Z['w']))-Z['S']:
   Lr=Z['label'](r);Dr=X.delta(Lr);out={}
   for u in range(1<<A0['w']):
    Lu=A0['label'](u);Du=X.delta(Lu)
    for v in range(1<<B0['w']):
     Lv=B0['label'](v);Dv=X.delta(Lv)
     if u not in A0['S']:e=X.vm(R.mul(Dr,Dv),A0['bc'][u])
     elif v not in B0['S']:e=X.vm(R.mul(Dr,Du),B0['bc'][v])
     else:
      ll=Lr+Lu+Lv;dl=X.delta(ll);idx=A['span_coeff'](rows+ll,(0,1));assert idx is not None
      e={}
      for j in bits(idx):
       if j<len(rows):e=X.vp(e,X.vm(dl,cs[j]))
       else:e=X.vp(e,X.vm(D,X.deriv(ll,ll[j-len(rows)])))
      stats[2]+=1
     ck(e,R.times(D,Dr,Du,Dv));out=X.vp(out,e)
   Z['bc'][r]=ck(out,R.mul(D,Dr));stats[1]+=1
  stats[3]+=1;return Z
 Z=None
 for i in range(len(C)):
  S,e=local(i)
  if S is None:
   ck(X.vp(e,{n:R.one}),R.one);return True,d,peak,stats
  Z=S if Z is None else merge(Z,S)
 assert not any(Z['V'])
 bad=next((j for j,(v,b) in enumerate(Z['eqs']) if b),None)
 if bad is not None:e=Z['hc'][bad]
 else:
  q=Z['coords'](Z['a'])
  if q in Z['S']:return False,d,peak,stats
  e=Z['bc'][q]
 ck(e,D);ck(X.vp(e,{n:R.one}),R.one);return True,d,peak,stats
def mixed(m,bad):
 C=[[(1,0)]]
 for x,y in [(2,4),(8,16)]:C.extend([[(x,0),(1,1)],[(y,0),(1,1)]])
 C.append([(6,1 if bad else 0),(24,1),(1,1)])
 for i in range(m):
  x=1<<(2*i+5);y=x<<1;C.extend([[(x,0),(1,1)],[(y,0),(1,1)],[(x^y,0),(1,1)]])
 return C
for m in (0,1,2):
 for b in (0,1):
  z=fixed(2*m+5,mixed(m,b));print('local coeff fixed star',m,b,z,flush=True);assert z[0]==bool(b) and z[1]==m+2 and z[2]<=2
