from pathlib import Path
base=Path(__file__).resolve().parents[2]
A={};exec((base/'C2089_C2096/A2093/check.py').read_text().split('for n in (3,5):')[0],A)
p0=base/'C2121_C2128/A2125/check.py';M0={'__file__':str(p0)};exec(p0.read_text().split('C=[[(1,0)]')[0],M0)
globals().update({k:v for k,v in M0.items() if k not in ('__file__','__builtins__')})
def eq(V,a):return [(v,(a>>i)&1) for i,v in enumerate(V)]
def prove(n,C,t):
 X=A['Cert'](n,C);R=X.R;P=B.structure(C);adj=P[2];loc=P[7];H=P[8];d=len(P[6]);M=monomials(d,t);D=len(M);counts=[0,0,0,0]
 def poly(V,p):
  return R.plus(*(R.times(*(R.lin(V[j]) for j in bits(M[k]))) for k in bits(p)))
 def delta(L):return X.delta(L)
 def check(e,p):
  assert X.calc(e)==p
  return e
 def certsum(W,cs,p):
  ids=A['span_coeff']([(v,0) for v in W],(p,0));assert ids is not None
  return X.vp(*(cs[k] for k in bits(ids)))
 def binder(L,Q):
  out={};pref=R.one
  for k,(v,b) in enumerate(Q):
   out=X.vp(out,X.vm(pref,X.deriv(L,(v,b))));pref=R.mul(pref,R.lin(v,b^1))
  return check(out,R.mul(delta(L),R.plus(R.one,delta(Q))))
 def local(L,p):
  if not A['consistent'](L):return check(X.vm(p,X.deriv(L,(0,1))),R.mul(delta(L),p))
  rows={}
  for v,b in L:
   while v:
    k=v.bit_length()-1
    if k not in rows:rows[k]=(v,b);break
    w,c=rows[k];v^=w;b^=c
   if not v:assert not b
  original=p;out={}
  for k,(v,b) in sorted(rows.items(),reverse=True):
   f=R.lin(v^(1<<k),b);x=R.var(k);new=set();q=set()
   maxp=max((m[k] for m in p),default=0)
   xp=[R.one];fp=[R.one]
   for j in range(maxp):xp.append(R.mul(xp[-1],x));fp.append(R.mul(fp[-1],f))
   for m in p:
    l=m[k];u={m[:k]+(0,)+m[k+1:]}
    new=R.plus(new,R.mul(u,fp[l]))
    q=R.plus(q,R.mul(u,R.plus(*(R.mul(xp[l-1-j],fp[j]) for j in range(l)))))
   assert R.plus(p,new)==R.mul(q,R.lin(v,b))
   out=X.vp(out,X.vm(q,X.deriv(L,(v,b))));p=new
  rem=set();red={}
  for m in p:
   m=list(m)
   for k,l in enumerate(m):
    if l>1:
     u=m.copy();u[k]=0
     q={(tuple(u[:k]+[j]+u[k+1:])) for j in range(l-1)}
     red=X.vp(red,{k:q});m[k]=1
   rem=R.plus(rem,{tuple(m)})
  assert not rem and X.calc(red)==p
  out=X.vp(out,X.vm(delta(L),red));counts[0]+=1
  return check(out,R.mul(delta(L),original))
 def local_clause(L,V,p,i):
  f=poly(V,p);out={n+i:R.mul(delta(L),f)};pref=R.one
  for v,b in C[i]:
   out=X.vp(out,X.vm(pref,local(L+[(v,b)],f)))
   pref=R.mul(pref,R.lin(v,b))
  return check(out,R.mul(delta(L),f))
 def rec(i,parent,E):
  children=[(tuple(W),rec(j,i,tuple(W))) for j,W in adj[i] if j!=parent]
  finish=[];VV=tuple(loc[i]);HH=tuple(H[i])
  for alpha in range(1<<len(HH)):
   V=VV;L=eq(HH,alpha)
   def label(W):return sum(parity(B.coeff(HH,v)&alpha)<<k for k,v in enumerate(W))
   S=dimbasis(v for l in C[i] for v in span_aff(affine(L+[l],V,n),M,t))
   AS=ann(S,D);certs=[local_clause(L,V,p,i) for p in AS]
   for W,(Z,Q) in children:
    T,AT,ct=Q[label(W)];Eqs=eq(W,label(W));gate=binder(L,Eqs)
    new=dimbasis(addphi(u,v,M) for u in S for v in T);AN=ann(new,D)
    cf=[X.vp(X.vm(delta(L),c),X.vm(poly(Z,p),gate)) for p,c in zip(AT,ct)]
    for p,c in zip(AT,cf):check(c,R.mul(delta(L),poly(Z,p)))
    gen=[];gc=[]
    for a,ca in zip(AS,certs):
     for j in range(D):gen.append(tensor(a,1<<j,D));gc.append(X.vm(poly(Z,1<<j),ca))
    for b,cb in zip(AT,cf):
     for j in range(D):gen.append(tensor(1<<j,b,D));gc.append(X.vm(poly(V,1<<j),cb))
    V=tuple(a^b for a,b in zip(V,Z));certs=[check(certsum(gen,gc,mat(p,M)),R.mul(delta(L),poly(V,p))) for p in AN]
    S,AS=new,AN;counts[1]+=1
   finish.append((label(E),L,V,S,AS,certs))
  Z=finish[0][2]; assert all(q[2]==Z for q in finish)
  ext=list(E)
  for v in HH:
   if len(dimbasis(ext+[v]))>len(ext):ext.append(v)
  ext=tuple(ext);assert len(ext)==len(HH)
  Q={}
  for b in range(1<<len(E)):
   fs=[f for f in finish if f[0]==b];S=dimbasis(v for f in fs for v in f[3]);AS=ann(S,D)
   out=[]
   for p in AS:
    F=poly(Z,p);cs={};partition=set()
    for _,L,V,SS,AA,certs in fs:
     alpha=sum(parity(B.coeff(HH,v)&xs((q<<j) for j,(_,q) in enumerate(L)))<<k for k,v in enumerate(ext))
     L2=eq(ext,alpha);assert alpha&((1<<len(E))-1)==b
     change=X.vp(binder(L,L2),binder(L2,L))
     assert X.calc(change)==R.plus(delta(L),delta(L2))
     cs=X.vp(cs,certsum(AA,certs,p),X.vm(F,change));partition=R.plus(partition,delta(L2));counts[2]+=1
    assert partition==delta(eq(E,b))
    out.append(check(cs,R.mul(partition,F)));counts[3]+=1
   Q[b]=(S,AS,out)
  return Z,Q
 Z,Q=rec(0,-1,());assert not any(Z)
 S,AS,cs=Q[0];sep=B.solve([(v,0) for v in S]+[(phi(0,M),1)])
 if sep is not None:check(certsum(AS,cs,sep),R.one)
 return sep is not None,d,counts
fixtures=[(2,[[(1,0)],[(2,0)],[(3,1)]],1),(2,[[(1,0)],[(2,0)],[(3,0)]],1),(4,[[(1,0),(2,0)],[(1,0)],[(2,0)],[(4,0),(8,0)],[(4,0)],[(8,0)],[(5,1),(10,1)]],2)]
for n,C,t in fixtures:print('full exact fixture',n,t,prove(n,C,t),flush=True)
