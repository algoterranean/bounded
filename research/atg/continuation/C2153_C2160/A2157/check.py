from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C2145_C2152/A2149/check.py';s=p.read_text().split('def family(')[0]
hull=''' hullmemo={};memo={};maps={};width=0
 def hull(z):
  if z in hullmemo:return hullmemo[z]
  if z.base is not None:a,L=z.base,z.K
  elif z.kind=='sum':
   (a,L,_),(b,M,_)=map(hull,z.kids);a=a^b;L=dimbasis(list(L)+list(M))
  else:
   hs=[hull(c) for c in z.kids];a=hs[0][0];L=dimbasis([v for b,U,J in hs for v in list(U)+[b^a]])
  K=list(z.K);J=[]
  for v in L:
   if not inspan(K+J,v):J.append(v)
  assert len(K)+len(J)==len(L)
  hullmemo[z]=(a,L,tuple(J));return hullmemo[z]
 def coord(z,v):
  a,L,J=hull(z);return split(z.K+J,v)>>len(z.K)
 def rep(z,q):
  a,L,J=hull(z);return a^xs(v for i,v in enumerate(J) if q>>i&1)
 def support(z):
  nonlocal width
  if z in memo:return memo[z]
  a,L,J=hull(z);w=len(J);width=max(width,w)
  if z.base is not None:S={0}
  elif z.kind=='union':
   S=set();mp={}
   for k,c in enumerate(z.kids):
    V=space(dimbasis(coord(z,v) for v in c.K))
    for q in support(c):
     b=coord(z,rep(c,q)^a)
     for v in V:S.add(b^v);mp[b^v]=(k,q)
   maps[z]=mp
  else:
   A0,B0=z.kids;ap=hull(A0)[0];bp=hull(B0)[0]
   U={coord(z,rep(A0,q)^ap):q for q in support(A0)}
   V={coord(z,rep(B0,q)^bp):q for q in support(B0)}
   S=B.conv(set(U),set(V),1<<w);maps[z]=(U,V);stats[3]+=1
  memo[z]=S;return S
 def pick(z,q):
  if z.base is not None:return rawpick(z,rep(z,q))
  if z.kind=='union':
   k,u=maps[z][q];w=pick(z.kids[k],u);return (raw(w),k,w)
  a,b=z.kids;U,V=maps[z];u=next(x for x in U if x^q in V);wa,wb=pick(a,U[u]),pick(b,V[u^q]);return (raw(wa)^raw(wb),wa,wb)
'''
hull=hull.replace('w=pick(z.kids[k],u);return (raw(w),k,w)','w=pick(z.kids[k],u);c=z.kids[k];target=rep(z,q);diff=target^raw(w);w=shift(c,w,diff);return (raw(w),k,w)')
start=s.index(' Q=ann(root.K,d);');end=s.index(' def raw(w):',start);s=s[:start]+s[end:]
start=s.index(' memo={}');end=s.index(' def shift(z,w,k):',start);s=s[:start]+hull+s[end:]
start=s.index(' if 0 not in support(root):');s=s[:start]+''' a,L,J=hull(root);globaldelta=d-len(root.K)
 if not inspan(L,a):return None,d,width,stats,globaldelta
 target=coord(root,a)
 if target not in support(root):return None,d,width,stats,globaldelta
 w=pick(root,target);assert inspan(root.K,raw(w))
 if force and root.K and raw(w)==0:w=shift(root,w,root.K[0])
 stats[5]=int(raw(w)!=0);w=shift(root,w,raw(w));assert raw(w)==0
 x=B.solve(collect(root,w));assert x is not None and all(any(parity(x&v)==b for v,b in c) for c in C)
 return x,d,width,stats,globaldelta
'''
s=s.replace('if root is None:return None,d,d,stats','if root is None:return None,d,0,stats,d')
D={'__file__':str(p.resolve())};exec(s,D)
def mixed(m,bad):
 C=[[(1,0)]]
 for x,y in [(2,4),(8,16)]:C.extend([[(x,0),(1,1)],[(y,0),(1,1)]])
 C.append([(6,1 if bad else 0),(24,1),(1,1)])
 for i in range(m):
  x=1<<(2*i+5);y=x<<1;C.extend([[(x,0),(1,1)],[(y,0),(1,1)],[(x^y,0),(1,1)]])
 return C
for m in (2,8,32):
 for b in (0,1):
  C=mixed(m,b);z=D['solveq'](2*m+5,C,True);print('mixed',m,b,z,flush=True);assert (z[0] is None)==bool(b) and z[1]==m+2 and z[2]<=2 and z[4]==m+2
r=D['random'].Random(2157);tot=[0]*6;counts=[0,0,0]
for j in range(200):
 n=4;C=[[(r.randrange(16),r.randrange(2)) for _ in range(r.randrange(0,4))] for _ in range(r.randrange(1,7))]
 z=D['solveq'](n,C,True);truth=any(all(any(D['parity'](x&v)==b for v,b in c) for c in C) for x in range(1<<n));assert truth==(z[0] is not None)
 tot=[a+b for a,b in zip(tot,z[3])];counts[0]+=truth;counts[1]+=z[2]<z[4];counts[2]=max(counts[2],z[2])
print('random',tot,counts)
