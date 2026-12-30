from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2137_C2144/Z2139'))
from packet import solve_moment,prepare,records,clauses,mask,pack,car
def sl(w,p,j):return (p>>(w*j))&((1<<w)-1)
def bit(a,i):return a>>i&1
def sat(m,a):return any(bit(m,j) and bit(a,j//2)==j%2 for j in range(m.bit_length()))
p=base/'C2033_C2040/G2036/replay_export.py';d={'__file__':str(p),'__name__':'z2155_actual'}
exec(p.read_text().split('codes=[parse')[0],d)
codes=[d['parse'](s) for s in Path('/tmp/Z2155-builder-codes.txt').read_text().splitlines()]
ev=d['ev']
tests=[(1,[[(1,0)],[(1,1)]],0),(2,[[(1,0)],[(2,0)],[(3,1)]],1),(4,[[(1,0),(2,0)],[(1,0)],[(2,0)],[(4,0),(8,0)],[(4,0)],[(8,0)],[(5,1),(10,1)]],2)]
for n,C,t in tests:
 z,A,g,st=solve_moment(n,C,t);assert z=='no'
 P=A.P;old=list(P.base);oldW=A.A.initial_width;newW=A.A.next-1;rec=records(A)
 plan=[];meta=[0]*(4*len(old));new=[];kinds=['raw']*len(old)
 for v in range(oldW+1,newW+1):
  k,x,y=rec[v]
  plan += [{'zero':0,'one':1,'and':2,'xor':3}[k],max(0,x-1),max(0,y-1)]
  s=v-oldW
  for j,cc in enumerate(clauses(k,x,y,v)):
   new.append(cc);meta += [s,max(0,x-1),max(0,y-1),v-1]
   kinds.append(k if k in ('zero','one') else j+(0 if k=='and' else 3))
 assert set(new)==set(P.defs)
 masks=[mask(c) for c in old+new]
 pw=max(1,*(x.bit_length() for x in plan));pp=pack(plan,pw)
 iw=max(1,*(x.bit_length() for x in meta));ip=pack(meta,iw)
 w=max(1,*(x.bit_length() for x in masks));bp=pack(masks,w)
 k=newW-oldW
 births=[0]*oldW+list(range(1,k+1));bw=max(1,*(j.bit_length() for j in births));birthPack=pack(births,bw)
 assert [sl(bw,birthPack,i) for i in range(newW)]==births
 count=direct=stepbits=chronocases=0
 for a in range(1<<oldW):
  H=[a]
  for j in range(k):
   t0,x,y=(sl(pw,pp,3*j+l) for l in range(3))
   prior=H[-1];v=(0 if t0==0 else 1 if t0==1 else bit(prior,x)&bit(prior,y) if t0==2 else bit(prior,x)^bit(prior,y))
   nxt=prior|(v<<(oldW+j));assert nxt<1<<(oldW+j+1)
   H.append(nxt)
   for i in range(oldW+j):assert sl(bw,birthPack,i)<=j and bit(prior,i)==bit(nxt,i);stepbits+=1
  hp=pack(H,newW)
  assert all(sl(newW,hp,j)==H[j] for j in range(k+1))
  if n==1 or n==2 and a==0:
   assert ev(codes[0],(car(k),car(oldW),a,car(pw),pp))==H[-1]
   assert ev(codes[1],(car(k),car(newW),car(oldW),a,car(pw),pp))==hp
   direct+=2
  for j,kind in enumerate(kinds):
   m=sl(w,bp,j);assert m==masks[j]
   s,x,y,z=(sl(iw,ip,4*j+l) for l in range(4))
   if kind=='raw':
    assert m==mask(old[j])
    if sat(m,a):
     for l in range(m.bit_length()):
      if bit(m,l):assert sl(bw,birthPack,l//2)==0 and bit(a,l//2)==bit(H[-1],l//2)
     assert sat(m,H[-1]);chronocases+=1
   else:
    assert 1<=s<=k and z==oldW+s-1 and sl(bw,birthPack,z)==s
    zs=H[s]
    assert all(bit(H[v],z)==bit(zs,z) for v in range(s,k+1))
    if kind in ('zero','one'):
     assert bit(zs,z)==int(kind=='one') and bit(m,2*z+int(kind=='one'))
    else:
     assert x<z and y<z and sl(bw,birthPack,x)<s and sl(bw,birthPack,y)<s
     assert bit(zs,z)==(bit(zs,x)&bit(zs,y) if kind<3 else bit(zs,x)^bit(zs,y))
     assert all(bit(H[v],x)==bit(zs,x) and bit(H[v],y)==bit(zs,y) for v in range(s,k+1))
     ls=[[(x,0),(y,0),(z,1)],[(x,1),(z,0)],[(y,1),(z,0)],
         [(x,1),(y,1),(z,0)],[(x,1),(y,0),(z,1)],[(x,0),(y,1),(z,1)],[(x,0),(y,0),(z,0)]][kind]
     assert all(bit(m,2*v+e) for v,e in ls)
    assert sat(m,H[-1]);chronocases+=1
  assert not all(sat(m,H[-1]) for m in masks)
  count+=1
 print('actual moment fresh plan',n,'degree',t,'base',len(masks),'gates',k,'old assignments',count,'intrinsic builder/history calls',direct,
       'local preserved bits',stepbits,'chrono satisfied cases',chronocases,'plan/meta/birth fields',len(plan),len(meta),len(births))
