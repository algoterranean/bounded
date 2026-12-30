from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2137_C2144/Z2139'))
from packet import solve_moment,records,clauses,mask,pack,car
def sl(w,p,j):return (p>>(w*j))&((1<<w)-1)
def bit(a,i):return a>>i&1
def sat(m,a):return any(bit(m,j) and bit(a,j//2)==j%2 for j in range(m.bit_length()))
p=base/'C2033_C2040/G2036/replay_export.py';d={'__file__':str(p),'__name__':'z2187_actual'}
exec(p.read_text().split('codes=[parse')[0],d)
cut=d['parse'](Path('/tmp/Z2187-cut-code.txt').read_text());ev=d['ev']
codes=[d['parse'](s) for s in Path('/tmp/Z2155-builder-codes.txt').read_text().splitlines()]
checks=0
for q in range(64):
 for s in range(9):
  b=ev(cut,(q,s));assert b==(1<<min(s,q.bit_length()))-1;checks+=1
print('actual formed Cut arbitrary q and s',checks)
tests=[(1,[[(1,0)],[(1,1)]],0),(2,[[(1,0)],[(2,0)],[(3,1)]],1),(4,[[(1,0),(2,0)],[(1,0)],[(2,0)],[(4,0),(8,0)],[(4,0)],[(8,0)],[(5,1),(10,1)]],2)]
for n,C,t in tests:
 result,A,g,st=solve_moment(n,C,t);assert result=='no'
 P=A.P;old=list(P.base);oldW=A.A.initial_width;newW=A.A.next-1;rec=records(A)
 plan=[];meta=[0]*(4*len(old));new=[];kinds=['raw']*len(old)
 for v in range(oldW+1,newW+1):
  k,x,y=rec[v];plan += [{'zero':0,'one':1,'and':2,'xor':3}[k],max(0,x-1),max(0,y-1)]
  s=v-oldW
  for j,cc in enumerate(clauses(k,x,y,v)):
   new.append(cc);meta += [s,max(0,x-1),max(0,y-1),v-1]
   kinds.append(k if k in ('zero','one') else j+(0 if k=='and' else 3))
 assert set(new)==set(P.defs)
 masks=[mask(c) for c in old+new];pw=max(1,*(x.bit_length() for x in plan));pp=pack(plan,pw)
 iw=max(1,*(x.bit_length() for x in meta));ip=pack(meta,iw)
 w=max(1,*(x.bit_length() for x in masks));bp=pack(masks,w);k=newW-oldW
 cuts={s:ev(cut,(car(k),s)) for s in range(k+1)}
 assert all(b.bit_length()==s for s,b in cuts.items())
 count=rows=raw=direct=0
 for a in range(1<<oldW):
  H=[a]
  for j in range(k):
   tag,x,y=(sl(pw,pp,3*j+l) for l in range(3));r=H[-1]
   v=[0,1,bit(r,x)&bit(r,y),bit(r,x)^bit(r,y)][tag];H.append(r+(v<<(oldW+j)))
  B=H[-1]
  if n==1 or n==2 and a==0:
   assert ev(codes[0],(car(k),car(oldW),a,car(pw),pp))==B;direct+=1
   for s in range(k+1):
    assert ev(codes[0],(cuts[s],car(oldW),a,car(pw),pp))==H[s];direct+=1
  for i,kind in enumerate(kinds):
   m=sl(w,bp,i)
   if kind=='raw':
    assert m==mask(old[i]);
    if sat(m,a):
     assert sat(m,B) and all(l//2<oldW for l in range(m.bit_length()) if bit(m,l));raw+=1
    continue
   s=sl(iw,ip,4*i);assert 1<=s<=k
   j=(cuts[s]>>1).bit_length();assert j==s-1
   tag,x,y=(sl(pw,pp,3*j+l) for l in range(3));z=oldW+j
   assert [x,y,z]==[sl(iw,ip,4*i+l) for l in range(1,4)]
   if kind in ('zero','one'):
    e=int(kind=='one');assert tag==e and bit(m,2*z+e) and bit(B,z)==e
   else:
    assert x<z and y<z and tag==(2 if kind<3 else 3)
    ls=[[(x,0),(y,0),(z,1)],[(x,1),(z,0)],[(y,1),(z,0)],[(x,1),(y,1),(z,0)],[(x,1),(y,0),(z,1)],[(x,0),(y,1),(z,1)],[(x,0),(y,0),(z,0)]][kind]
    assert all(bit(m,2*v+e) for v,e in ls)
    assert bit(B,z)==(bit(B,x)&bit(B,y) if kind<3 else bit(B,x)^bit(B,y))
   assert sat(m,B);rows+=1
  assert not all(sat(m,B) for m in masks);count+=1
 print('historical source',n,'paid gates',k,'all old assignments',count,'actual Cuts',len(cuts),'actual E calls',direct,'structural generated rows',rows,'satisfied old rows',raw)
