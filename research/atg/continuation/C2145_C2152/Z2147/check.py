from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2137_C2144/Z2139'))
from packet import solve_moment,prepare,records,clauses,mask,pack
def sat(c,a):
 return any((c>>j)&1 and ((a>>(j//2))&1)==(j%2) for j in range(c.bit_length()))
def slice_at(w,p,i):return (p>>(w*i))&((1<<w)-1)
def bit(a,i):return a>>i&1
def kind_lits(k,x,y,z):
 return [[(x,0),(y,0),(z,1)],[(x,1),(z,0)],[(y,1),(z,0)],
         [(x,1),(y,1),(z,0)],[(x,1),(y,0),(z,1)],[(x,0),(y,1),(z,1)],[(x,0),(y,0),(z,0)]][k]
path=base/'C2033_C2040/G2036/replay_export.py';nd={'__file__':str(path),'__name__':'z2147_formed'}
exec(path.read_text().split('codes=[parse')[0],nd)
codes=[nd['parse'](l) for l in Path('/tmp/Z2147-codes.txt').read_text().splitlines()]
ev=nd['ev']
tests=[(1,[[(1,0)],[(1,1)]],0),(2,[[(1,0)],[(2,0)],[(3,1)]],1),(4,[[(1,0),(2,0)],[(1,0)],[(2,0)],[(4,0),(8,0)],[(4,0)],[(8,0)],[(5,1),(10,1)]],2)]
for n,C,t in tests:
 z,A,g,st=solve_moment(n,C,t);assert z=='no'
 proof,goal,stats,B,rows,G=prepare(A,g)
 oldW,newW,oldN,oldExtra,canonN,rowN,goalJ,w,cap=stats
 old=B[:oldN];ow=max(1,*(x.bit_length() for x in old));op=pack(old,ow)
 rp=proof[2];meta=[0]*(3*oldN);kinds=['raw']*oldN
 rec=records(A)
 for v in range(oldW+1,newW+1):
  k,x,y=rec[v];cl=clauses(k,x,y,v)
  for j,cc in enumerate(cl):
   meta += [max(0,x-1),max(0,y-1),v-1]
   kinds.append(k if k in ('zero','one') else (j+(0 if k=='and' else 3)))
   assert mask(cc)==B[len(kinds)-1]
 iw=max(1,*(x.bit_length() for x in meta));ip=pack(meta,iw)
 assert len(kinds)==len(B)
 rawSat=freshSat=directSat=allRejected=0
 for a in range(1<<oldW):
  ext=a
  for v in range(oldW+1,newW+1):
   k,x,y=rec[v]
   val=0 if k=='zero' else 1 if k=='one' else bit(ext,x-1)&bit(ext,y-1) if k=='and' else bit(ext,x-1)^bit(ext,y-1)
   ext|=val<<(v-1)
  assert ext&((1<<oldW)-1)==a
  allok=True
  for i,k in enumerate(kinds):
   m=slice_at(w,rp,i);assert m==B[i]
   x,y,z=(slice_at(iw,ip,3*i+j) for j in range(3))
   if k=='raw':
    oldmask=slice_at(ow,op,i);assert oldmask==m
    if sat(oldmask,a):
     # Agreement at every possible actual satisfying variable, hence
     # at the auxiliary witScan's selected satisfying literal.
     for q in range(oldmask.bit_length()):
      if bit(oldmask,q):assert bit(a,q//2)==bit(ext,q//2)
     assert sat(m,ext);rawSat+=1
    else:allok=False
   elif k in ('zero','one'):
    e=int(k=='one');assert bit(ext,z)==e and bit(m,2*z+e)
    assert sat(m,ext);freshSat+=1
   else:
    a0,b0,c0=bit(ext,x),bit(ext,y),bit(ext,z)
    assert c0==(a0&b0 if k<3 else a0^b0)
    ll=kind_lits(k,x,y,z);assert all(bit(m,2*v+e) for v,e in ll)
    assert any(bit(ext,v)==e for v,e in ll) and sat(m,ext);freshSat+=1
   if n==1:
    assert (ev(codes[2],(m,ext))==1)==sat(m,ext);directSat+=1
  assert not allok;allRejected+=1
 print('actual packed moment base',n,t,'rows',len(B),'metadata fields',len(meta),'old assignments',1<<oldW,
       'raw satisfied transfers',rawSat,'fresh gate local certificates',freshSat,'intrinsic satCode',directSat,'global rejected',allRejected)
