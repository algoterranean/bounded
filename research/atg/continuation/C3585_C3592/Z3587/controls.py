"""Actual fixed O row skip read phases, literal paired destination and action tokens."""
from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N,I
O=Full()
assert (O.q,(O.q+1).bit_length())==(2202,12)
rid=lambda z: O.ids[('run',z)]
checks=plans=0
# Every real skip block (36..1) and individual target (35..1) mode.
def check_pair(state,token,dest,move4):
 global checks
 u,v=divmod(token,2)
 for a,w in product(range(4),product(range(3),repeat=5)):
  if w[3]!=u:continue
  r=O.row(state,a,w)
  assert r.actions==w+(1,)+(1,1,1,2,1)
  m=r.dest
  ww=w[:3]+(v,)+w[4:]
  r=O.row(m,a,ww)
  assert r.dest==dest and r.actions==ww+(1,)+(1,1,1,2,move4)
  checks+=2
for why,maxleft in [('block',36),('target',35)]:
 for left in range(1,maxleft+1):
  plans+=1
  ts=rid(I.skip(why,left));ds=rid(I.read(('skipdest',why,left)))
  acts=[rid(I.read(('skipact',why,left,i))) for i in range(6)]
  end=rid(I.skip(why,left-1)) if left>1 else rid(('statecheck',)) if why=='block' else rid(I.selected())
  for tag in range(3):check_pair(ts,tag,ds,1)
  check_pair(ds,1,ds,1);check_pair(ds,2,acts[0],1)
  for j in range(6):
   for tok in range(3):check_pair(acts[j],tok,acts[j+1] if j<5 else end,2 if (j==5 and left==1 and why=='block') else 1)
# Actual full original-row skips on real expanded historical two-work code.
cases=steps=rows=strokes=actions=echoes=0
F=N.encode_formula([[(0,1)]])
for q,mode in product(range(1,5),range(3)):
 rs=[N.Row((s+a+sum(w)+mode)%(q+2),tuple((s+a+sum(w)+mode+i)%3 for i in range(6)))
     for s,a,w in product(range(q),range(4),product(range(3),repeat=2))]
 E=N.serialize(rs,q,2);code=I.expanded(E)
 starts=[1];tokens=[]
 for r in rs:
  tag=0 if r.dest<q else 1 if r.dest==q else 2
  d=r.dest if tag==0 else 0
  ts=[tag]+[1]*d+[2]+list(r.actions)
  tokens.append(ts);starts.append(starts[-1]+2*len(ts))
 assert starts[-1]==len(code)
 for why,left,offset,ip in product(('block','target'),(1,2,7,19,35,36),(0,1),(0,1,len(F)+1)):
  if why=='target' and left==36 or offset+left>len(rs):continue
  M=N.Machine(F,5,O.q,O.row);M.s=rid(I.skip(why,left));M.h=ip
  H=[2,1,2,starts[offset],7];M.head=H[:]
  T=[{2:1},{1:2},{0:2,1:1},dict(enumerate(code))|{len(code):2},{5:2,6:1,7:1,8:0}]
  M.tapes=[dict(t) for t in T]
  nz=lambda t:{i:v for i,v in t.items() if v}
  end=rid(('statecheck',)) if why=='block' else rid(I.selected())
  expected=starts[offset+left]-starts[offset]
  while M.s!=end:
   assert M.h==ip and M.head[:3]==H[:3] and M.head[4]==7
   assert M.head[3]==starts[offset]+M.t
   assert all(nz(t)==nz(t0) for t,t0 in zip(M.tapes,T));echoes+=1
   M.step();assert M.t<=expected
  assert M.t==expected and M.head==[2,1,2,starts[offset+left],8 if why=='block' else 7]
  assert all(nz(t)==nz(t0) for t,t0 in zip(M.tapes,T))
  cases+=1;steps+=M.t;rows+=left;actions+=6*left;strokes+=sum(len(ts)-8 for ts in tokens[offset:offset+left])
print("exact real skip plans",plans,"finite historical row checks",checks,"prepared skip cases",cases,"actual source rows skipped",rows,"unary destination tokens",strokes,"action tokens",actions,"physical echo snapshots",echoes,"native transitions",steps)
# Independent actual state map in the Lean source, if included.
import ast,re
P=Path(__file__).with_name('HistoricalSkip3587.lean')
if P.exists():
 table=ast.literal_eval(re.search(r'blockPlanIds3587:List \(List Nat\):=(\[\[.*?\]\])',P.read_text()).group(1))
 assert len(table)==36
 for left,ids in enumerate(table,1):
  assert ids==[rid(I.skip('block',left)),rid(I.read(('skipdest','block',left)))]+[rid(I.read(('skipact','block',left,j))) for j in range(6)]
 for left in range(1,36):
  assert [n+left for n in [235,352,473,591,711,830,947,1064]]==[rid(I.skip('target',left)),rid(I.read(('skipdest','target',left)))]+[rid(I.read(('skipact','target',left,j))) for j in range(6)]
 print('exact Lean state map entries',8*71)
