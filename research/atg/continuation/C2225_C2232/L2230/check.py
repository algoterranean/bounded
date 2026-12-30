from pathlib import Path
from itertools import product
root=Path(__file__).resolve().parents[2]
src=root/'C2217_C2224/L2222/check.py'
# Reuse exact historical Q/Val, parser, and real paid direct records.
s=src.read_text().split('# Exact finite chain-ring generators')[0]
s=s.replace("invalid_varying=0;tables=[]","invalid_varying=0;tables=[]; diagnostic=[]")
s=s.replace("assert len(accepted)==2+2*t and 1 in accepted and 2 in accepted","assert len(accepted)==2+2*t and 1 in accepted and 2 in accepted\n   if 3 in accepted: diagnostic.append((T,m,F,w,raw,accepted[3]))")
env={'__file__':str(src)}
exec(s,env)
Q,N=env['Q'],env['N']; tables=env['tables']; d=env['diagnostic']
# Row owns proposed complete x=3 genuine record; it checks all raw/Q fields,
# extracts the input witness. Column owns the independently queried real w.
# Public row messages: 1 (=valid local packet), then each witness bit.
# Column responds equality bit; first mismatch halts, otherwise accept.
def run(F,w,packet,cap):
 T,m,Fp,wp,raw,z=packet
 if F!=Fp:return None
 assert Q.qcheck(env['E'],env['u'],Q.mark(raw),b'',z,env['ep'])
 a=tuple(Q.unmark(Q.fields(z)[-1])); assert a[:3*T]==tuple(F) and a[3*T:3*T+m]==wp
 assert env['intbits'](a[3*T+m:3*T+m+3])==3
 p=[1]
 for i,b in enumerate(wp):
  p.extend((b,int(b==w[i])))
  if b!=w[i]:return None
 return tuple(p) if len(p)<=cap else None
checks=rects=counts=0
for table in tables:
 rows,W,V,*_=table
 own=[x for x in d if x[1]==len(W[0]) and x[2] in rows]
 for cap in range(0,2*len(W[0])+3):
  tr={run(F,w,z,cap) for F,w,z in product(rows,W,own)}-{None}
  for trc in tr:
   left=lambda F,z: z[2]==F and tuple([1]+[b for bit in z[3] for b in (bit,1)])==trc
   right=lambda w: tuple([1]+[b for bit in w for b in (bit,1)])==trc
   for F,w in product(rows,W):
    ct=sum(run(F,w,z,cap)==trc for z in own)
    assert ct==sum(left(F,z) for z in own)*int(right(w));counts+=1
    if ct:assert Q.val(bytes(Q.mark(F)),bytes(Q.mark(w)))
   rects+=1
  for i,F in enumerate(rows):
   for j,w in enumerate(W):
    got=any(run(F,w,z,cap)!=None for z in own)
    assert got==bool(V[i][j] and cap>=1+2*len(w));checks+=1
print('actual adaptive x=3 mode',len(d),'genuine diagnostics',checks,'cap/Val checks',rects,'accepting rectangles',counts,'private product counts')
