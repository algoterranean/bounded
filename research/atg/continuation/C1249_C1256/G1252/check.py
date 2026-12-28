"""Reconstruction of toy exact timer and length-only witness controls."""
from pathlib import Path
from itertools import product
import sys, random
sys.dont_write_bytecode=True
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C1241_C1248'/'A1242'));sys.path.insert(0,str(base/'C1201'))
from clock_native import compiler,counter_pred
from native_wrapper1130 import Machine,serialize,parse,scan_index,raw_verify,encode_formula,width
R=random.Random(1252)
def bits(x,ell):return tuple((x>>i)&1 for i in range(ell))
def delayed(ell,y,mask,fuel,p=6):
    cap=min(1<<ell,(fuel+2)**p)
    for x in range(cap):
        if x^mask==y:return bits(x,ell)
    return ()
def trace_len(q,n,tau):return (q+2)*width(q)+(tau+1)*(q+2+n+2+15*(tau+1))+1
controls=0;runs=0
for ell in range(3,10):
  H=1<<((ell+2)//3);q,rule,L=compiler(H,0)
  for _ in range(7):
    x=R.randrange(1<<ell);mask=R.randrange(1<<ell);y=x^mask
    F=encode_formula([((i,bool(b)),) for i,b in enumerate(bits(y^mask,ell))]);assert not raw_verify(F,())
    m=Machine(F,5,q,rule);pre=2*L+3;C=2*L+3
    for _s in range(pre):m.step()
    for t in range(H*C+1):
      head,b=counter_pred(H,L,t);assert m.head[4]==head
      assert [m.tapes[4].get(i,0) for i in range(1,L+1)]==b
      assert all(not tape for tape in m.tapes[:4]) or all(all(v==0 for v in tape.values()) for tape in m.tapes[:4])
      controls+=1
      if t<H*C:m.step()
    assert m.s==q+1 and m.t==pre+H*C
    ell_z=trace_len(q,len(F),m.t);w=delayed(ell,y,mask,ell_z);assert ell_z>=H and raw_verify(F,w)
    assert w==delayed(ell,y,mask,ell_z);runs+=1
print(f'{runs} actual timer-NO runs with genuine raw-verifying later fuel-only witnesses; {controls} physical counter/frozen-tape controls.')
H=3;q,rule,L=compiler(H,0)
rows=[rule(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5)]
code=serialize(rows,q,5);parsed=parse(code,5);assert parsed and parsed[0]==q and parsed[1]==tuple(rows)
m=Machine((0,1),5,q,lambda s,a,w:parsed[1][scan_index(s,a,w)])
assert m.run(100)==q+1 and m.t==(2*L+3)*(H+1)
print(f'{len(rows)} actual serialized rows in pure-timer replay.')
