from pathlib import Path
import gzip,ef_signed as E
path=Path(__file__).resolve().parent
raw=gzip.decompress((path/'m3-full.raw.gz').read_bytes())
p=gzip.decompress((path/'m3-full.ef.gz').read_bytes())
assert E.check_ef(raw,p)
D=E.N.Decode(p);nodes=D.nat();sz=[]
for _ in range(nodes):
 op=D.nat();xs=[D.nat() for _ in range(E.arity[op])]
 sz.append(1+xs[0].bit_length() if op==2 else 1+sum(sz[j] for j in xs))
nl=D.nat();ext=0;total=0
for _ in range(nl):
 f=D.nat();r=D.nat();D.counted(D.nat);total+=sz[f]
 if r==100:D.nat();D.lit();D.lit();ext+=1
 else:
  for _ in E.vars_rule(r):D.nat()
terminal=D.nat();assert D.done()
print('PASS stored actual marked EF fixture, raw bits',len(raw),'proof bits',len(p),'formula DAG nodes',nodes,'Frege lines',nl,'extensions',ext,'paid ordinary expanded formula size',total,'terminal',terminal)
