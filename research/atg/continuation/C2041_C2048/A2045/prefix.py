import sys,itertools
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2017_C2024/D2018'));import transport as T
N=T.N;S,q,rr=T.compile_source(('guard_start',),T.guard_step)
E=N.serialize(tuple(N.Row(1,(0,)*5+(1,)*6) for _ in range(972)),1,5);C=T.TallyPipeline(S,E)
def pre(C,F):
 s=C.initial;h=0;heads=[0]*5;tapes=[{} for _ in range(5)];H=[]
 while True:
  H.append((s,h,tuple(heads),tuple(tuple(sorted((i,x) for i,x in d.items() if x)) for d in tapes)))
  if s[0]=='read1':return H
  a=N.read_input(F,h);w=tuple(d.get(j,0) for d,j in zip(tapes,heads));d,acts=C.row(s,a,w);assert isinstance(d,tuple)
  for j in range(5):tapes[j][heads[j]]=acts[j];heads[j]=N.move(heads[j],acts[6+j])
  h=min(len(F)+1,N.move(h,acts[5]));s=d
  assert len(H)<100000
sk=[(0,1),(1,)];L=sum(map(len,sk))
def run(x):
 z=iter(x);Cs=tuple(tuple((v,next(z)) for v in c) for c in sk);F=N.encode_formula(Cs)
 return pre(C,F)
base=run((0,)*L);one=[run(tuple(int(i==j) for i in range(L))) for j in range(L)]
sd=[{t for t,(a,b) in enumerate(zip(base,h)) if a[0]!=b[0]} for h in one]
assert all(not(a&b) for a,b in itertools.combinations(sd,2))
td=[]
for h in one:
 ds={}
 for t,(a,b) in enumerate(zip(base,h)):
  assert a[1:3]==b[1:3] and a[3][1:]==b[3][1:]
  u=dict(a[3][0]);v=dict(b[3][0])
  for k in u.keys()|v.keys():
   if u.get(k,0)!=v.get(k,0):ds[t,k]=u.get(k,0)^v.get(k,0)
 td.append(ds)
assert all(not(set(a)&set(b)) for a,b in itertools.combinations(td,2))
for x in itertools.product((0,1),repeat=L):
 h=run(x);assert len(h)==len(base)
 for t,(a,b) in enumerate(zip(base,h)):
  assert a[1:3]==b[1:3] and a[3][1:]==b[3][1:]
  z=[j for j in range(L) if x[j] and t in sd[j]]
  assert b[0]==(one[z[0]][t][0] if z else a[0])
  u=dict(a[3][0]);v=dict(b[3][0]);exp=u.copy()
  for j in range(L):
   if x[j]:
    for k in u.keys()|v.keys():
     if (t,k) in td[j]:exp[k]=exp.get(k,0)^td[j][t,k]
  assert {k:v for k,v in exp.items() if v}==v
print('exact symbolic wrapper prefix checks',2**L,'steps each',len(base)-1,'state variation counts',[len(s) for s in sd],'output variation counts',[len(s) for s in td])
