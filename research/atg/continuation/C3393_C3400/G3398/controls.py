"""Joint witness-fiber pinning with actual historical Val and native signed Q."""
import itertools,sys,importlib.util
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C2001_C2008/G2004/packed_q.py'
s=importlib.util.spec_from_file_location('pq3398',p);Q=importlib.util.module_from_spec(s);sys.modules[s.name]=Q;s.loader.exec_module(Q)
N=Q.N
E=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*N.SCAN_D,1,5)
pa=N.parse(E,5)
def yes_records(F,words):
 M=N.Machine(F,5,1,lambda z,a,w:pa[1][N.scan_index(z,a,w)])
 h=[Q.snap(M)];M.step();h.append(Q.snap(M))
 out={}
 for w in words:
  assert N.raw_verify(F,w)
  rec=Q.build(E,F,h,2,w)
  assert Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(()),rec,pa)
  out[w]=rec
 return out
qchecks=prefixes=joint=images=independent_fail=repeat=0
for n in range(2,8):
 F0=N.encode_formula([[(j,True),(j,False)] for j in range(n)])
 taut=N.encode_formula([[(0,True),(0,False)]])
 F1=F0+taut
 F2=F0+taut+taut
 words=list(itertools.product(range(2),repeat=n))
 R0=yes_records(F0,words);R1=yes_records(F1,words);R2=yes_records(F2,words)
 qchecks+=3*len(words)
 # Read actual separately supplied assignments from genuine Q; all other
 # physical fields remain fixed. First choice needs odd parity.
 def read(rec):return tuple(Q.unmark(rec.assignment))
 def g2(rec):return F1 if sum(read(rec))%2 else F2
 def g3(a,b):return F0 if read(a)[0]!=read(b)[0] else F2
 # Canonical query order by length then lex, exact raw bytes.
 key=lambda f:(len(f),f)
 image2={g2(r) for r in R0.values()};assert image2=={F1,F2}
 p2=min(image2,key=key);assert p2==F1;images+=len(image2)
 fiber1=[u for u,r in R0.items() if g2(r)==p2]
 assert len(fiber1)==len(words)//2;prefixes+=len(fiber1)
 fiber2=list(itertools.product(fiber1,words));joint+=len(fiber2)
 image3={g3(R0[u],R1[v]) for u,v in fiber2};assert image3=={F0,F2}
 p3=min(image3,key=key);assert p3==F0;images+=len(image3)
 retained=[(u,v) for u,v in fiber2 if g3(R0[u],R1[v])==p3]
 assert len(retained)==len(fiber2)//2
 # Independent minima violate the selected third query; a joint witness exists.
 assert g3(R0[min(fiber1)],R1[min(words)])!=p3;independent_fail+=1
 u,v=min(retained)
 assert g2(R0[u])==F1 and g3(R0[u],R1[v])==F0
 # Repeated exact raw query reuses the very same positive Q packet.
 assert Q.check_q(E,Q.mark(F0),Q.mark((1,1)),Q.mark(words[-1]),R0[u],pa)
 repeat+=1
print('actual Q packets',qchecks,'pinned first fibers',prefixes,'joint candidate tuples',joint,'distinct query images',images,'independent minima failures',independent_fail,'coherent repeated Q',repeat)
