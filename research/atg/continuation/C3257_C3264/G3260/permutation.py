"""Exact rank-verifier assignment order information in genuine Q records."""
from pathlib import Path
import sys
from itertools import product,permutations
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C3217_C3224'/'D3218'))
sys.path.insert(0,str(D/'C3241_C3248'/'G3244'))
from rank_sat import Reduction
from source3244 import *
E,ep=carrier((),());checks=0
for s in (2,3):
 T=tuple(int(i==j==k)for i,j,k in product(range(s),repeat=3))
 R=Reduction(T,(s,s,s),s,0b11)
 terms=[tuple(int(i==j)for i in range(s))*3 for j in range(s)]
 assignment_set=set();key_set=set();record_fields=None
 # Fixed trivial unique source Val projection (the large actual rank-lift
 # theorem separately gives this for unique source F via ROOT3255).
 original=raw([[(0,1)]]);proj=(1,)
 assert N.raw_verify(original,proj)and not N.raw_verify(original,(0,))
 for perm in permutations(range(s)):
    w=sum((terms[j]for j in perm),());assert R.cp(w)
    a=R.up(w);assert R.down(a)==w
    z,ok=real_reply(E,ep,1,tuple(R.raw),a);assert ok
    ff=O.fields(z);assert O.unmark(ff[4])==bytearray(a)
    if record_fields is None:record_fields=ff[:4]
    assert ff[:4]==record_fields # exact chronological/degree/status fields
    assignment_set.add(tuple(a))
    # Actual raw query encoder reads only actual prior assignment word;
    # distinct ordered factors yield distinct literal next queries.
    selected=tuple(O.unmark(ff[4])[:len(w)])
    Fnext=raw([[(i,v)]for i,v in enumerate(selected)])
    key_set.add(Fnext);assert N.raw_verify(Fnext,selected)
    checks+=1
 print('actual diagonal CP permutation',s,'same trace/status/clock, distinct assignments',len(assignment_set),'distinct next raw keys',len(key_set),'raw bits',len(R.raw),'Q bits',len(z),flush=True)
 assert len(assignment_set)==len(key_set)==len(list(permutations(range(s))))
print('total actual rank-verifier Q',checks,flush=True)
