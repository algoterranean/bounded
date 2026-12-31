from signed3263 import *
from itertools import product
sys.path.insert(0,str(R/'C3217_C3224/D3218'))
from rank_sat import Reduction
from native_prefix import parse_raw
# Native immediate negative ER proof for a generated scalar rank=0 CNF
# with literal contradictory output units. The proof checker is actual ER.
r=Reduction((1,),(1,1,1),0,0b11)
cs=parse_raw(tuple(r.raw)+(1,))
i,j=next((i,j)for i,C in enumerate(cs)for j,D in enumerate(cs)if len(C)==1 and D==frozenset(-x for x in C)and next(iter(C))>0)
p=next(iter(cs[i]))
pi=encode_proof([['s',i,j,p,[]]],len(cs))
assert check_core(r,signed_neg(pi)) and not check_core(r,signed_pos(()))
assert not check_core(r,signed_neg(pi[:-1])) and not check_core(r,signed_neg(()))
# Actual scalar positive tensor: verify all literal binary factor assignments.
v=Reduction((1,),(1,1,1),1,0b11)
count=0
for w in product((0,1),repeat=3):
    assert check_core(v,signed_pos(w))==v.cp(w)
    count+=1
assert not check_core(v,signed_neg(pi)) # proof has wrong input clauses
assert check((),signed_neg(()),2,1)
assert not check((),signed_pos(()),2,1)
print('actual rank→CNF negative raw/proof bits',len(r.raw)+1,len(pi),'scalar CP choices',count,'malformed/polarity rejects',5)
