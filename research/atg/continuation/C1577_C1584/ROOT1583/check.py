from itertools import product
import random,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,parse,width,verify,mark
R=random.Random(1583)
covers=routes=negative=bad=0
for n in range(1,7):
  for _ in range(50):
    clauses=[tuple((R.randrange(n),R.randrange(2)) for _ in range(R.randrange(1,4))) for j in range(R.randrange(0,8))]
    clauses.append(((n-1,0),(n-1,1))) # exact width
    A=encode(tuple(clauses))
    # A complete decision tree on a selected prefix; leaf K is A conjoined with selected branch.
    bits=R.sample(range(n),R.randrange(1,min(n,3)+1))
    leaves={b:encode(tuple(clauses+[((j,x),) for j,x in zip(bits,b)])) for b in product((0,1),repeat=len(bits))}
    good={k:False for k in leaves}; goodA=False
    for x in product((0,1),repeat=n):
        a=mark(x); branch=tuple(x[j] for j in bits)
        old=verify(A,a); actual=verify(leaves[branch],a)
        assert old==actual
        if old:
            goodA=True;good[branch]=True;routes+=1
            # Incorrect leaf selection flips one guarded bit.
            wrong=(1-branch[0],)+branch[1:]
            assert not verify(leaves[wrong],a);bad+=1
    assert goodA==any(good.values())
    if not any(good.values()): assert not goodA; negative+=1
    covers+=1
# Abstract sound proof-search: no proof accepted on SAT, true negative may lack short proofs.
escape=0
for sat,cert,eligible in product((False,True),repeat=3):
    if cert and sat:continue
    if eligible and not cert:continue
    no=eligible
    # All NO with sound proof and all genuine-SAT YES have a passing reply.
    passes=no or sat
    if not passes:
        assert not no and not sat and not eligible;escape+=1
budget=0
for d in [256,512,1024,4096,10000]:
    for L in [0,1,2,5,31,256,4096,65536]:
        h=d*((L+2).bit_length()-1)//24
        # Conservative actual physical overhead model: verifier/search polynomial times 2^(3(h+1)).
        assert 16*(d+L+2)**4*(1<<(3*(h+1))) <= (L+2)**d
        budget+=1
print('fresh cover controls',covers,'genuine witness routes',routes,'all-negative covers',negative,
      'incorrect leaf rejects',bad,'proof-search escape cases',escape,'exact clock budgets',budget)
