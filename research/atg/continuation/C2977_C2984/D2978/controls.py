"""Exact finite two-block decoder, union of actual raw challenge pairs,
and historical physical terminal Q. Not a general compiler."""
from pathlib import Path
from itertools import product
P=Path(__file__).resolve().parents[2]/'C2929_C2936/G2932/controls.py'
ctx={'__file__':str(P)}
exec(P.read_text().split('# Two-copy actual source relation')[0],ctx)
N,Q,packet,legal=(ctx[k] for k in ('N','Q','packet','legal'))
ctx['code'],ctx['parsed']=ctx['literal_code']((0,0))
# Both raw keys are satisfiable; different first orientation is literal.
positive=N.encode_formula([[(0,True),(0,False)],[(0,True)]])
negative=N.encode_formula([[(0,False),(0,True)],[(0,True)]])
assert tuple(positive)!=tuple(negative)
assert N.raw_verify(positive,(1,)) and N.raw_verify(negative,(1,))
assert not N.raw_verify(negative,(0,))
calls=leaves=checks=rejects=0
def bits(b):return tuple(product((0,1),repeat=b))
def oracle(label,d,b):
    # EXISTS x FORALL y: x = label and parity(y) agrees with itself
    # exactly iff parity(label) equals the degree's low bit.
    # Finite exact evaluator, no complexity lower bound claimed.
    global calls,leaves
    calls+=1
    result=False
    for x in bits(b):
        branch=True
        for y in bits(b):
            leaves+=1
            branch &= (x==label and (sum(x)+sum(y))%2==(d+sum(y))%2)
        result |= branch
    assert result == (sum(label)%2==d%2)
    return result
for d in (4,5,8,9,16,17):
    for b in (1,2,3,4):
        B=[]
        for label in bits(b):
            yes=oracle(label,d,b)
            # Include multiple equal keys and invalid submissions.
            B.extend([(positive,(int(yes),)),(negative,(0,))])
        mark={}
        for F,w in B:
            if N.raw_verify(F,w):mark.setdefault(tuple(F),w)
        assert tuple(positive) in mark and tuple(negative) not in mark
        # Actual sign fixture uses only orientation, not decoder.
        recs={tuple(positive):packet(positive,mark[tuple(positive)]),
              tuple(negative):packet(negative)}
        # Same literal pair can be memoized; distinct submitted w may differ.
        for F,w in B:
            assert legal(F,recs[tuple(F)],w)
            checks+=1
        # If a label could advertise the genuine negative witness,
        # this fixed fixture's NO reply would be invalid.
        assert not legal(negative,recs[tuple(negative)],(1,))
        rejects+=1
print('decoder calls',calls,'quantifier leaves',leaves,'actual signed Q checks',checks,'out-of-union genuine negative rejects',rejects)
