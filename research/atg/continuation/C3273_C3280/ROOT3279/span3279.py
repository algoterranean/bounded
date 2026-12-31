"""GF2 weighted layered matrix-product equivalence, with real address witness.
Matrices represented by rows of binary bitsets; explicit finite alphabet.
"""
from itertools import product
from random import Random
from dual import A,P

def step(v,rows):
    z=0
    for i,r in enumerate(rows):
        if (v>>i)&1:z^=r
    return z

def basis_add(piv,v):
    w=v
    while w:
        ix=w.bit_length()-1
        if ix in piv:w^=piv[ix]
        else:piv[ix]=w;return True
    return False

def evaluate(initial,layers,final,word):
    v=initial
    for layer,key in zip(layers,word):v=step(v,layer[key])
    return (v&final).bit_count()&1

def mismatch(initial,layers,final,alphabet):
    """At each layer retain independent ACTUAL prefix rows, not only sums.
    Returns an actual address word or None iff the candidate difference zero.
    """
    prev=[(initial,())] if initial else []
    for layer in layers:
        piv={};nxt=[]
        for row,pre in prev:
            for key in alphabet:
                r=step(row,layer[key])
                if basis_add(piv,r):nxt.append((r,pre+(key,)))
        prev=nxt
    return next((pre for row,pre in prev if (row&final).bit_count()&1),None)

def checked_mismatch(initial,layers,final,alphabet,widths):
    """Reject malformed explicit dimensions before invoking linear algebra."""
    if len(widths)!=len(layers)+1 or not alphabet or len(set(alphabet))!=len(alphabet):
        raise ValueError('invalid alphabet/dimensions')
    if any(type(w) is not int or w<1 for w in widths):
        raise ValueError('nonpositive width')
    if type(initial) is not int or initial<0 or initial.bit_length()>widths[0]:
        raise ValueError('invalid initial row')
    if type(final) is not int or final<0 or final.bit_length()>widths[-1]:
        raise ValueError('invalid final column')
    expected=set(alphabet)
    for i,layer in enumerate(layers):
        if set(layer)!=expected:raise ValueError('missing letter')
        for rows in layer.values():
            if len(rows)!=widths[i] or any(type(r) is not int or r<0 or r.bit_length()>widths[i+1] for r in rows):
                raise ValueError('invalid row shape')
    return mismatch(initial,layers,final,alphabet)

def canonical_plus_first(canonical,j,extra=None):
    """Canonical scalar product plus optional singleton word indicator.
    An indicator uses a second scalar track; no general compact circuit claim.
    """
    alphabet=tuple(canonical)
    layers=[]
    for r in range(j):
        layers.append({a:(canonical[a],2*int(extra is not None and a==extra[r])) for a in alphabet})
    return 3,layers,3

if __name__=='__main__':
    # Real ST first-mode canonical factor letters, small actual core.
    R=A.ST.compile_system([('const',0,0,None)])
    factors=P.unpack(R.witness({0:0},A.mul2),R.dim)
    a,b,c=R.dim;alphabet=tuple(product(range(len(factors)),range(a)))
    can={(t,x):factors[t][0][x]for t,x in alphabet}
    rng=Random(3280)
    # Difference of two equal canonical tensor trains via XOR of both tracks.
    j=31;layers=[{a:(can[a],2*can[a])for a in alphabet} for _ in range(j)]
    assert checked_mismatch(3,layers,3,alphabet,[2]*(j+1)) is None
    # Actual deep mixed-radix address, arbitrary one-bit mutation indicator.
    target=tuple(rng.choice(alphabet)for _ in range(j))
    # candidate=canonical XOR indicator; subtract canonical via two cancelling
    # canonical tracks and one singleton track. Exact checker sees difference.
    delta=[{a:(can[a],2*int(a==target[r]),4*can[a])for a in alphabet}for r in range(j)]
    assert checked_mismatch(7,delta,7,alphabet,[3]*(j+1))==target
    # Exact arbitrary matrix product difference tests, exhaustive on j=2.
    trials=24
    for t in range(trials):
        j=2;layers=[{a:tuple(rng.randrange(8)for _ in range(3))for a in alphabet}for _ in range(j)]
        ini=rng.randrange(8);fin=rng.randrange(8)
        w=checked_mismatch(ini,layers,fin,alphabet,[3]*3)
        anyw=next((v for v in product(alphabet,repeat=j)if evaluate(ini,layers,fin,v)),None)
        assert (w is None)==(anyw is None)
        if w is not None:assert evaluate(ini,layers,fin,w)
    try:checked_mismatch(3,delta,7,alphabet,[2]*(len(delta)+1));raise AssertionError
    except ValueError:pass
    print('matrix-product equality controls actual ST alphabet',len(alphabet),
          'j31 exact canonical equality+singleton mismatch',2,
          'random width3 exhaustive tests',trials,'malformed dimension reject',1)
