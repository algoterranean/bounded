"""Actual historical toy batch receipts and adversarial approximation
controls. Probability estimates here are exhaustive finite calibrations,
NOT general deterministic approximate counting."""
from pathlib import Path
from itertools import product
from fractions import Fraction
from random import Random
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/'C2009_C2016/G2012'))
import outer as Q
N=Q.N
rng=Random(2583)
def enc(F):return bytes(Q.mark(N.encode_formula(F)))
def width(F):return 1+max((v for cl in F for v,b in cl),default=-1)
def val(F,w):return Q.val(enc(F),bytes(Q.mark(w)))
def residual(L,mask):
    rows=[j for j in range(len(L)) if not mask[j]]
    if not rows:return None
    if len(rows)==1:return L[rows[0]]
    r=len(rows);offs=[];n=r
    for j in rows:offs.append(n);n+=width(L[j])
    C=[tuple((k,1) for k in range(r))]
    C.extend(((i,0),(j,0)) for i in range(r) for j in range(i+1,r))
    for s,j in enumerate(rows):
        for cl in L[j]:
            C.append(((s,0),)+tuple((offs[s]+v,b) for v,b in cl))
        for v in range(width(L[j])): C.append(((offs[s]+v,0),(offs[s]+v,1)))
    return tuple(C)
plus=(((0,1),),);minus=(((0,0),),);bad=(((0,1),),((0,0),))
forms=(plus,minus,bad)
def truth(F):return any(val(F,w) for w in product((0,1),repeat=width(F)))

checks=selects=corrupt=0
for L in product(forms,repeat=3):
    actual=tuple(truth(f) for f in L)
    unsat_res=residual(L,actual)
    if unsat_res is not None:
        assert not truth(unsat_res)
    # Tape supplies three mask bits, three actual marked candidate
    # assignments, one receipt-enable bit and two unused noise bits.
    B=9
    def run(r):
        mask=tuple(bool(v) for v in r[:3])
        w=tuple((b,) for b in r[3:6])
        # actual certificate is a literal known safe raw residual word,
        # checked by actual equality; not an ambient proof oracle.
        c=enc(unsat_res) if r[6] and unsat_res is not None else b''
        return mask,w,c
    def accept(pack):
        mask,w,c=pack
        if not all(not mask[j] or val(L[j],w[j]) for j in range(3)):return False
        R=residual(L,mask)
        if R is None:return True
        return unsat_res is not None and c==enc(R)==enc(unsat_res)
    hits={r:accept(run(r)) for r in product((0,1),repeat=B)}
    checks+=len(hits)
    p0=Fraction(sum(hits.values()),1<<B)
    assert p0>0
    delta=p0/Fraction(16*(B+1))
    for mode in range(5):
        prefix=()
        def prob(s):
            return Fraction(sum(hits[s+r] for r in product((0,1),repeat=B-len(s))),1<<(B-len(s)))
        for k in range(B):
            p,q=prob(prefix+(0,)),prob(prefix+(1,))
            # perturb each estimate within 2 delta (some cases work
            # against the true more promising branch).
            if mode==0:a,b=p-2*delta,q+2*delta
            elif mode==1:a,b=p+2*delta,q-2*delta
            elif mode==2:
                a,b=(p-2*delta,q+2*delta) if p>=q else (p+2*delta,q-2*delta)
            else:
                a,b=p+rng.randrange(-2,3)*delta,q+rng.randrange(-2,3)*delta
            chosen=0 if a>=b else 1
            old=prob(prefix)
            prefix+=(chosen,)
            assert prob(prefix)>=old-4*delta
            assert prob(prefix)>=p0-4*(k+1)*delta
            selects+=1
        assert hits[prefix] and accept(run(prefix))
        # corrupt a marked witness, if any; otherwise corrupt receipt.
        mask,w,c=run(prefix)
        if any(mask):
            j=mask.index(True); ww=list(w);ww[j]=(1-ww[j][0],)
            assert not accept((mask,tuple(ww),c))
        else:
            assert not accept((mask,w,b''))
        corrupt+=1
# Finite common-window union calibration.
unions=0
for n in range(2,80):
    for r in range(1,min(7,n)):
        counts=[rng.randrange(0,max(1,n//r)) for _ in range(r)]
        bad=[set(rng.sample(range(n),c)) for c in counts]
        if sum(counts)<n:
            assert set(range(n))-set.union(*bad)
            unions+=1
print('actual marked roster pack acceptance tests',checks)
print('adversarial prefix-choice density checks',selects)
print('actual corrupt witness/receipt rejections',corrupt)
print('common finite interval union tests',unions)
