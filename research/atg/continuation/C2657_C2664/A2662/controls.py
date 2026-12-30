"""Literal projection receipts and actual long-witness safe-but-unsound branch.
No empirical claim about BRCP or actual hard tautology lengths."""
from pathlib import Path
from itertools import product
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/'C2009_C2016/G2012'));import outer as Q
sys.path.insert(0,str(C/'C2537_C2544/R2537'))
from native_prefix import parse_raw,encode_proof,check_er_native

def raw(F):return bytes(Q.mark(Q.N.encode_formula(F)))
def width(F):return max((i+1 for cl in F for i,b in cl),default=0)
def family(Fs):
    z=[[]]
    for f in reversed(Fs):
        k=max(width(f),width(z));z=[[(k,1)]+cl for cl in f]+[[(k,0)]+cl for cl in z]+[[(k,1),(k,0)]]
    return z

def residual(Fs):return raw(Fs[0] if len(Fs)==1 else family(Fs))
def inject(Fs,j,a):
    if len(Fs)==1:return list(a)
    def go(Fs,j,a):
        k=max(width(Fs[0]),width(family(Fs[1:])))
        b=go(Fs[1:],j-1,a) if j else list(a)
        return b+[0]*(k-len(b))+[int(j!=0)]
    return go(Fs,j,a)

# Simple exact contradictory clauses certify a real multirow residual by
# resolving each pair to its positive selector and recursively resolve.
# Reuse the verified exact tiny resolution producer for controls only.
old=C/'C2633_C2640/A2638/controls.py';ns={'__file__':str(old)}
exec(compile(old.read_text().split('checks=fibers=divs=actual=bad=0\n',1)[0],str(old),'exec'),ns)
resolve=ns['resolution_proof']
pack=Q.N.encode_formula
rows=[ [[(0,0)],[(0,1)]], [[(1,0)],[(1,1)]], [[(2,0)],[(2,1)]] ]
count=proofbits=0
for i in range(1,len(rows)+1):
    Fs=rows[:i];R=residual(Fs);p=resolve(R);assert p is not None and check_er_native(R,p)
    proofbits+=len(p)
    for f in Fs:
        # paid literal member + exact residual + actual ER proof packet.
        assert raw(f) in list(map(raw,Fs));assert check_er_native(residual(Fs),p)
        assert all(not Q.val(raw(f),Q.mark(a)) for a in product((0,1),repeat=width(f)));count+=1
    assert not raw([[(0,1)]]) in list(map(raw,Fs))
print('actual ordinary projected refutation packets',count,'native proof bits',proofbits)
checks=0
for m in range(1,8):
    n=1<<m;F=[[(n,1)]];q=raw(F)
    # R_extra accepts this exact high unit but no other input (its index
    # encoded unary physically pays 2^m; valid assignment needs n+1 bits).
    def extra(m,F):
        db=parse_raw(F)
        return db==[frozenset({(1<<m)+1})]
    assert extra(m,q)
    for k in range(n+1):
        assert not Q.val(q,Q.mark([1]*k));checks+=1
    assert Q.val(q,Q.mark([1]*(n+1)));checks+=1
    assert not extra(m,raw([[(n,0)]]));assert not extra(m,raw([[(n-1,1)]]))
print('actual ambient-unsound high unit branch',7,'literal Val checks proving paid length boundary',checks)
# Nonproof numerical controls: polynomially spaced vs huge gaps. Cost
# synthetic only; no actual hard EF formula asserted.
for m in range(2,150):
    n=1<<(m-1).bit_length();assert m<=n<=m*m
# For fixed d, double-exponential gaps produce arbitrarily long missed
# windows; avoid actually allocating giant values by log comparison.
gaps=0
for d in range(1,20):
    for k in range(d,d+5):
        e=1<<(k*k);en=1<<((k+1)*(k+1))
        assert d*(e+1)<en;gaps+=1
print('148 polynomial window hit controls;',gaps,'sparse-gap arithmetic controls')
