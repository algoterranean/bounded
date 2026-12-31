"""Actual raw/Val and literal native machine trials inside a finite menu.
The full universal numerical-code schedule is checked arithmetically,
not executed through huge native code numbers in this toy control.
"""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def raw(C):return tuple(N.encode_formula(C))
def make(kind):
    ds={'yes':1,'no':2,'loop':0}[kind]
    E=N.serialize([N.Row(ds,(0,)*5+(1,)+(1,)*5)for _ in range(4*3**5)],1,5)
    return E,N.parse(E,5)
def run(code,F,s):
    E,(q,rows)=code
    M=N.Machine(F,5,q,lambda st,a,w:rows[N.scan_index(st,a,w)])
    h=[Q.snap(M)]
    while M.s<q and M.t<s:M.step();h.append(Q.snap(M))
    if M.s<q:
        assert len(h)==s+1 and all(r[1]<q for r in h)
        return None,h
    return M.s==q,h
def truth(C,w):return any(N.raw_verify(raw(C),a)for a in product((0,1),repeat=w))
def candidate(C,w,code,s):
    pref=[];checks=0
    for i in range(w):
        # actual zero-child raw retaining preceding unit prefixes.
        child=C+[[(j,b)] for j,b in enumerate(pref)]+[[(i,0)]]
        v,h=run(code,raw(child),s);checks+=1
        if v is None:return None,checks
        pref.append(0 if v else 1)
    a=tuple(pref)
    # Never trust machine's YES/NO as final truth.
    return (a if N.raw_verify(raw(C),a) else None),checks
def fallback(C,w):
    return next((a for a in product((0,1),repeat=w) if N.raw_verify(raw(C),a)),None)
codes=[make(k) for k in ('loop','yes','no')]
forms=[([[(0,0)]],1),([[(0,1)]],1),([[(0,0)],[(0,1)]],1),
       ([[(0,0)],[(1,1)]],2),([[(0,1)],[(1,1)]],2)]
runs=tries=hits=qhits=0
for C,w in forms:
    b=truth(C,w)
    for cap in (1,3,7):
        good=None
        for code in codes:
            a,j=candidate(C,w,code,cap);runs+=j;tries+=1
            if a is not None:
                assert b and N.raw_verify(raw(C),a)
                hits+=1;good=a
                # Actual genuine Q sign with validated assignment from a candidate.
                E,p=codes[1]; v,h=run(codes[1],raw(C),cap)
                assert v
                rec=Q.build(E,raw(C),h,1,a)
                assert Q.check_q(E,Q.mark(raw(C)),Q.mark((1,)),Q.mark(a),rec,p)
                qhits+=1
        # Complete exact fallback, including mixed-bit assignment that
        # neither all-YES nor all-NO guesses correctly.
        out=good if good is not None else fallback(C,w)
        assert bool(out is not None)==b
        if out is not None:assert N.raw_verify(raw(C),out)
print('literal native prefix trials',runs,'candidate calls',tries,
      'verified candidate successes',hits,'actual positive Q',qhits)
# Explicit numerical diagonal stage admits target code number and elapsed.
# For real literal code bitlength m, avoid materializing numeric e, using
# maximal admitted code size 2^m-1 for finite toy sizes.
arith=0
for n,m,d,q,a in product(range(0,7),range(1,8),range(1,7),range(1,5),range(1,4)):
    c=2**m-1;t=(n+2)**d-1
    stage=max(c+1,t+1)
    assert c<stage and t<stage and stage<=(n+2)**(m+d)
    s=(n+2)**q
    assert (n+s+2)**a<=(n+2)**((q+1)*a)
    arith+=1
print('exact diagonal stage / variable degree absorption controls',arith)
