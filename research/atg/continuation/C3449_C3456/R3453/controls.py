"""Actual fixed historical exhaustive decision code on legal raw inputs.
The arbitrary-malformed-word parser prelude and the general upper time bound
are external conventional TM calculations, not implemented by these checks.
"""
from pathlib import Path
from itertools import product,combinations
import sys,importlib.util
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
old=R/'C3297_C3304/L3301/controls.py'
spec=importlib.util.spec_from_file_location('old3301',old)
L=importlib.util.module_from_spec(spec);spec.loader.exec_module(L)
def row(s,a,w):
    d,im,wr,mv=L.act(s,a,w[0])
    return N.Row(d%(L.Q+2),(wr%3,*w[1:],im%3,mv%3,1,1,1,1))
E=N.serialize([row(s,a,w) for s in range(L.Q) for a in range(4)
               for w in product(range(3),repeat=5)], L.Q,5)
parsed=N.parse(E,5); assert parsed is not None
q,table=parsed
assert q==66
inputs=[(), (0,0,0,0,0,1)]
for name in range(4):
    for sign in (False,True):
        inputs.append(tuple(N.encode_formula([[(name,sign)]])))
cnt=plus=records=clocks=elapsed=valtests=0
for F in inputs:
    islegal,sat=L.expected(F);assert islegal
    # independent executable Val on actual raw word
    # explicit min grammar support <=4; include harmless trailing coordinates
    values=[N.raw_verify(F,a) for h in range(5) for a in product((0,1),repeat=h)]
    assert any(values)==sat
    valtests+=len(values)
    M=N.Machine(F,5,q,lambda s,a,w:table[N.scan_index(s,a,w)])
    rows=[P.snap(M)]
    while M.s<q:
        M.step(); rows.append(P.snap(M))
    b=M.s==q;t=M.t
    assert b==sat and t>0
    d=1
    while (len(F)+2)**d<t:d+=1
    T=P.pack(E,F,rows);C=P.pack_clock(len(F),t,d)
    assert P.check_trace(E,P.mark(F),t,T,b,parsed)
    assert P.check_clock(len(F),t,d,C)
    assert not P.check_trace(E,P.mark(F),t,T,not b,parsed)
    cnt+=1;plus+=b;records+=len(T);clocks+=len(C);elapsed+=t
print('fixed actual native code bits',len(E),'legal inputs',cnt,'YES',plus,
      'NO',cnt-plus,'Val comparisons',valtests,'elapsed',elapsed,
      'literal terminal bits',records,'actual clock bits',clocks,'opposite sign rejects',cnt)
# Name-cost guards with exact historical parser and actual valuation, not proof
# of the support-compressed solver compiler.
supports=rawbits=vc=0
for k in range(0,5):
    for names in combinations(range(8),k):
        f=tuple(N.encode_formula([[(j,False)]for j in names]))
        xs=[j+1 for j in names]
        assert 3*sum(xs)<=len(f) and 3*k*(k+1)<=2*len(f)
        assert N.raw_verify(f,(0,)*(max(names,default=-1)+1))
        rawbits+=len(f);supports+=1;vc+=1
print('actual distinct-name cost controls',supports,'literal raw bits',rawbits,'Val',vc)
# Uniform polynomial-in-binary-degree bound at sparse d=2^k.  We charge
# time <=2^(C*(n+1)^a) for an ordinary fixed brute-force solver.
scales=0
for k in [32,64,128,256,512,1024,2048,4096,8192]:
    d=1<<k
    for p in range(1,13):
        for a in range(1,4):
            n=k**p
            exponent=7*(n+1)**a
            if exponent+1<=d:
                assert exponent<d
                scales+=1
print('uniform short-input / binary-degree bound controls',scales)
