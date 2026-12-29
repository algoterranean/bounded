"""Exact small junction-tree conditioning of genuine local receipt bags.
Finite diagnostic, NOT a distributional inverter implementation or hard anchor.
"""
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
from fractions import Fraction as Q
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2209_C2216/Z2211'))
import closure as C
anchors=tuple(C.enc(x) for x in (
  (((0,1),),), (((0,0),),), (((0,1),(1,0)),), (((0,0),(1,1)),)))
# hashable actual evidence
def pack(E): return E.F,E.w,E.c
def get(t): return C.Evidence(*t)
def Aneg(A): return C.Evidence(A,c=C.cert(C.record(C.ANCHOR)))
def positive(c):return C.Evidence(C.enc((((0,c),),)),w=C.mark((c,)))
def false():return C.Evidence(C.enc(((),)),c=C.cert(C.record(C.FALSE)))
def e0(A,c):return C.jE(Aneg(A)) if c else C.andE(Aneg(A),positive(1))
def e1(E,c):return C.orE(E,false()) if c else C.jE(E)
def e2(E,c):return C.orE(positive(c),E) if c else C.andE(E,positive(0))
def legal(A,E):
    f,w,c=E
    return bool(C.Q.val(f,w)) if w is not None else C.verify(A,f,c)
def law(counter):
    total=sum(counter.values());return {x:Q(v,total) for x,v in counter.items()}
# Each bag separately samplable; private nonce not emitted. No sampler is
# assumed conditioned on a supplied common separator.
bag0=Counter()
for a,b,c,d in product(range(4),range(2),range(2),range(2)):
    A=anchors[a]; bag0[A,pack(e0(A,b)),pack(positive(c))]+=1
bag1=Counter()
for a,b,c,d in product(range(4),range(2),range(2),range(2)):
    A=anchors[a];E=e0(A,b);bag1[A,pack(E),pack(e1(E,c)),pack(positive(d))]+=1
bag2=Counter()
for a,b,c,d,e in product(range(4),range(2),range(2),range(2),range(2)):
    A=anchors[a];E=e1(e0(A,b),c);bag2[A,pack(E),pack(e2(E,d)),pack(positive(e))]+=1
m0,m1,m2=map(law,(bag0,bag1,bag2))
def marginal(law,key):
    q=defaultdict(Q)
    for z,v in law.items():q[key(z)]+=v
    return dict(q)
s01=lambda z:z[:2]
s12left=lambda z:(z[0],z[2])
s12right=lambda z:z[:2]
a0=marginal(m0,lambda z:z[0]);p01=marginal(m0,s01);p12=marginal(m1,s12left)
assert p01==marginal(m1,s01)
assert p12==marginal(m2,s12right)
for law0 in (m0,m1,m2):
    for z in law0:assert all(legal(z[0],E) for E in z[1:])
def cond(law,key):
    out=defaultdict(list);m=marginal(law,key)
    for z,v in law.items():out[key(z)].append((z,v/m[key(z)]))
    return out
k0=cond(m0,lambda z:z[0]);k1=cond(m1,s01);k2=cond(m2,s12right)
ideal=defaultdict(Q)
for A,p in a0.items():
 for x,q in k0[A]:
  for y,r in k1[s01(x)]:
   for z,s in k2[s12left(y)]:
    assert x[0]==y[0]==z[0] and x[1]==y[1] and y[2]==z[1]
    # Explicit actual task relations of the glued prefix.
    assert y[2] in (pack(e1(get(x[1]),0)),pack(e1(get(x[1]),1)))
    assert z[2] in (pack(e2(get(y[2]),0)),pack(e2(get(y[2]),1)))
    ideal[x,y,z]+=p*q*r*s
assert sum(ideal.values())==1
assert [marginal(ideal,lambda z:z[i]) for i in range(3)]==[m0,m1,m2]
print('actual local legal bags',tuple(map(len,(m0,m1,m2))),'matched separators',len(p01),len(p12),'joint legal fibers',len(ideal))

# Exact approximate inverter diagnostic: independently fail per bag with
# known errors, absorb failure, compare entire law by total variation.
errors=(Q(1,16),Q(1,32),Q(1,16))
retain=Q(1)
for e in errors:retain*=1-e
approx={x:retain*p for x,p in ideal.items()};approx['FAIL']=1-retain
def tv(p,q):
    return sum(abs(p.get(x,0)-q.get(x,0)) for x in set(p)|set(q))/2
err=tv(ideal,approx);assert err<=sum(errors)
print('exact hybrid TV',err,'sum local upper bounds',sum(errors))

# Plain inversion may pick a rare preimage deterministically. Even if
# the next projection inverter has small average failure on its intended
# separator distribution, the biased predecessor can force failure.
A=anchors[0];root=pack(e0(A,0));rare=pack(e1(get(root),1));common=pack(e1(get(root),0))
assert rare!=common and legal(A,rare) and legal(A,common)
law_sep={common:Q(15,16),rare:Q(1,16)}
# Next bag valid for both, but a purported inverter fails only on rare.
assert all(legal(A,pack(e2(get(x),0))) for x in law_sep)
avg_fail=law_sep[rare];bad_preimage_choice={rare:Q(1)}
assert avg_fail==Q(1,16) and bad_preimage_choice[rare]==1
print('arbitrary-preimage bias obstruction next average fail',avg_fail,'stitched failure',bad_preimage_choice[rare])
