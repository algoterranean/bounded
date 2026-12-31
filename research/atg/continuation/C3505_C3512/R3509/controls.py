"""Finite actual CRT factoring-reduction controls.
No cryptographic hardness premise tested. Raw CNF encoding is explicit
small truth-table blocker fixture, not a generic efficient compiler."""
from pathlib import Path
from itertools import product
from math import gcd
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3473_C3480/R3477'))
from producer import N, mark

def witness(n,a,b,u,tag):
    if tag==0:return 1<u<n and n%u==0
    return u<n and u*u%n==(a,b,a*b)[tag-1]%n

def count(n):
    units=[u for u in range(1,n)if gcd(n,u)==1]
    squares={u*u%n for u in units}
    r=len(units)//len(squares)
    assert r>=4 and len(units)==r*len(squares)
    bad=[(a,b)for a,b in product(units,repeat=2)if a not in squares and b not in squares and a*b%n not in squares]
    assert len(bad)==(r-1)*(r-2)*len(squares)**2
    assert len(bad)*4>=len(units)**2
    nonunit_pairs=(n-1)**2-len(units)**2
    assert 4*(nonunit_pairs+len(bad))>=(n-1)**2
    # Every nonsquare pair has no modular root at all, since a,b,ab
    # are units and a root of a unit must itself be a unit.
    for a,b in bad:
        for u in range(n):
            assert all(not witness(n,a,b,u,t) for t in (1,2,3))
    return len(units),len(squares),bad,nonunit_pairs

pairs=badrows=immediate=cosets=0
for n in (15,21,33,35,45,55,63,77,105):
    U,H,bad,no=count(n)
    pairs+=(n-1)**2;badrows+=len(bad);immediate+=no;cosets+=U//H
print("actual odd composite moduli",9,"whole residue pairs",pairs,"bad unit pairs",badrows,"immediate gcd pair cases",immediate,"quotient-size sum",cosets)

fixtures=rawrows=accepted=forced=rawbits=0
for n in (15,21):
    U,H,bad,_=count(n)
    examples=[(*p,True)for p in bad[:2]]+[(1,1,False)]
    r=n.bit_length()
    for a,b,isbad in examples:
        F=[]
        for bits in product((0,1),repeat=r+2):
            u=sum(v<<i for i,v in enumerate(bits[:r]))
            tag=bits[r]+2*bits[r+1]
            if not witness(n,a,b,u,tag):
                # Actual literal blocker of the invalid witness valuation.
                F.append(tuple((i,not v)for i,v in enumerate(bits)))
        raw=mark(N.encode_formula(F))
        for bits in product((0,1),repeat=r+2):
            u=sum(v<<i for i,v in enumerate(bits[:r]));tag=bits[r]+2*bits[r+1]
            ok=N.raw_verify(raw[:-1],bits)
            assert ok==witness(n,a,b,u,tag)
            if ok:
                accepted+=1
                if isbad:
                    assert tag==0 and 1<u<n and n%u==0;forced+=1
            rawrows+=1
        if n==15 and isbad and fixtures==0:
            good=tuple((3>>i)&1 for i in range(r))+(0,0)
            invalid=tuple((3>>i)&1 for i in range(r))+(1,0)
            assert N.raw_verify(raw[:-1],good) and not N.raw_verify(raw[:-1],invalid)
            here=Path(__file__).parent
            (here/'sample.raw.bits').write_bytes(raw)
            (here/'sample.val.bits').write_bytes(mark(good))
            (here/'sample.bad.bits').write_bytes(mark(invalid))
        fixtures+=1;rawbits+=len(raw)
print("actual raw tagged witness fixtures",fixtures,"raw Val rows",rawrows,"accepted",accepted,"forced factor receipts",forced,"physical raw bits",rawbits)
