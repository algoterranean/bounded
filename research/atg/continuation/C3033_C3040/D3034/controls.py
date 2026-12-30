"""Actual native chronology and exact CRT beta certificate miniatures."""
from pathlib import Path
from itertools import product
from math import factorial,gcd
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def beta(xs):
    C=factorial(len(xs))*(max(xs,default=0)+1)
    B=0;P=1
    for i,a in enumerate(xs):
        m=1+(i+1)*C
        assert gcd(P,m)==1 and 0<=a<m
        k=((a-B)*pow(P,-1,m))%m
        B+=P*k;P*=m
        assert 0<=B<P
    for i,a in enumerate(xs):
        m=1+(i+1)*C;q,r=divmod(B,m)
        assert B==q*m+r and 0<=r<m and r==a
    return B,C
def halves(n):
    q=[n]
    while q[-1]:q.append(q[-1]//2)
    beta(q)
    bits=[a-2*b for a,b in zip(q,q[1:])]
    assert all(b in (0,1) for b in bits)
    assert sum(b<<i for i,b in enumerate(bits))==n
    return len(q)
cells=halvesCount=packets=0
for sign,x in product((False,True),range(8)):
    F=N.encode_formula([[(0,bool(x&1)),(0,not bool(x&1))],
                         [(0,True)]])
    E=N.serialize([N.Row(1 if sign else 2,(0,)*5+(1,)*6)]*N.SCAN_D,1,5)
    p=N.parse(E,5);q,tab=p
    M=N.Machine(F,5,q,lambda s,a,w:tab[N.scan_index(s,a,w)])
    H=[Q.snap(M)];M.step();H.append(Q.snap(M))
    # Physical native first history and real Q checked before beta encoding.
    z=Q.build(E,F,H,1,(1,)) if sign else Q.build(E,F,H,1)
    assert Q.check_q(E,Q.mark(F),Q.mark([1]),Q.mark(()),z,p)
    seq=[]
    for t,s,h,heads,tapes in H:
        seq.extend([t,s,h,*heads])
        for tape in tapes:
            d=dict(tape);seq.extend(d.get(j,0) for j in range(3))
    B,C=beta(seq);cells+=len(seq);packets+=1
    rawNum=sum(int(b)<<i for i,b in enumerate(Q.mark(F)))
    halvesCount+=halves(rawNum)
print('actual genuine native packets',packets,'beta chronology residues',cells,'exact input halving cells',halvesCount)
