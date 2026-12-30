"""Finite actual native Q coherence and promise-gap grid controls."""
from pathlib import Path
from fractions import Fraction
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def grid(p,D,amb):
    step=Fraction(1,4*D)
    choices=[0]
    for j in range(1,4*D+1):
        t=j*step
        if p>=t+step:yes=True
        elif p<=t-step:yes=False
        else:yes=amb(j)
        if yes:choices.append(j)
    return max(choices)*step
cnt=0
for r in range(9):
    for a in range((1<<r)+1):
      p=Fraction(a,1<<r)
      for D in (1,2,3,7,16):
        for amb in (lambda j:True,lambda j:False,lambda j:j%2==0):
            est=grid(p,D,amb);assert abs(est-p)<=Fraction(1,2*D);cnt+=1
print('promise-gap adversarial grid controls',cnt)
# Actual first terminal trace generator for constant native YES/NO.
def run(sign,F):
    E=N.serialize([N.Row(1 if sign else 2,(0,0,0,0,0,1,1,1,1,1,1))]*N.SCAN_D,1,5)
    p=N.parse(E,5);assert p
    q,rows=p;M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    h=[Q.snap(M)];M.step();h.append(Q.snap(M));assert M.s>=q
    return E,p,h
F=N.encode_formula([[(0,1),(0,0)]])
E,p,h=run(True,F)
a,b=Q.build(E,F,h,2,(0,)),Q.build(E,F,h,2,(1,))
u=Q.mark((1,1));q=(bytes(Q.mark(F)),bytes(Q.mark(())))
assert Q.check_q(E,Q.mark(F),u,Q.mark(()),a,p)
assert Q.check_q(E,Q.mark(F),u,Q.mark(()),b,p) and a.assignment!=b.assignment
memo={q:a};assert memo[q] is a
E,p,h=run(False,F);no=Q.build(E,F,h,2)
assert Q.check_q(E,Q.mark(F),u,Q.mark(()),no,p)
assert not Q.check_q(E,Q.mark(F),u,Q.mark((0,)),no,p)
# Full challenge differs, though raw formula same; caching only formula
# would incorrectly reuse invalid record for genuine witness challenge.
q2=(bytes(Q.mark(F)),bytes(Q.mark((0,))))
assert q2!=q and q2[0]==q[0]
print('actual two distinct valid YES receipts for same full query, coherent memo; formula-only cache false NO challenge rejected')
