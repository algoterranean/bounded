"""Finite actual raw Val minimum-receipt and paid-prefix boundary controls."""
from pathlib import Path
import random, sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"))
import outer as Q
N=Q.N
checks=bad=boundary_checks=min_checks=0
widths=[]
row_wits=[]
for i in range(32):
    width=1+(i*5)%7
    rnd=random.Random(i+2627)
    hidden=rnd.randrange(1<<width)
    clauses=[[(width-1,True),(width-1,False)]]
    for _ in range(6):
        j=rnd.randrange(width)
        clauses.append([(j,bool((hidden>>j)&1)),(rnd.randrange(width),bool(rnd.randrange(2)))])
    raw=bytes(Q.mark(N.encode_formula(clauses)))
    valid=[]
    # Scan exact old numeric marked physical witness codes, including malformed
    # wrong-width codes. Little endian, leading marker mandatory.
    for code in range(1<<(width+2)):
        bb=bytes((code>>j)&1 for j in range(code.bit_length()))
        checked=bool(Q.val(raw,bb))
        expected=(code.bit_length()==width+1 and all(any(bool(code>>j&1)==v for j,v in cl) for cl in clauses))
        assert checked==expected
        checks+=1
        if checked:valid.append(code)
        elif code.bit_length()!=width+1:bad+=1
    assert valid
    p0=max(valid); L=p0.bit_length()
    # Actual length-budget PIND predicate A(x), brute force all numeric
    # candidates ≤ p0 in this complete finite witness domain.
    def A(x):
        return any(p<=p0 and p.bit_length()+x.bit_length()<=L for p in valid)
    assert A(0) and not A(p0)
    x=p0
    while not A(x//2):x//=2
    assert A(x//2) and not A(x)
    q=next(p for p in valid if p<=p0 and p.bit_length()+(x//2).bit_length()<=L)
    assert all(z.bit_length()>=q.bit_length() for z in valid)
    min_checks+=1
    widths.append(width+1);row_wits.append((raw,q))
# Actual marked certificates fit each fixed cap, genuine prefix boundary
# if the roster lacks a uniform cap. These are SAT rows, not EF hardness.
for cap in range(1,10):
    status=[True]
    for raw,q in row_wits:
        w=bytes((q>>j)&1 for j in range(q.bit_length()))
        status.append(status[-1] and q.bit_length()<=cap and Q.val(raw,w))
    if not status[-1]:
        j=next(i for i in range(len(row_wits)) if status[i] and not status[i+1])
        assert widths[j]>cap
        boundary_checks+=1
print("actual raw Val candidate-code checks",checks,"wrong-width rejected",bad)
print("minimum receipt halving boundaries",min_checks)
print("paid roster prefix cap failures",boundary_checks)
