"""Actual historical NAND code template; all witness freedom in selectors."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2633_C2640'/'D2634'),str(base/'C2009_C2016'/'G2012')]
from compiler import DAG,pad,physical,reference_table
import outer as Q

def width(clauses):return max((abs(x) for row in clauses for x in row),default=0)
def marked_formula(clauses):return bytes(Q.mark(Q.N.encode_formula([[(abs(x)-1,x>0) for x in row] for row in clauses])))
def marked_assignment(bits):return bytes(Q.mark(tuple(bits)))
def actual_witness(clauses,bits):return bool(Q.val(marked_formula(clauses),marked_assignment(bits)))

def build(N,clauses,bits,G):
    m=width(clauses);assert len(bits)==m
    d=DAG(N);zero,one=d.consts()
    assert zero==N+2 and one==N+1
    selectors=[]
    for b in bits:
        p=zero if b else one
        selectors.append(d.nand(p,p))
    # Literal CNF gate validator. No use of external circuit input
    # after constants are generated. Same row indices for every bits.
    all_ok=one
    for row in clauses:
        ok=zero
        for x in row:
            lit=selectors[abs(x)-1]
            if x<0:lit=d.neg(lit)
            ok=d.bor(ok,lit)
        all_ok=d.band(all_ok,ok)
    out=d.neg(all_ok)
    assert G-len(d.rows)>=2
    return pad(d,out,G)

def decode(N,G,c,m):
    w=(N+G).bit_length();mask=(1<<w)-1
    return [((c>>(2*w*(3+i)))&mask)==N+2 for i in range(m)]

def guard(N,G,clauses,c):
    if c<0:return False
    m=width(clauses)
    return c==build(N,clauses,decode(N,G,c,m),G)

def receipt(N,G,clauses,c):
    return guard(N,G,clauses,c) and physical(N,G,c,0)==0
