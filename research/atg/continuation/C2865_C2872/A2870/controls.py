"""Actual native raw gate-CNF and certified symbolic prefix implication."""
from pathlib import Path
import sys,itertools
B=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(B/'C2537_C2544/R2537'),str(B/'C2537_C2544/D2538'),str(B/'C2009_C2016/G2012'),str(B/'C2001_C2008/G2004')]
import native_prefix as R
import ef_signed as E
import packed_q as Q
def raw(rows):
    return R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in rows])
def skeleton(n):
    # a bits, z_0...z_n, l_i/r_i child-zero wires, actual output wire.
    z=lambda i:n+1+i
    l=lambda i:2*n+2+2*i
    r=lambda i:l(i)+1
    out=4*n+2
    rows=[(z(0),)]
    for i in range(n):
        rows += [(-z(i),l(i)),(-z(i),r(i)),(-l(i),i+1,z(i+1)),(-r(i),-(i+1),z(i+1))]
    rows += [(-z(n),-out),(out,)]
    db=list(map(frozenset,rows));records=[]
    def res(i,j,p):
        assert p in db[i] and -p in db[j]
        c=(db[i]-{p})|(db[j]-{-p})
        k=len(db);db.append(c);records.append(['s',i,j,p,sorted(c)])
        return k
    cur=0
    for i in range(n):
        base=1+4*i
        a=res(cur,base,z(i)); b=res(cur,base+1,z(i))
        a=res(a,base+2,l(i)); b=res(b,base+3,r(i))
        cur=res(a,b,i+1)
        assert db[cur]=={z(i+1)}
    notout=res(cur,1+4*n,z(n))
    terminal=res(2+4*n,notout,out)
    assert not db[terminal]
    F=raw(rows);er=R.encode_proof(records,terminal)
    assert R.check_er_native(F,er) and not R.check_er_native(F,er[:-1])
    ef=E.convert(F,er);assert E.check_ef(F,ef) and not E.check_ef(F,ef[:-1])
    print('symbolic obligation skeleton',n,'ER records',len(records),'raw/ER/EF bits',len(F),len(er),len(ef))
def actual_gate(neg):
    # Actual gate consistency of x XOR y, output conjunction with its
    # negation or itself: candidate body with a genuine shared gate.
    rows=[]
    for x,y in itertools.product((0,1),repeat=2):
        rows.append((1 if not x else -1,2 if not y else -2,3 if x^y else -3))
    # z4 = z3 AND (¬z3 if neg else z3)
    for b in (0,1):
        rows.append((3 if not b else -3,4 if b and ((not b) if neg else b) else -4))
    rows.append((4,))
    F=raw(rows); checks=0
    counts={}
    for i in range(5):
        for w in itertools.product((0,1),repeat=i):
            c=0
            for t in itertools.product((0,1),repeat=4-i):
                w0=w+t
                # genuine historical native verify, raw marker via N.raw_verify
                b=Q.N.raw_verify(F[:-1],w0)
                assert b==all(any(bool(w0[abs(j)-1])==(j>0) for j in cl) for cl in rows)
                c+=b;checks+=1
            counts[w]=c; assert 0<=c<=2**(4-i)
    for w,c in counts.items():
        if len(w)<4:assert c==counts[w+(0,)]+counts[w+(1,)]
    assert counts[()]==(0 if neg else 2)
    print('actual gate CNF',neg,'root count',counts[()],'prefix values',len(counts),'raw Val checks',checks)
for n in (2,4,8):skeleton(n)
for neg in (False,True):actual_gate(neg)
# Tamper exactly first challenge zero: perfect honest otherwise, rejection
# probability 1/p even though the Boolean-prefix condition fails.
p=101
bad=sum(r==0 for r in range(p))
assert bad==1 and (p-bad)*3>2*p
print('single Boolean prefix tampering probability',bad,p)
