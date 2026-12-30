"""Independent semiprime fixture. Actual raw gates and RUP/ER/EF proof.
Finite divisor truth circuit here, scalable division verifier external."""
from pathlib import Path
from itertools import product
from math import gcd
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C2537_C2544/R2537'),str(R/'C2537_C2544/D2538'),str(R/'C2009_C2016/G2012'),str(R/'C2001_C2008/G2004')]
import native_prefix as P
import ef_signed as E
import outer as V
import packed_q as Q
N=Q.N
def proper(j):return [a for a in range(2,j) if j%a==0]
def build(j):
    n=j.bit_length();gates=[]
    def AND(a,b):gates.append((a,b));return n+len(gates)
    def OR(a,b):return -AND(-a,-b)
    def fold(fn,x):
        a=x[0]
        for b in x[1:]:a=fn(a,b)
        return a
    terms=[fold(AND,[i+1 if a>>i&1 else -(i+1) for i in range(n)]) for a in proper(j)]
    out=fold(OR,terms);out=AND(out,out);g=len(gates)
    def move(l,off):return (abs(l)+(off if abs(l)>n else 0))*(1 if l>0 else -1)
    def rows(off,sign):
        cs=[]
        for z,(a,b) in enumerate(gates,n+1):
            a,b,z=move(a,off),move(b,off),z+off
            cs.extend([(-z,a),(-z,b),(z,-a,-b)])
        cs.append((move(out,off)*sign,))
        return [tuple(sorted(set(c))) for c in cs]
    def ev(a):
        b=[0]+[int(a>>i&1) for i in range(n)]
        def v(l):return b[abs(l)] if l>0 else 1-b[abs(l)]
        for u,vv in gates:b.append(int(v(u) and v(vv)))
        return tuple(b[1:]),bool(v(out))
    raw=lambda cs:P.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in cs])
    A=rows(0,1);B=rows(g,-1);AB=A+B
    proof=P.ER(AB,n+2*g)
    for z in range(n+1,n+g+1):
        proof.rup((-z,z+g));proof.rup((z,-z-g))
    proof.rup(())
    rec,end=P.expand(proof,proof.idx[()]);er=P.encode_proof(rec,end)
    f=raw(AB);assert P.check_er_native(f,er)
    ef=E.convert(f,er);assert E.check_ef(f,ef);assert not E.check_ef(f,ef[:-1])
    F=raw(A);W=[]
    for a in range(2**n):
        w,bit=ev(a)
        assert bit==(a in proper(j))
        assert V.val(F,V.mark(w))==bit
        if bit:W.append(w)
    print('j',j,'actual gate rows',len(AB),'ER records',len(rec),'ER bits',len(er),'EF bits',len(ef),'raw bits',len(F),'Val controls',2**n)
    return F,W,n

pairs=0;counts=[0,0];packets=0
for h,j in [(15,21),(21,15)]:
    F,W,n=build(j)
    raw=tuple(F[:-1]);assert all(N.raw_verify(raw,w) for w in W)
    # Two demonstrative metadata outcomes, each satisfying the finite law.
    # Real extractor must supply its own proof of the law; these finite
    # constants intentionally expose a factor on one of the two sides.
    for z,lift in [(1,W[0]),(proper(h)[0],(False,)*len(W[0]))]:
        B=(1,h)
        # projection constant z and lift constant: legality and
        # visible compensation are checked on all valid witnesses.
        for w in W:
            assert h%z==0
            if z in B:assert N.raw_verify(raw,lift)
        visible=next((lift for t in B if N.raw_verify(raw,lift)),None)
        if visible is not None:
            a=sum(int(b)<<i for i,b in enumerate(visible[:n]))
            assert 1<a<j and j%a==0;counts[0]+=1
        else:
            assert z not in B and 1<gcd(z,h)<h;counts[1]+=1
        sign=visible is not None
        code=N.serialize([N.Row(1 if sign else 2,(0,)*5+(1,)*6)]*972,1,5)
        q,tab=N.parse(code,5);M=N.Machine(raw,5,q,lambda s,a,b:tab[N.scan_index(s,a,b)])
        H=[Q.snap(M)];M.step();H.append(Q.snap(M))
        rec=Q.build(code,raw,H,1,visible if sign else None)
        assert Q.check_q(code,Q.mark(raw),Q.mark([1]),Q.mark(()),rec,(q,tab));packets+=1
        if not sign:
            assert not Q.check_q(code,Q.mark(raw),Q.mark([1]),Q.mark(W[0]),rec,(q,tab));packets+=1
        pairs+=1
print('joint valid compensation',pairs,'visible j attacks',counts[0],'hidden h attacks',counts[1],'actual physical Q',packets)
