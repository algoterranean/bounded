"""Guarded uniqueness proof on correlated divisor key, actual native ER/EF.
Finite DP proof producer; witness recovery uses only supplied resolution DAG."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C2865_C2872/R2865'),str(R/'C2537_C2544/R2537'),str(R/'C2537_C2544/D2538'),str(R/'C2001_C2008/G2004')]
import menu as M
import native_prefix as P
import ef_signed as E
import packed_q as Q
N=Q.N
cl=M.cl
def bits(x,k):return tuple(bool(x>>i&1) for i in range(k))
def forbidden(x):return cl((i,not b) for i,b in enumerate(bits(x,4)))
# correlated h=15, visible {1,15}; two free private bits z,b
F=[forbidden(a) for a in range(16) if a not in (1,3,5,15)]
F += [cl([(1,True),(2,True),(3,True),(4,False)]),
      cl([(1,False),(2,False),(3,False),(4,False)])]
# b = a0 XOR z
for u,z in product((False,True),repeat=2):
    F.append(cl([(0,not u),(4,not z),(5,u^z)]))
raw=N.encode_formula([sorted(c) for c in F])
legal=F+[forbidden(a) for a in (1,3,5,15)]
piL=M.dp_refute(legal,list(range(6)))
# Duplicate private variables only. Add visible guard and existential
# selectors for a private-bit difference; two orientations per choice.
shift=lambda v:v if v<4 else v+6
H=F+[cl((shift(v),b) for v,b in c) for c in F]
H += [forbidden(a) for a in range(16) if a not in (1,15)]
selectors={}
for v in (4,5):
    for b in (False,True):
        s=12+len(selectors);selectors[v,b]=s
        H += [cl([(s,False),(v,b)]),cl([(s,False),(shift(v),not b)])]
H.append(cl((s,True) for s in selectors.values()))
pi=M.dp_refute(H,[12,13,14,15,4,5,10,11,0,1,2,3])
def native(rows,dag):
    Fraw=P.raw([sorted(c) for c in rows]);records=[];mp={}
    enc=lambda c:sorted((v+1 if b else -v-1) for v,b in c)
    for k,row in enumerate(dag):
        if row[0]=='ax':mp[k]=row[1]
        else:
            _,a,b,v,c=row
            mp[k]=len(rows)+len(records)
            records.append(['s',mp[a],mp[b],v+1,enc(c)])
    er=P.encode_proof(records,mp[len(dag)-1])
    assert P.check_er_native(Fraw,er)
    ef=E.convert(Fraw,er);assert E.check_ef(Fraw,ef);assert not E.check_ef(Fraw,ef[:-1])
    return len(records),len(er),len(ef)
pl=native(legal,piL);pt=native(H,pi)
checks=rows=0;actual=[]
for a in (1,3,5,15):
    ws=[bits(a,4)+w for w in product((False,True),repeat=2) if N.raw_verify(raw,bits(a,4)+w)]
    assert len(ws)==(1 if a in (1,15) else 2)
    if a not in (1,15):continue
    out=[]
    for v in (4,5):
        r=dict(zip(range(4),bits(a,4)))|{s:s==selectors[v,False] for s in selectors.values()}
        h1,p1=M.restrict(H,pi,r)
        bad,_=M.empty_side(h1,p1,6,2)
        out.append(not bool(bad));rows+=len(p1);checks+=1
    lift=bits(a,4)+tuple(out);assert lift==ws[0] and N.raw_verify(raw,lift);actual.append(lift)
# actual positive Q on recovered compensation witness.
code=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*972,1,5);q,tab=N.parse(code,5)
Machine=N.Machine(raw,5,q,lambda s,a,b:tab[N.scan_index(s,a,b)]);hist=[Q.snap(Machine)]
Machine.step();hist.append(Q.snap(Machine))
for w in actual:
    rec=Q.build(code,raw,hist,1,w)
    assert Q.check_q(code,Q.mark(raw),Q.mark([1]),Q.mark(()),rec,(q,tab))
print('literal legality ER records/bits/EF',pl,'guarded twin ER records/bits/EF',pt)
print('visible extractions',checks,'restricted rows',rows,'actual Q',len(actual),'hidden split fibers each 2 witnesses')
