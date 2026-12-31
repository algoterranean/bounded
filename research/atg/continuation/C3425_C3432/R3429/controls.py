"""Finite restricted transcript menu only; actual raw Val and EF proof-of-no-prefix."""
from pathlib import Path
from itertools import product
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2537_C2544/D2538'))
import ef_signed as E
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
# Genuine physical one-variable sources and actual EF certificate of negative.
pos=bytes(N.encode_formula([[(0,1)]]))+b"\x01"
neg=bytes(N.encode_formula([[(0,1)],[(0,0)]]))+b"\x01"
er=E.N.encode_proof([('s',0,1,1,[])],2)
pf=E.convert(neg,er)
assert E.check_ef(neg,pf)
assert not E.check_ef(pos,pf)
def check(f,receipt):
    typ,wire=receipt
    return N.raw_verify(f[:-1],wire) if typ=='Val' else E.check_ef(f,wire)
# Stage2's restricted menu contains successful EF proof iff threshold n is divisible by 3.
# Stage3's menu has no successful receipt. This is not unbounded actual EF search.
def source(n,i):
    if i==0:return pos,[('Val',(1,)),('Val',(0,))]
    if i==1:return neg,[('EF',pf if n%3==0 else pf[:-1]),('Val',(1,))]
    return neg,[('EF',pf[:-1]),('Val',(0,))]
def valid(n,a):
    for i,b in enumerate(a):
        f,menu=source(n,i)
        if not check(f,menu[b]):return False
    return True
def compile_prefix(n,j):
    X=list(product(range(2),repeat=j))
    clauses=[[(i,1-b) for i,b in enumerate(x)]for x in X if not valid(n,x)]
    clauses += [[(i,0),(i,1)] for i in range(j)]
    return bytes(N.encode_formula(clauses))+b"\x01"
def full_refutation(raw,j):
    db={frozenset(c):i for i,c in enumerate(E.N.parse_raw(raw))}
    rec=[];count=len(db)
    for p in reversed(range(1,j+1)):
        bases={c-{p} for c in db if p in c and -p not in c and max(map(abs,c),default=0)==p and len(c)==p and not any(-v in c for v in c)}
        # exactly one pair per remaining prefix.
        for C in sorted(bases,key=lambda a:tuple(sorted(a))):
            i,jj=db[C|{p}],db[C|{-p}]
            rec.append(('s',i,jj,p,C));db[C]=count+len(rec)-1
    assert frozenset() in db
    return E.convert(raw,E.N.encode_proof(rec,db[frozenset()]))
cases=queries=vals=proofs=bits=proofbits=reject=0;depths=[]
for n in range(1,13):
    last=max(j for j in range(4) if any(valid(n,x)for x in product(range(2),repeat=j)))
    depths.append(last)
    for j in range(1,4):
        raw=compile_prefix(n,j)
        for x in product(range(2),repeat=j):
            assert N.raw_verify(raw[:-1],x)==valid(n,x)
            vals+=1;bits+=len(raw)
        if j>last:
            p=full_refutation(raw,j)
            assert E.check_ef(raw,p);proofs+=1;proofbits+=len(p)
            assert not E.check_ef(raw,p[:-1]);reject+=1
            if last>0:
                prior=compile_prefix(n,last)
                assert not E.check_ef(prior,p);reject+=1
        cases+=1
print('actual restricted-menu raw cases',cases,'Val',vals,'raw bits',bits,
      'genuine EF no-prefix proofs',proofs,'proof bits',proofbits,'rejection checks',reject)
print('max reachable depths',depths)
