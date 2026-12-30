from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2537_C2544/R2537'),str(base/'C2537_C2544/D2538')]
import native_prefix as R
import ef_signed as E
n=3; N=1<<n
rows=[]; raws=[]; checks=0; rejects=0
for y in range(2*N):
    cnf=[(i+1 if y>>i&1 else -(i+1),) for i in range(n)]
    cnf += [(-(n+1),),(n+1 if y>>n&1 else -(n+1),)]
    raw=R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in cnf]); raws.append(raw)
    for s in range(N):
        ass={i+1:bool(s>>i&1) for i in range(n)};ass[n+1]=False
        ok=all(any(ass[abs(l)]==(l>0) for l in c) for c in R.parse_raw(raw))
        assert ok==(s==y);checks+=1
    if y<N: rows.append((0,bytes((y>>i)&1 for i in range(n))))
    else:
        er=R.ER(cnf,n+1);er.rup(())
        rec,end=R.expand(er,er.idx[()]);proof=R.encode_proof(rec,end)
        assert R.check_er_native(raw,proof)
        ef=E.convert(raw,proof);assert E.check_ef(raw,ef)
        assert not E.check_ef(raw,ef[:-1]);rejects+=1
        rows.append((1,ef))
for y,(t,p) in enumerate(rows):
    assert (t==1 and E.check_ef(raws[y],p)) or (t==0 and sum(b<<i for i,b in enumerate(p))==y)
    if t==1: assert not E.check_ef(raws[0],p);rejects+=1
def encode(rows):return bytes(b for t,p in rows for b in [t]+[1]*len(p)+[0]+list(p))
w=encode(rows);cap=max(len(p) for _,p in rows)
assert len(w)==sum(2*len(p)+2 for _,p in rows)<=2*N*(2*(n+cap)+2)
print(f'Actual marked Cook CNF for toy G(s)=s||0: {checks} raw assignment comparisons, {N} real preimages, {N} actual signed EF proofs, {rejects} corrupt/positive-target rejections.')
print(f'Literal complete table {len(w)} logical bits, max payload {cap}; cap formula exact.')
