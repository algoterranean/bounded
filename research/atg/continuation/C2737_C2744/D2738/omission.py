"""Exact native omission CNF for historical total packed NAND prefix.
The example proof producer is exponential in code width (toy only)."""
from pathlib import Path
import sys,itertools
BASE=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(BASE/'C2537_C2544/D2538'),str(BASE/'C2537_C2544/R2537'),str(BASE/'C2633_C2640/D2634')]
import native_prefix as R
import ef_signed as EF
from compiler import physical

class CNF:
    def __init__(self,B):
        self.B=B;self.n=B;self.rows=[];self.rules=[]
        self.one=self.new();self.rows.append((self.one,));self.rules.append((self.one,None,None))
    def new(self):
        self.n+=1;return self.n
    def AND(self,a,b):
        if a==b:return a
        if a==-b:return -self.one
        if a==self.one:return b
        if b==self.one:return a
        if a==-self.one or b==-self.one:return -self.one
        z=self.new();self.rows.extend(((-z,a),(-z,b),(z,-a,-b)));self.rules.append((z,a,b));return z
    def OR(self,a,b):return -self.AND(-a,-b)
    def all(self,xs):
        z=self.one
        for a in xs:z=self.AND(z,a)
        return z
    def any(self,xs):
        z=-self.one
        for a in xs:z=self.OR(z,a)
        return z
    def extend(self,c):
        v={i+1:bool(c>>i&1) for i in range(self.B)}
        def val(l):return v[abs(l)]==(l>0)
        for z,a,b in self.rules:v[z]=True if a is None else val(a) and val(b)
        return v
    def marked(self):
        return R.raw([tuple((abs(l)-1,int(l>0)) for l in cl) for cl in self.rows])
def build(N,G,M,y):
    w=(N+G).bit_length();B=2*G*w;f=CNF(B)
    # Equality selector flags per actual field and earlier reference.
    # All unavailable/unused indices give no term in the OR, hence zero.
    eq=[]
    for j in range(G):
        row=[]
        for side in range(2):
            bits=[1+w*(2*j+side)+k for k in range(w)]
            row.append([f.all([v if r>>k&1 else -v for k,v in enumerate(bits)]) for r in range(N+j)])
        eq.append(row)
    outs=[]
    for x in range(M):
        wires=[f.one if x>>i&1 else -f.one for i in range(N)]
        for j in range(G):
            a,b=[f.any([f.AND(flag,v) for flag,v in zip(eq[j][side],wires)]) for side in range(2)]
            wires.append(-f.AND(a,b))
        out=wires[-1];outs.append(out);f.rows.append((out if y>>x&1 else -out,))
    return f,outs
def raw_eval(f,c):
    v=f.extend(c)
    return all(any(v[abs(l)]==(l>0) for l in cl) for cl in f.rows)
def make_proof(f):
    E=R.ER(f.rows,f.n)
    for c in range(1<<f.B):
        block=tuple(-j if (c>>(j-1))&1 else j for j in range(1,f.B+1))
        E.rup(block)
    for size in range(f.B-1,-1,-1):
        for a in range(1<<size):
            block=tuple(-j if (a>>(j-1))&1 else j for j in range(1,size+1))
            E.rup(block)
    proof,end=R.expand(E,E.idx[()])
    return R.encode_proof(proof,end),len(proof)
def main():
    N,G,M=5,1,8; B=2*G*(N+G).bit_length(); width=1<<B
    image={sum(physical(N,G,c,j)<<j for j in range(M)) for c in range(width)}
    # Every coordinate separately permits the target bit, but no code realizes it jointly.
    y=1;assert y not in image
    assert all(any((z>>j&1)==(y>>j&1) for z in image) for j in range(M))
    f,out=build(N,G,M,y);raw=f.marked()
    checks=0;accepts=0
    for t in range(1<<M):
        ff,oo=build(N,G,M,t)
        for c in range(width):
            v=ff.extend(c)
            bits=sum(int(v[abs(l)]==(l>0))<<j for j,l in enumerate(oo))
            target=sum(physical(N,G,c,j)<<j for j in range(M))
            assert bits==target and raw_eval(ff,c)==(target==t)
            checks+=1
            accepts+=int(target==t)
    print(f"Packed prefix omission exact: {checks} code/target comparisons incl malformed, {accepts} positive pairs, {len(image)} image words. Omitted y={y}, pointwise feasible.")
    er,steps=make_proof(f)
    assert R.check_er_native(raw,er)
    pos_t=next(iter(image));pos=build(N,G,M,pos_t)[0].marked()
    assert not R.check_er_native(pos,er) and not R.check_er_native(raw,er[:-1])
    print(f"Actual native ER: vars={f.n}, clauses={len(f.rows)}, raw bits={len(raw)}, proof bits={len(er)}, explicit steps={steps}; positive target and truncation rejected.")
    HERE=Path(__file__).resolve().parent
    (HERE/'omitted.raw.bits').write_bytes(raw)
    (HERE/'omitted.er.bits').write_bytes(er)
    (HERE/'positive.raw.bits').write_bytes(pos)
    proof=EF.convert(raw,er);assert EF.check_ef(raw,proof)
    assert not EF.check_ef(pos,proof) and not EF.check_ef(raw,proof[:-1])
    import gzip
    with gzip.open(HERE/'omitted.ef.bits.gz','wb') as fp:fp.write(proof)
    print(f"Actual native EF: {len(proof)} marked logical bits; independent EF checker accepts, positive target and truncation rejected.")
if __name__=='__main__':main()
