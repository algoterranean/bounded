"""Native parameterized arbitrary-input-circuit Avoid (not unguarded TT)."""
from pathlib import Path
import sys,random
B=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(B/'C2633_C2640/D2634'),str(B/'C2737_C2744/D2738')]
from compiler import DAG,pad,physical
from omission import CNF,make_proof
import native_prefix as R
import ef_signed as EF

def valid(C):
    a,rows,outs=C
    return a>=1 and len(outs)>a and all(0<=u<a+j and 0<=v<a+j for j,(u,v) in enumerate(rows)) and all(0<=o<a+len(rows) for o in outs)
def eval_c(C,s):
    a,rows,outs=C
    v=[(s>>i)&1 for i in range(a)]
    for u,w in rows:v.append(1-v[u]*v[w])
    return sum(v[o]<<j for j,o in enumerate(outs))
def native(C,s):
    assert valid(C);a,rows,outs=C;m=len(outs);ell=(m-1).bit_length()
    assert 0<=s<1<<a
    N=max(2,ell)
    d=DAG(N);zero,one=d.consts()
    v=[d.nand(zero,zero) if s>>i&1 else d.nand(one,one) for i in range(a)]
    for u,w in rows:v.append(d.nand(v[u],v[w]))
    neg=[d.neg(i) for i in range(ell)]
    out=zero
    for j,o in enumerate(outs):
        eq=one
        for i in range(ell):eq=d.band(eq,i if j>>i&1 else neg[i])
        out=d.bor(out,d.band(eq,v[o]))
    G=3+a+len(rows)+ell+(2*ell+5)*m+2
    assert len(d.rows)==G-2
    return N,G,pad(d,out,G)
def read_seed(N,G,c,a):
    w=(N+G).bit_length();mask=(1<<w)-1
    return sum(1<<i for i in range(a) if ((c>>(2*w*(3+i)))&mask)==N+2)
def actual_word(C,s):
    N,G,c=native(C,s)
    return sum(physical(N,G,c,j)<<j for j in range(len(C[2])))
def omission_cnf(C,y):
    a,rows,outs=C;f=CNF(a);v=list(range(1,a+1))
    for u,w in rows:v.append(-f.AND(v[u],v[w]))
    for j,o in enumerate(outs):f.rows.append((v[o] if y>>j&1 else -v[o],))
    return f

def main():
    rng=random.Random(2746);rows=keys=fields=0
    # Arbitrary legal C, arbitrary output indices, no special crypto seed.
    circuits=[(2,[(0,1),(0,0),(1,1)],(0,1,2)),(3,[(0,1),(2,2),(4,1)],(0,3,4,5,1))]
    for a in range(1,5):
        for _ in range(6):
            hs=[(rng.randrange(a+j),rng.randrange(a+j)) for j in range(5)]
            os=tuple(rng.randrange(a+len(hs)) for _ in range(a+3))
            circuits.append((a,hs,os))
    for C in circuits:
        a=C[0];m=len(C[2])
        for s in range(1<<a):
            N,G,c=native(C,s);w=(N+G).bit_length();mask=(1<<w)-1
            assert c.bit_length()<=2*w*G
            for j in range(G):
                assert ((c>>(2*w*j))&mask)<N+j and ((c>>(w*(2*j+1)))&mask)<N+j
                fields+=2
            assert read_seed(N,G,c,a)==s
            got=actual_word(C,s);assert got==eval_c(C,s)
            rows+=m;keys+=1
    print(f"Native parameterized F(C,s): {len(circuits)} circuits, {keys} seed decodes, {rows} scalar physical prefix checks, {fields} literal legal parent fields.")
    # Concrete adaptive transcript: fixed legal code encoding every reply,
    # next proposed output depends on exact previous native code bytes.
    C=circuits[1];a=C[0];prev=0
    for i in range(5):
        s=(prev^(prev>>7)^i)&((1<<a)-1)
        N,G,c=native(C,s);y=eval_c(C,s)
        assert actual_word(C,s)==y and read_seed(N,G,c,a)==s
        prev=c
    print("Five adaptive actual decorated teacher responses checked.")
    # Actual omission CNF for the parameterized evaluator.
    C=circuits[0];a=C[0];m=len(C[2]);image={eval_c(C,s) for s in range(1<<a)}
    y=next(t for t in range(1<<m) if t not in image)
    count=0
    for t in range(1<<m):
        f=omission_cnf(C,t)
        for s in range(1<<a):
            vv=f.extend(s)
            sat=all(any(vv[abs(l)]==(l>0) for l in cl) for cl in f.rows)
            assert sat==(actual_word(C,s)==t)
            count+=1
    f=omission_cnf(C,y);raw=f.marked();er,lines=make_proof(f)
    proof=EF.convert(raw,er);assert R.check_er_native(raw,er) and EF.check_ef(raw,proof)
    pos=omission_cnf(C,next(iter(image))).marked()
    assert not R.check_er_native(pos,er) and not EF.check_ef(pos,proof)
    D=Path(__file__).resolve().parent
    (D/'parameter.raw.bits').write_bytes(raw)
    (D/'parameter.er.bits').write_bytes(er)
    (D/'parameter.ef.bits').write_bytes(proof)
    (D/'parameter.positive.bits').write_bytes(pos)
    print(f"Parameterized omission relation: {count} seed/target checks, {len(image)} image words, actual ER {lines} explicit records/{len(er)} bits, EF {len(proof)} bits; positive substitution rejected.")
if __name__=='__main__':main()
