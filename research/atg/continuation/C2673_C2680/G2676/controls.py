"""Hidden-dependent descriptors, actual native padded products, and exact
dense-dense fiber obstruction. No guessed source path accepted as witness."""
from pathlib import Path
from itertools import product
import sys,random,importlib.util
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2657_C2664/D2658'))
sys.path.insert(0,str(BASE/'C2665_C2672/G2668'))
from sparse_compiler import Expr,short,msp_expr,reply_expr,DAG,pad,physical
# Load exact previous carry-window checker without executing its fixtures.
from ast import parse,Module,FunctionDef
p=BASE/'C2665_C2672/G2668/controls.py'
ns={}
tree=parse(p.read_text())
exec(compile(Module(body=[n for n in tree.body if isinstance(n,FunctionDef)],type_ignores=[]),str(p),'exec'),ns)
ledger=ns['ledger'];Hlocal=ns['Hlocal']
rng=random.Random(2676)

# Unknown addition: one carry for a requested arbitrary output window.
checks=0
for _ in range(1500):
    a=rng.getrandbits(rng.randrange(1,600));b=rng.getrandbits(rng.randrange(1,600))
    t=rng.randrange(0,650);l=rng.randrange(1,100);Q=1<<t;M=1<<l
    c=(a%Q+b%Q)//Q
    assert c in (0,1)
    assert ((a+b)>>t)%M==(((a>>t)%M)+((b>>t)%M)+c)%M
    w=rng.randrange(1,700);x=rng.getrandbits(w)
    shift=rng.getrandbits(rng.randrange(1,200))
    # Avoid potentially enormous shifts on Python int by sentinel.
    exact=0 if shift>=w else x>>shift
    assert exact==x>>min(w,shift)
    checks+=2
print('dense plus dense local addition and capped shift controls',checks)

# Actual padded NAND code, irregular prefix varies with two hidden-derived
# descriptor controls; use the same G across all variants.
N,G=16,64
def code_expr(bit,extra):
    d=DAG(N);z,o=d.consts();out=d.band(z,o) if bit==0 else d.band(o,o)
    for _ in range(extra):out=d.neg(d.neg(out))
    h=len(d.rows)+(3 if (G-len(d.rows))%2 else 0)
    c=pad(d.clone(),out,G)
    assert all(physical(N,G,c,i)==bit for i in range(4))
    return reply_expr(N,G,c,h)
pool={(bit,extra):code_expr(bit,extra) for bit in range(2) for extra in range(3)}
assert len({E.value() for E in pool.values()})==6
def dependent(z):
    ell=z.bit_length()
    b=z&1;extra=ell%3
    A=pool[b,extra]  # exact actual packed code after the short labels
    # Actual smash(z,1)=2^len(z); actual multiplication/addition.
    R=A.mul(Expr([(1,ell)],1)).add(short(ell))
    shift=min(z,R.value().bit_length())
    return msp_expr(R,shift), (b,ell,shift)
count=positive=0
for z in list(range(128))+[rng.getrandbits(50) for _ in range(100)]:
    E,desc=dependent(z);b,ell,shift=desc
    full=((pool[b,ell%3].value()<<ell)+ell)
    assert E.value()==(full>>min(z,full.bit_length()))
    X=(1<<100)+z
    for t,l in [(0,9),(ell,17),(max(0,E.value().bit_length()-20),24)]:
        ledger(X,E,t,l);count+=1
    positive+=E.value()!=0
assert positive
print('witness-dependent actual padded descriptors',len(pool),'long-multiplication local checks',count,'nonzero true multipliers',positive)
# Full long hidden z with branch-dependent actual nonzero multiplier,
# shift itself short because produced by native len. Both operands long.
fullchecks=0
for _ in range(64):
    z=rng.getrandbits(120)|(1<<119)
    ell=z.bit_length();b=z&1;A=pool[b,ell%3]
    R=A.mul(Expr([(1,ell)],1)).add(short(ell))
    E=msp_expr(R,ell)
    assert E.value()==((A.value()<<ell)+ell)>>ell and E.value().bit_length()>500
    X=(1<<200)+z
    for t,l in [(0,17),(100,31),(E.value().bit_length(),80)]:
        ledger(X,E,t,l);fullchecks+=1
print('fully long hidden-dependent nonzero multiplier windows',fullchecks)

# explicit paid descriptor image: high bitlen, low bit and capped huge
# shift determine all sparse parameters, without reading every z.

# Product of two unknown words: stride m makes every cross bit unique.
outer=0
for m in range(1,7):
    for a,b in product(range(1<<m),repeat=2):
        B=1<<m;Y=sum(((b>>j)&1)*B**j for j in range(m));xy=a*Y
        assert all((xy>>(i+m*j))&1==(((a>>i)&1)&((b>>j)&1)) for i in range(m) for j in range(m))
        outer+=1
print('exact carry-free dense products',outer)

# Independent exhaustive coordinate cylinder audit. Output coordinate
# may be ANY unary Boolean function of ANY input bit, incl constants.
fibers=bad=good=0
for m in [1,2,3]:
    for p in product((-1,0,1),repeat=2*m):
        xs=[x for x in product((0,1),repeat=2*m) if all(v<0 or x[i]==v for i,v in enumerate(p))]
        cols=[tuple(x[k] for x in xs) for k in range(2*m)]
        unary={()} if not xs else {tuple([v]*len(xs)) for v in (0,1)}
        unary.update(cols);unary.update(tuple(1-v for v in c) for c in cols)
        works=all(tuple(x[i]&x[m+j] for x in xs) in unary for i in range(m) for j in range(m))
        assert works==(all(v>=0 for v in p[:m]) or all(v>=0 for v in p[m:]))
        if works:assert len(xs)<=1<<m;good+=1
        else:bad+=1
        fibers+=1
print('coordinate fiber audits',fibers,'admissible',good,'forbidden',bad)

# Actual some-witness distinction with unknown product output: all crossed
# bits of two witness words, followed by ordinary verification.
sp=importlib.util.spec_from_file_location('prior',BASE/'C2641_C2648/G2644/controls.py')
old=importlib.util.module_from_spec(sp);sp.loader.exec_module(old)
# Paid width 16: tautology forces 16 fields. Every actual product of two
# four-bit hidden words is a valid witness, even when not their original
# packed hidden 8-bit assignment. No same-hidden reconstruction is demanded.
m=4;F=[frozenset((16,-16))];f=old.raw(F);D=old.cnf_gate(F,18,2)
n=changed=0
for a,b in product(range(16),repeat=2):
    hidden=a+(b<<4)
    y=sum(((b>>j)&1)<<(m*j) for j in range(m));w=a*y
    zbits=tuple(hidden>>i&1 for i in range(16));wbits=tuple(w>>i&1 for i in range(16))
    assert old.sat(old.parse_raw(f),zbits)
    assert old.sat(old.parse_raw(f),wbits) and old.gate_val(D,old.x1+wbits)
    n+=1;changed+=hidden!=w
assert changed>0
print('actual marked dense products as some valid witness',n,'changed from original',changed)
