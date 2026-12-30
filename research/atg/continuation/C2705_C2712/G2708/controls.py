"""Actual prefix-parity packed reply source and its radix-four carry profile.
Exact native NAND remap: product bit i is parity bit floor((i-1)/2), i>0."""
from pathlib import Path
import sys,ast,random
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2673_C2680/D2674'))
from finite_state import *
from arith_compiler import copy_remap,addConst,const_pair
# Exact prior physical byte pack/eval and padding helpers, no prior expensive controls.
src=BASE/'C2673_C2680/D2674/controls.py'
names={'pack_bytes','physical_bytes','padded','scan_bytes'}
ns=globals()
exec(compile(ast.Module(body=[n for n in ast.parse(src.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(src),'exec'),ns)
rng=random.Random(2708)
def exp_parity(c):
    x=0;q=0
    for b in bin(c)[2:]:
        q^=int(b);x=4*x+3*q
    return x
def source_bits(raw,H):
    m=Monoid((0,1),(1,0));return scan_bytes(raw,H,m,0,[False,True])
def remap_product(N,G,ell,h,low):
    src,o=parity_table(N,G,ell,h,low)
    d=DAG(N);z,one=const_pair(d)
    # two's complement i-1; carry=1 iff i>0. Shift right one.
    minus,guard=addConst(d,list(range(ell)),(1<<ell)-1,z,one)
    wires=minus[1:]+[z]+[z]*(N-ell)
    value=copy_remap(d,src,wires,o)
    return d,d.band(value,guard)
def parity_bit(P,j,H):
    return ((P[j>>3]>>(j&7))&1) if 0<=j<H else 0
def full_small(N,G,ell):
    d=DAG(N);z,o=d.consts();out=d.band(z,o)
    pd,h,low=padded(d,out,G);raw=pack_bytes(pd);H=2*(N+G).bit_length()*G
    orig=int.from_bytes(raw,'little');P=source_bits(raw,H)
    y=2*exp_parity(orig)
    assert y<1<< (1<<ell)
    d,out=remap_product(N,G,ell,h,low)
    assert reference_table(d,ell)==y
    c=0;flips=0;last=0
    for j in range(H):
        b=parity_bit(P,j,H);outdigit=(6*b+c)%4
        assert outdigit==(y>>(2*j))%4
        c=(6*b+c)//4;assert c==b
        if j and c!=last:flips+=1
        last=c
    assert flips>=2*(G-h)-1
    print('small native same source full table',N,G,'compact gates',len(d.rows),'carry flips',flips,'tail rows',G-h)
for N,G,ell in [(12,10,8),(16,15,9),(24,32,10)]:
    full_small(N,G,ell)

# large actual common-G source. Physical input code c and product code
# padded to exactly same G, expected sampled bits from literal parity scan.
N,G,ell=128,16384,21
d=DAG(N);z,o=d.consts();out=d.band(z,o)
pd,h,low=padded(d,out,G);raw=pack_bytes(pd);H=2*(N+G).bit_length()*G
P=source_bits(raw,H);assert 2*H+1<=1<<ell
t,oo=remap_product(N,G,ell,h,low)
print('large compact before padding',len(t.rows),'G',G,flush=True)
assert len(t.rows)+2<=G
tp,hh,ll=padded(t,oo,G);code=pack_bytes(tp)
for j in [0,1,2,2*h,2*H-1,2*H,2*H+1,(1<<ell)-1,*[rng.randrange(1<<ell) for _ in range(12)]]:
    expected=parity_bit(P,(j-1)//2,H) if j>0 else 0
    assert physical_bytes(N,G,code,j)==expected
for j in [0,1,2,7]:assert physical_bytes(N,G,raw,j)==0
prev=0;flips=0
for j in range(H):
    b=parity_bit(P,j,H)
    if j and b!=prev:flips+=1
    prev=b
input_ones=sum(x.bit_count() for x in raw)
assert flips==input_ones-1
assert flips>=2*(G-h)-1
print('common G actual physical source and output samples',24,'input ones',input_ones,'carry flips',flips,'H',H)

# Small exhaustive numeric source / carry checks independent of native table.
checks=0
for x in range(4096):
    y=2*exp_parity(x);q=0;c=0;bs=[]
    for b in bin(x)[2:]:
        q^=int(b);bs.append(q)
    for j,b in enumerate(reversed(bs)):
        assert (6*b+c)%4==(y>>(2*j))%4
        c=(6*b+c)//4;assert c==b;checks+=1
print('small exhaustive actual parity-expansion product digits',checks)

# Actual some-witness distinction: a width-nine tautological marked CNF
# accepts all source and expanded outputs, regardless of hidden identity.
import importlib.util
sp=importlib.util.spec_from_file_location('old',BASE/'C2641_C2648/G2644/controls.py')
old=importlib.util.module_from_spec(sp);sp.loader.exec_module(old)
F=[frozenset((9,-9))];f=old.raw(F);Dcode=old.cnf_gate(F,11,2)
changed=0
for x in range(16):
    y=2*exp_parity(x)
    xb=tuple((x>>i)&1 for i in range(9));yb=tuple((y>>i)&1 for i in range(9))
    assert old.sat(old.parse_raw(f),xb) and old.sat(old.parse_raw(f),yb)
    assert old.gate_val(Dcode,old.x1+yb)
    changed+=x!=y
print('actual tautological marked some-witness outputs',16,'changed hidden',changed)
