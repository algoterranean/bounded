from fractions import Fraction as Fr
from itertools import product
from collections import deque
from pathlib import Path
from math import prod
import sys,random,hashlib
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
import portfolio as P
Q=P.Q
# Reuse exact D2322 arithmetic helpers without running its calibration.
dold=cont/'C2321_C2328/D2322/check.py';D={'__file__':str(dold)}
exec(dold.read_text().split('rng=random.Random(2322)')[0],D)
Matrix=D['Matrix'];local=D['local'];group=D['enumerate_group'];defect=D['template_defect']
sys.path.insert(0,str(cont/'C2305_C2312/L2310'))
from descriptor import parse_raw

def key(w):return P.enc([[(j,b)]for j,b in enumerate(w)])
def truth(F,mcap):
    raw=Q.unmark(F); cnf=None if raw is None else parse_raw(raw)
    if cnf is None:return True,None
    names=sorted({j for c in cnf for j,b in c})
    if len(names)>mcap:return False,None
    m=max(names,default=-1)+1
    for bits in product((0,1),repeat=len(names)):
        w=[0]*m
        for j,b in zip(names,bits):w[j]=b
        if Q.val(F,Q.mark(w)):return True,tuple(w)
    return True,None

def template(i,F,w,found,hist):
    # Actual context-dependent arithmetic channel: p, denominator and
    # alphabet cardinality vary based on publicly selected stable witness/sign.
    if i==0:return Matrix([[Fr(1,2)]]),(2,)
    if found is not None and found[0]==1:return Matrix([[1]]),(3,)
    return Matrix([[1]]),(2,)

def alphabet(C,Pset,cap):
    sets=[local(C,p)for p in Pset]; gs=[sum((g[j]for _,_,g in sets),())for j in range(C.cols)]
    ms=sum(((m,)*C.rows for _,m,_ in sets),()); G=group(gs,ms,cap)
    return None if G is None else sorted(G)

def decoder(a,cap):
    # Explicit bounded primitive work: repeated unit decrement computes parity.
    t=a[0] if a else 0;bit=0;steps=1
    while t:
        if steps>=cap:return 0,steps,False
        t-=1;bit^=1;steps+=1
    return bit,steps,True

def U(code,i,h):
    if i==0:return key((1,)),(0,)
    s=h[0][2]
    if i==1:return key((s,0)),(1-s,0)
    if i==2:return key((s,0)),(s,0)
    if h[1][0]:v=(h[1][1][0],1)
    else:v=(h[1][2],1)
    return key(v),v

sizes=set();decsteps=0;padded=0

def simulate(U,A,indices,code=(),caps=(4,4,4,4),mcap=1):
    hist=[];rows=[];value=0
    global decsteps,padded
    for i,j in enumerate(indices):
        F,w=U(code,i,tuple(hist));low,hit=truth(F,mcap)
        if not low:hit=next((v for v in A if Q.val(F,Q.mark(v))),None)
        yes=int(hit is not None);C,ps=template(i,F,w,hit,hist);aa=alphabet(C,ps,caps[i]);assert aa is not None
        sizes.add(len(aa));padded+=int(j>=len(aa));sel=aa[j] if j<len(aa) else aa[0]
        bit,steps,ok=decoder(sel,4);assert ok;decsteps+=steps
        hist.append((yes,hit,bit));rows.append((F,w,hit,low));value=2*value+yes
    return value,rows

def repair(U,code=(),caps=(4,4,4,4),mcap=1):
    paths=list(product(*(range(b)for b in caps)));A=[];prom=0
    while True:
        old=[simulate(U,A,p,code,caps,mcap)for p in paths];bad=next(((j,w) for j,(_,rows) in enumerate(old)for F,w,v,low in rows if v is None and Q.val(F,Q.mark(w))),None)
        if bad is None:return tuple(A),prom
        j,w=bad;assert w not in A;A.append(w)
        new=[simulate(U,A,p,code,caps,mcap)[0]for p in paths]
        assert all(a>=b[0]for a,b in zip(new,old)) and new[j]>old[j][0]
        prom+=1;assert prom<=len(paths)*(2**len(caps)-1)

A,k=repair(U);assert sizes=={2,3,4};assert padded>0
print('context-dependent CRT lex global repair, padded paths 256', 'promotions',k,'catalogue',A,'alphabet sizes',sorted(sizes),'paid decoder steps',decsteps,'padded slots',padded,flush=True)
# Actual native final candidate uses explicit low-width truth catalogue valid
# on dense fixture widths 0,1, plus repaired high words in same order.
# Code-insensitive toy U; mathematical inherited self-code compilation not rebuilt.

def actual(A):
    E,ep,u=P.compile_portfolio(((),(0,),(1,))+tuple(A));h=[];qs=[];actualsizes=[]
    for i in range(4):
        F,w=U(E,i,tuple(h));z,hit,t=P.run_portfolio(E,ep,u,((),(0,),(1,))+tuple(A),F)
        low,v=truth(F,1)
        if low:assert hit==v
        rec=Q.decode(E,F,u,z,ep);assert rec.t==t
        C,ps=template(i,F,w,hit,h);aa=alphabet(C,ps,4);sel=[]
        for p in ps:
            _,m,gs=local(C,p);sel.extend((rec.t*a)%m for a in gs[0])
        sel=tuple(sel);assert sel in aa
        bit,steps,ok=decoder(sel,4);assert ok
        h.append((int(hit is not None),hit,bit));qs.append((F,w,Q.qcheck(E,u,F,Q.mark(w),z,ep),len(z)))
        actualsizes.append(len(aa))
    assert qs[1][0]==qs[2][0]
    return qs,actualsizes
old,ss=actual(());new,tt=actual(A);assert old[0][2] and old[1][2] and not old[2][2] and all(x[2]for x in new)
print('genuine actual same-raw old Q', [q[2]for q in old], 'packet bits',sum(q[3]for q in old),'context sizes',ss,flush=True)
print('genuine repaired Q', [q[2]for q in new], 'packet bits',sum(q[3]for q in new),'context sizes',tt,flush=True)
# Explicit hard overflow and decoder cutoff; artificial paths default safely.
assert alphabet(Matrix([[Fr(1,8)]]),(2,),4) is None
assert decoder((3,),2)==(0,2,False)
print('actual alphabet and decoder hard cutoff controls PASS',flush=True)

# Independent variable alphabets under arbitrary multi-valid raw Val and U.
rng=random.Random(2330);checks=prom=0
ws=tuple(product((0,1),repeat=2));marker=((1,0),(1,1));fs=[P.enc((marker,)),key((0,)),key((1,))]+[P.enc((marker,((i,b),)))for i in range(2)for b in range(2)]+[key(w)for w in ws]
for t in range(30):
    seed=rng.getrandbits(32);code=(seed%2,)
    def V(e,i,h):
        if i==0:return key((1,)),(0,)
        z=hashlib.sha256(repr((seed,e,i,h)).encode()).digest();F=fs[z[0]%len(fs)]
        return F,ws[z[1]%4]
    # template handles found words of width1 or2; actual empty formula not in this fixture
    cat,n=repair(V,code);prom+=n
    for path in product(range(4),repeat=4):
        _,rows=simulate(V,cat,path,code);assert all(v is not None or not Q.val(F,Q.mark(w))for F,w,v,_ in rows);checks+=1
print('additional adaptive actual Val source family paths',checks,'promotions',prom,flush=True)

# Exact integer exponent payment (never materialize astronomical runtime).
# Synthetic conservative constants check the proof inequalities only, not
# measured arbitrary native compiler exponents.
from math import isqrt
budget_checks=0
for Aexp,Dexp,den in ((2,5,64),(4,9,128),(8,13,256)):
    for k in range(den,den+16):
        d=2**k; W=(d*k)//den; b=(d*k)//(2*den); g=(d*k)//(2*den)
        assert W>=d
        assert Aexp*(W+b+g)+Dexp+8 <= (d-Dexp)*((W+2).bit_length()-1)
        # Low small-width base >=2 and intermediate-width base >= sqrt(d).
        assert Aexp*isqrt(d)+Dexp*(k+2)+8 <= d-Dexp
        assert Aexp*W+Dexp*(k+2)+8 <= (d-Dexp)*(k//2)
        budget_checks+=3
print('exact synthetic high/low paid log-clock inequalities',budget_checks,flush=True)
