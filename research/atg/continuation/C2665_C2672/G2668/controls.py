from pathlib import Path
import sys,random,itertools,importlib.util
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2657_C2664/D2658'))
from sparse_compiler import Expr,unary,short,reply_expr,DAG,pad,physical

def Hlocal(x,e,t,l):
    # Avoid materializing X<<e; shifted low output accesses only this window.
    mask=(1<<l)-1
    return ((x>>(t-e))&mask) if e<=t else ((x&mask)<<(e-t))&mask if e-t<l else 0

def ledger(x,E,t,l):
    P=E.numerator();D=E.den;Y=E.value();Q=1<<t;M=1<<l
    pos=[(c,x<<e) for c,e in E.terms if c>=0]
    neg=[(-c,x<<e) for c,e in E.terms if c<0]
    total=lambda ts:sum(c*y for c,y in ts)
    hi=lambda ts:sum(c*(y//Q) for c,y in ts)
    low=lambda ts:sum(c*(y%Q) for c,y in ts)
    cp,cn=low(pos)//Q,low(neg)//Q
    carry=((D*x*Y)%Q+total(neg)%Q)//Q
    rho=D*(x*Y%Q)//Q
    assert cp<=sum(c for c,y in pos) and cn<=sum(c for c,y in neg)
    assert 0<=rho<D and carry in (0,1)
    assert D*(x*Y//Q)+rho+hi(neg)+cn+carry==hi(pos)+cp
    A=(sum(c*Hlocal(x,e,t,l) for c,e in E.terms)+cp-cn-carry-rho)%M
    ans=(A*pow(D,-1,M))%M if M>1 else 0
    assert ans==(x*Y>>t)&(M-1)
    return ans,(cp,cn,carry,rho)

rng=random.Random(2668)
checks=0
for _ in range(150):
    D=rng.choice([1,3,5,7,9,15,31])
    # ensure divisibility: (2^r-1) times a multiple of D, or period with 2^p==1 mod D.
    p=next(k for k in range(rng.randrange(6,20),100) if pow(2,k,D)==1%D)
    E=Expr([(1,p),(-1,0)],D).mul(short(rng.randrange(1,17))).add(short(rng.randrange(16)))
    x=rng.getrandbits(rng.randrange(1,100))
    for t,l in [(0,5),(p,11),(p//2,8),(rng.randrange(160),rng.randrange(1,24))]:
        ledger(x,E,t,l);checks+=1

# Genuine D2658 packed padded reply integer as long known operand;
# also nested product of two previous actual reply codes.
def mk(N,G,b):
    d=DAG(N);z,o=d.consts();out=d.band(z,o) if b==0 else d.band(o,o)
    h=len(d.rows)+(3 if (G-len(d.rows))%2 else 0)
    c=pad(d.clone(),out,G)
    assert all(physical(N,G,c,j)==b for j in range(4))
    return reply_expr(N,G,c,h)
packed=0
for N,G in [(10,15),(12,32),(16,64)]:
    a,b=mk(N,G,0),mk(N,G,1)
    for E in [a,b,a.mul(b),a.mul(a).add(b)]:
        for _ in range(10):
            x=rng.getrandbits(80)
            for t,l in [(0,7),(E.value().bit_length()//2,13),(E.value().bit_length(),17)]:
                ledger(x,E,t,l);packed+=1
print('signed rational local-window checks',checks,'actual padded reply / product window checks',packed)

# Strong compression example: dense original 120 hidden bits not read,
# actual long 217-bit X and 255-bit rational multiplier. 96-bit output
# varies with hidden low block only through finite carries (no local reads).
u,p,l=120,256,96
H=3*((1<<95)+1)
E=Expr([(1,p),(-1,0)],3);t=p+u
Xknown=H<<u
posW=sum(c for c,e in E.terms if c>0);negW=sum(-c for c,e in E.terms if c<0)
M=1<<l
s=sum(c*Hlocal(Xknown,e,t,l) for c,e in E.terms)
candidates={((s+cp-cn-car-rho)*pow(E.den,-1,M))%M
            for cp,cn,car,rho in itertools.product(range(posW+1),range(negW+1),range(2),range(E.den))}
assert len(candidates)<=24
zs=[0,1,(1<<u)-1,*[rng.getrandbits(u) for _ in range(200)]]
actual=set()
for z in zs:
    x=Xknown|z
    assert all(Hlocal(x,e,t,l)==Hlocal(Xknown,e,t,l) for c,e in E.terms)
    w,_=ledger(x,E,t,l);actual.add(w);assert w in candidates
assert actual=={1<<95,(1<<95)+1}
print('dense hidden compression:',u,'hidden bits, zero local unknown coords, 24 carry labels, actual output image',len(actual),'candidate image',len(candidates),'output width',l)
# Native marked SAT verifying some witness, not recovering original z.
sp=importlib.util.spec_from_file_location('prior',B/'C2641_C2648/G2644/controls.py')
old=importlib.util.module_from_spec(sp);sp.loader.exec_module(old)
F=[frozenset((1,)),frozenset((96,)),frozenset((120,-120))]
f=old.raw(F);G=old.cnf_gate(F,u+2,2)
def bits(z):return tuple((z>>i)&1 for i in range(u))
def W(z):
    actual=old.sat(old.parse_raw(f),bits(z))
    assert old.gate_val(G,old.x1+bits(z))==actual
    return actual
accepted=[w for w in candidates if W(w)]
assert (1<<95)+1 in accepted
changed=0
for _ in range(64):
    z=rng.getrandbits(u)|1|(1<<95)
    assert W(z)
    w,_=ledger(Xknown|z,E,t,l)
    assert W(w) and w in candidates
    changed+=w!=z
assert changed==64
print('actual native 120-bit source witnesses',changed,'changed but valid output; candidate verifier accepts',len(accepted))
# A known sparse multiplier proves exact bit evaluation is not free:
# Y=2^w-1, output bit w distinguishes zero from any nonzero even x.
for w in range(2,33):
    Y=(1<<w)-1
    assert (0*Y>>w)&1==0
    assert all(((1<<i)*Y>>w)&1==1 for i in range(1,w))
print('exact single-bit query lower-bound controls',31)
