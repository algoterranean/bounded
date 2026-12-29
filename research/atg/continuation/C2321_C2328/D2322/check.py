from fractions import Fraction as Fr
from itertools import product
from math import lcm,prod
from collections import deque
from pathlib import Path
from sympy import Matrix,eye,ZZ
from sympy.matrices.normalforms import smith_normal_form,hermite_normal_form
import random,sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
import portfolio as old
Q,N,P=old.Q,old.N,old.P

def vp(a,p):
    a=Fr(a)
    if not a:return 10**9
    x,y=abs(a.numerator),a.denominator;t=0
    while x%p==0:x//=p;t+=1
    while y%p==0:y//=p;t-=1
    return t

def residue(a,m):
    a=Fr(a);return a.numerator*pow(a.denominator,-1,m)%m

def local(C,p):
    r,s=C.rows,C.cols;h=max(0,max(-vp(a,p) for a in C));m=p**(h+1)
    gens=[tuple(residue(C[i,j]*p**h,m)for i in range(r))for j in range(s)]
    return h,m,gens

def enumerate_group(gens,mods,cut=10000):
    zero=(0,)*len(mods); seen={zero};todo=deque([zero])
    while todo:
        a=todo.popleft()
        for g in gens:
            b=tuple((x+y)%m for x,y,m in zip(a,g,mods))
            if b not in seen:
                if len(seen)>=cut:return None
                seen.add(b);todo.append(b)
    return seen

def template_defect(C):
    d=lcm(*(int(a.q)for a in C))
    Z=(d*C).applyfunc(int);H=hermite_normal_form(Z.row_join(d*eye(C.rows)))
    det=int(abs(H.det()));assert d**C.rows%det==0
    return d**C.rows//det,d,Z

def check_template(C,primes):
    delta,d,Z=template_defect(C);S=smith_normal_form(Z,domain=ZZ)
    diag=[S[i,i]for i in range(min(S.shape))if S[i,i]]
    gsets=[]; gs=[]; ms=[]
    for p in primes:
        h,m,gen=local(C,p);G=enumerate_group(gen,[m]*C.rows);assert G is not None
        nus=[vp(a,p)-vp(d,p)for a in diag]
        assert vp(delta,p)==sum(max(0,-v)for v in nus)
        assert len(G)==p**sum(max(0,1-v)for v in nus)==p**(vp(delta,p)+sum(v<=0 for v in nus))
        gsets.append(G);gs.append(gen);ms+=[m]*C.rows
    joint=[sum((g[j]for g in gs),())for j in range(C.cols)]
    J=enumerate_group(joint,ms)
    if J is None:return False
    assert len(J)==prod(map(len,gsets))
    return True

rng=random.Random(2322);checks=0
for r,s in ((1,1),(1,3),(2,2),(2,3)):
  for _ in range(12):
    C=Matrix(r,s,[Fr(rng.randrange(-4,5),rng.choice((1,2,3)))for _ in range(r*s)])
    assert check_template(C,(2,3));checks+=1
print('explicit local Smith capacity, common defect, joint CRT generator checks',checks,flush=True)

# Actual physical NO machine writes each bit in a separate work-tape cell,
# rejects without claiming a false YES, and exposes a complete paid record.
def native_no(word):
    q=len(word);rs=[]
    for i,b in enumerate(word):
        dest=q+1 if i+1==q else i+1
        # first work symbol 1/2 stores 0/1, first head moves right; input stays.
        rr=N.Row(dest,(b+1,0,0,0,0,1,2,1,1,1,1));rs.extend([rr]*972)
    rs=tuple(rs);E=N.serialize(rs,q,5);assert N.parse(E,5)==(q,rs)
    return E,(q,rs),Q.mark((1,))

def actual_no(E,ep,u,F):
    raw=Q.unmark(F);q,rs=ep;M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[P.snap(M)]
    while M.s<q:M.step();rows.append(P.snap(M))
    assert M.s==q+1
    z=Q.packet(P.build(E,raw,rows,len(Q.unmark(u)),None));assert Q.qcheck(E,u,F,bytearray(),z,ep)
    return z

def traceword(E,ep,u,F,z,b):
    rec=Q.decode(E,F,u,z,ep);assert rec is not None and not rec.yes and rec.t==b
    q,n,T=rec.q,rec.n,rec.t
    start=(q+2)*N.width(q)+T*(q+2+n+2+15*(T+1))
    pos=start+q+2+n+2+5*(T+1)
    return tuple(P.val(rec.trace[pos+2*i:pos+2*i+2])-1 for i in range(b))

def word_from_channel(v,b):
    # C has common denominator 6, p^h=2,3 respectively: convert each
    # local observed value back to numerator residues mod 4 and 9.
    a,bv=(v[0]*3)%4,(v[1]*2)%9
    y=(a*9*pow(9,-1,4)+bv*4*pow(4,-1,9))%36
    return tuple((y>>i)&1 for i in range(b)) if y<2**b else None

def channel(C,w):
    zs=[]
    for p in (2,3):
        h,m,gs=local(C,p);zs.extend(sum(gs[j][i]*w[j]for j in range(C.cols))%m for i in range(C.rows))
    return tuple(zs)

b=3;C=Matrix(1,b,[Fr(2**i,6) for i in range(b)])
gens=[channel(C,tuple(int(i==j)for i in range(b)))for j in range(b)]
alphabet=enumerate_group(gens,(4,9));assert len(alphabet)==36
# BEFORE reading any trace or simulating it: generate candidates from the
# known template alphabet (only residue possibilities, no packet guesses).
# Each unit CNF forces exact x; genuine raw verifier filters candidates.
ports=[];bits=0;taut=old.enc((((b-1,0),(b-1,1)),))
for x in product((0,1),repeat=b):
    F=old.enc(tuple(((i,v),)for i,v in enumerate(x)))
    candidates=[w for a in alphabet if (w:=word_from_channel(a,b)) is not None and Q.val(F,Q.mark(w))]
    assert candidates==[x]
    recovered=candidates[0]
    E,ep,u=native_no(x)
    # Real same-raw upgrade at unit F, and common raw taut across all x.
    for G in (F,taut):
        z=actual_no(E,ep,u,G);bits+=len(z)
        observed=traceword(E,ep,u,G,z,b);assert observed==x
        late=word_from_channel(channel(C,observed),b);assert late==x
        assert Q.qcheck(E,u,G,bytearray(),z,ep) and Q.val(G,Q.mark(late)) and not Q.qcheck(E,u,G,Q.mark(late),z,ep)
    ports.append((F,recovered))
print('actual genuine NO repeat-upgrade controls',2*len(ports),'native Q bits',bits,'pre-hit CRT enumeration',len(alphabet),'exact recovered unit witnesses',len(ports),flush=True)
# Two repaired actual native YES candidates, with witness selected from the
# pre-hit arithmetic alphabet, check both first and later same-raw challenges.
repaired=0;rbits=0
for F,w in (ports[0],ports[-1]):
    E,ep,u=old.compile_portfolio((w,));z,hit,t=old.run_portfolio(E,ep,u,(w,),F)
    assert hit==w and Q.qcheck(E,u,F,bytearray(),z,ep) and Q.qcheck(E,u,F,Q.mark(w),z,ep)
    repaired+=1;rbits+=len(z)
print('actual repaired native YES packets',repaired,'bits',rbits,flush=True)
# Rank-one precision can hide all b bits; exact image capacity exponential
# in width, not rank. All b=3 words above actually appeared as NO trace bits.
for b in range(1,9):
    C=Matrix(1,b,[Fr(2**i,2**(b-1))for i in range(b)])
    h,m,g=local(C,2);G=enumerate_group(g,(m,));d,_,_=template_defect(C)
    assert len(G)==2**b and d==2**(b-1)
    seen={sum(x[0]*v for x,v in zip(g,w))%m for w in product((0,1),repeat=b)}
    assert len(seen)==2**b
    if b>1:assert enumerate_group(g,(m,),cut=2**b-1) is None
print('rank-one full-precision observation capacity sharp through b=8, hard cutoff checked',flush=True)
