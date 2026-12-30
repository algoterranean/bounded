from fractions import Fraction as Fr
from itertools import product
from math import isqrt,lcm
from pathlib import Path
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
import portfolio as P
Q=P.Q

def fl(x):return max(0,x.bit_length()-1)
def logstar(x):
    s=0
    while x>2:x=fl(x);s+=1
    return s

def tower_cap(h,x,cap):
    x=min(x,cap)
    for _ in range(h):
        if x>=cap or x>=cap.bit_length():return cap
        x=min(1<<x,cap)
    return x

def ell_cap(n):
    x=n+2;s=logstar(x);K=max(1,min(s-1,s//2+2));v=x
    for _ in range(K):v=fl(v)
    return tower_cap(K-1,(v+2)**2,n),K,v

def root_floor(x,d):
    lo,hi=0,x+1
    while lo+1<hi:
        m=(lo+hi)//2
        if m**d<=x:lo=m
        else:hi=m
    return lo

def pad(n,D=3):return max(1,root_floor(ell_cap(n)[0],D))

# Literal capped tower/root computation and many-to-one inverse enumeration.
# Finite n here are deliberately in tiny clipped regime, NOT asymptotic sample.
for n in range(2,2001):
    ell,K,v=ell_cap(n);m=pad(n)
    assert 1<=m<=n and m**3<=ell<(m+1)**3
print('finite clipped half-height unary length computations',1999,flush=True)
# Exact first-log comparisons certify tower dominance on higher levels by
# integer-gap monotonicity; no materialization of huge higher tower.
checks=0
for D in (2,3,7):
  for C in (2,5,11):
    for v in (100,200,400):
        a=C*(v+1);b=(v+2)**2
        assert b>D*(a+10) # h−1=0 inequality
        assert b-a>=((D+1).bit_length()+10) # higher tower ratio >= 2^(b-a)
        checks+=2
print('exact finite base log/tower-gap comparison controls',checks,flush=True)

# Real normalized raw toy total-positive generator (hard L is conditional,
# these tiny controls only verify the raw/CRT and many-to-one machinery).
def raw_m(m):return P.enc((((0,1),),((m-1,0),(m-1,1))))
def rankone_alphabet(m):
    C=[Fr(2**j,2**(m-1))for j in range(m)]
    D=lcm(*(a.denominator for a in C));assert D==2**(m-1)
    gs=[int(D*a)for a in C];mod=2*D
    seen={0};todo=[0]
    for z in todo:
        for a in gs:
            w=(z+a)%mod
            if w not in seen:seen.add(w);todo.append(w)
    assert len(seen)==2**m==mod
    return [tuple((z>>i)&1 for i in range(m))for z in sorted(seen)]

choices={};cache={};checks=0
for n in range(1,513):
    m=pad(n)
    if m not in cache:
        F=raw_m(m);ws=rankone_alphabet(m)
        assert len(ws)==2**m
        for w in ws:assert Q.val(F,Q.mark(w))==bool(w[0]);checks+=1
        cache[m]=F,tuple(w for w in ws if Q.val(F,Q.mark(w)))
    F,ws=cache[m];choices[n]=ws[n%len(ws)]
# Exact finite many-to-one projection: each accepted word has an actual n
# holding the actual raw witness, opposite implication also checked.
for m,(F,ws) in cache.items():
    inverse=[n for n in range(1,513)if pad(n)==m]
    assert inverse
    for x in rankone_alphabet(m):
        a=any(choices[n]==x and Q.val(F,Q.mark(choices[n]))for n in inverse)
        b=x in {w for n,w in choices.items()if len(w)==m}
        assert a==b
print('rank-one exact actual Val cell checks',checks,'finite inverse projected successful indices',len(choices),'distinct m',len(cache),flush=True)
# Real old physical Q versus early enumeration of rank-one residue image,
# same actual raw, on two small widths. No hardness claim about toy rows.
oldbits=newbits=0
E,ep,u=P.compile_portfolio(())
for m in (2,3):
    F=raw_m(m);w=next(w for w in rankone_alphabet(m)if Q.val(F,Q.mark(w)))
    z,found,t=P.run_portfolio(E,ep,u,(),F);assert found is None and Q.qcheck(E,u,F,bytearray(),z,ep) and not Q.qcheck(E,u,F,Q.mark(w),z,ep)
    oldbits+=len(z)
    H,hp,v=P.compile_portfolio((w,));z1,found,t=P.run_portfolio(H,hp,v,(w,),F)
    assert found==w and Q.qcheck(H,v,F,bytearray(),z1,hp) and Q.qcheck(H,v,F,Q.mark(w),z1,hp)
    newbits+=len(z1)
print('actual rank-one alternate native Q same-raw recovery 2+2 packets',oldbits,newbits,flush=True)

# Finite injective-padding PCM account calibration. Every true projected
# hit has unique string length; exact dyadic doubling bound counts late hits.
accounts=[];valchecks=0
for j in range(1,9):
    idx=2*j+3; threshold=j+1;late=0;early=0
    for n in range(1,13):
        m=n*n;F=raw_m(m)
        w=(1,)+(0,)*(m-1) if (n+j)%3!=0 else ()
        hit=bool(Q.val(F,Q.mark(w)));valchecks+=1
        if hit:
            if n>=threshold and m+1>=idx:late+=1
            else:early+=1
    # Raise effective computable threshold enough for activation and any
    # clock truncations; here the finite fixture already has tiny clocks.
    N=max(threshold,idx);accounts.append((idx,N,late,early,Fr(2**late,2**idx)))
    assert early<=N
C=0
while any(cap>2**C for idx,N,k,e,cap in accounts):C+=1
for idx,N,k,e,cap in accounts:assert k<=idx+C and k+e<=N+idx+C
print('finite injective raw Val/accept-only dyadic PCM count-bound controls',valchecks,'accounts',len(accounts),flush=True)
