"""Finite physical reservation/seed checks; toy base g is NOT strong."""
from itertools import product
from pathlib import Path
import sys
def N(m,k):return 4*(m+2)**(k+2)
def width(m,k):return (m+2)**k
def enc(f,k):return (1,)+f+(1,)+(0,)*(N(len(f),k)-len(f)-1)
def canon(y,k):
    m=0
    while N(m,k)+1<len(y):m+=1
    if N(m,k)+1!=len(y):return None
    f=y[1:1+m]
    return f if y==enc(f,k) else None
def base(s):return s+(sum(s)%2,)
def toycheck(f,t,w):
    return (t==0 and not any(f) and not w) or (t==1 and bool(f) and f[0]==1 and w==(1,)) or (t==2 and len(w)<=len(f) and w==f[::-1] and bool(f) and f[-1]==1)
def seed(f,t,r,k):
    W=width(len(f),k)
    h=(1,)*len(r)+(0,)*(W+1-len(r))
    p=r+(0,)*(W-len(r))
    z=(1,)+f+tuple(((t>>1)&1,t&1))+h+p
    return z+(0,)*(N(len(f),k)-len(z))
def G(s,k,check=toycheck):
    n=len(s);fallback=(0,)*(n+1)
    if not n:return fallback
    if s[0]==0:
        y=base(base(s[1:]))
        return fallback if canon(y,k) is not None else y
    m=0
    while N(m,k)<n:m+=1
    if N(m,k)!=n:return fallback
    f=s[1:1+m]; t=2*s[1+m]+s[2+m]
    W=width(m,k);i=m+3
    h=s[i:i+W+1]; p=s[i+W+1:i+2*W+1]
    r=0
    while r<len(h) and h[r]==1:r+=1
    if r>W or any(h[r:]) or any(p[r:]):return fallback
    return enc(f,k) if check(f,t,p[:r]) else fallback
nchecks=0
for k in (1,2):
    for m in range(1,5):
        for f in product((0,1),repeat=m):
            for t in range(3):
                for r in ((),(1,),f[::-1],(0,)):
                    s=seed(f,t,r,k); out=G(s,k)
                    assert len(out)==len(s)+1
                    assert (out==enc(f,k))==toycheck(f,t,r)
                    nchecks+=1
            s=(0,)*(N(m,k))
            assert canon(G(s,k),k) is None
            nchecks+=1
# Historical actual checker calibration, NOT ordinary EF numbering.
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2537_C2544/D2538'))
import ef_signed as EF
P=R/'C2545_C2552/R2545'; phi=tuple((P/'small.raw.bits').read_bytes()); proof=tuple((P/'small.ef.bits').read_bytes())
assert EF.check_ef(bytes(phi),bytes(proof))
def nativecheck(f,t,w,k):
    return t==2 and len(w)<=len(f)**k and EF.check_ef(bytes(f),bytes(w))
# k=1 long proof physically outside payload width; one actual short
# candidate is rejected. k=3 full historical fixture fits and is accepted.
assert len(proof)>width(len(phi),1)
assert G(seed(phi,2,proof[:len(phi)],1),1,lambda f,t,w:nativecheck(f,t,w,1))!=enc(phi,1)
k=3
assert len(proof)<=len(phi)**k
assert G(seed(phi,2,proof,k),k,lambda f,t,w:nativecheck(f,t,w,k))==enc(phi,k)
assert G(seed(phi,2,proof[:-1],k),k,lambda f,t,w:nativecheck(f,t,w,k))!=enc(phi,k)
print("exact physical toy branch/reservation checks",nchecks)
print("actual historical selected proof and cap/truncation branch checks",4)
