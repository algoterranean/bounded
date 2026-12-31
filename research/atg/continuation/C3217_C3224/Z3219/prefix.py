"""Exact prefix-search adapter for actual historical IPS packets.
Exhaustive finite counting simulates an arbitrary gap separator only on
small fixtures; NOT an implementation of prBPP=P or decision PIT."""
from pathlib import Path
from functools import lru_cache
from fractions import Fraction
import sys,itertools,contextlib,io
B=Path(__file__).resolve().parents[2];p=B/'C3049_C3056/Z3051/ips.py'
# Reuse actual archived syntax, field routines and raw parser only.
E={'__file__':str(p)}
exec(compile(p.read_text().split('\ncases=')[0],str(p),'exec'),E)
N=E['N'];enc=E['enc'];dec=E['dec'];code=E['code'];bits=E['bits'];val=E['val'];parser=E['parser'];irr=E['irr'];evalg=E['evalg'];pols=E['pols'];getirr=E['getirr']

def packet(F,G,n):
    raw=N.encode_formula(F);m=len(G)+(len(raw)+2).bit_length()+3
    f=getirr(m);return raw,enc([code(G),bits(f,m+1)]),m

def check_setup(F,raw,q,n):
    parts=dec(q)
    if parts is None or len(parts)!=2:return None
    G=parser(parts[0],n+len(F)+n);f=val(parts[1]);m=len(parts[1])-1
    if G is None or m<len(G)+(len(raw)+2).bit_length()+3 or not irr(f,m):return None
    return G,f,m

def rejection(F,G,f,m,n,s):
    if len(s)!=n*m:return False # malformed not accepted as valid point
    x=[val(s[j*m:(j+1)*m])for j in range(n)]
    return evalg(G,x+[0]*(len(F)+n),f)!=0 or evalg(G,x+pols(F,x,f),f)!=1

# Generic exact-cardinality oracle wrapper: estimates with a promise-gap
# separator that can behave adversarially within the uncertainty band.
def locate(L,bad,mode):
    @lru_cache(None)
    def mu(p):
        return Fraction(sum(bad(p+s)for s in itertools.product((0,1),repeat=L-len(p))),1<<(L-len(p)))
    delta=Fraction(1,64*(L+1));R=64*(L+1);queries=0
    def sep(p,a):
        nonlocal queries
        queries+=1;v=mu(p)
        if v>=a+delta:return True
        if v<=a-delta:return False
        # adversarial arbitrary answers in the promise gap
        return mode==1 or (mode==2 and (sum(p)+a.numerator)%2==0)
    def estimate(p):
        # Test polynomially many rational thresholds in unit interval.
        z=max((j for j in range(R+1)if sep(p,Fraction(j,R))),default=0)
        y=Fraction(z,R);assert abs(y-mu(p))<=2*delta
        return y
    if not sep((),Fraction(1,2)):
        assert mu(())==0 # fixtures actual polynomial identity promise
        return None,queries
    assert mu(())>=Fraction(7,8);p=()
    for j in range(L):
        a,b=p+(0,),p+(1,);ea,eb=estimate(a),estimate(b)
        q=a if ea>=eb else b
        assert mu(q)>=mu(p)-4*delta
        p=q
    assert bad(p);return p,queries

def main():
    # Small actual valid C for contradictory units: C=z_0+z_1.
    # False attempts include zero, one, and actual y_0 on SAT F.
    U=[[(0,True)],[(0,False)]];S=[[(0,True)]]
    cases=[(U,[(2,1,0),(2,2,0),(3,0,1)],True),(U,[(0,0,0)],False),(U,[(1,0,0)],False),(S,[(2,1,0)],False)]
    checks=queries=maxL=0
    for F,G,valid in cases:
        raw,q,m=packet(F,G,1);assert check_setup(F,raw,q,1)==(G,val(dec(q)[1]),m)
        if valid:assert all(not N.raw_verify(raw,(x,))for x in (0,1))
        f=val(dec(q)[1]);L=m;maxL=max(maxL,L)
        # Precompute EXACT rejection flag for each finite fixture seed.
        table={s:rejection(F,G,f,m,1,s)for s in itertools.product((0,1),repeat=L)}
        assert (not any(table.values()))==valid
        for mode in (0,1,2):
            w,calls=locate(L,table.__getitem__,mode);assert (w is None)==valid
            if w is not None:assert rejection(F,G,f,m,1,w)
            queries+=calls;checks+=1
        bad=check_setup(F,raw,q[:-1],1);assert bad is None
        print('actual IPS raw bits',len(raw),'packet bits',len(q),'field bits',m,'valid',valid,'rejection seeds',sum(table.values()),'of',len(table),flush=True)
    print('promise-prefix fixtures',checks,'threshold queries',queries,'max point bits',maxL)
if __name__=='__main__':main()
