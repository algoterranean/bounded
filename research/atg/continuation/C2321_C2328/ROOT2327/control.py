from pathlib import Path
from itertools import product
from math import floor
import random,sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import compile_portfolio,run_portfolio,enc,Q
rng=random.Random(2327)

# Integer log schedule: floor log d used rather than exact real logs;
# with d a power of two, no rounding and it remains a valid constant-factor variant.
cases=stages=0;min_h_ratio=1
for a,ap,b,r in product((2,3,5),(2,4),(2,9),(1,2,3,4)):
    R=4*a*ap;K=128*a
    for L in (36,48,60,72):
        d=1<<L;H=d*L//K
        Ls=[H//R**(r-i) for i in range(1,r+1)]
        B=Ls[0]//(8*a)
        prev=2*L
        for Li in Ls:
            # Explicit known context can occupy any part of upper bound; a fixed
            # O(log d) overhead is retained.
            x=ap*prev+b+L
            spent=a*x+b
            h=max(0,(Li-spent)//a-1)
            if Li<2*spent+4*a:break
            assert h>=Li//(2*a)-2
            assert spent+a*(h+1)<=Li
            assert spent+a*B<=Li
            # Sample lower actual next record log, or worst fully paid cap.
            prev=rng.randint(max(1,spent),Li) if rng.randrange(2) else Li
            assert prev<=Li
            min_h_ratio=min(min_h_ratio,h/Li);stages+=1
        else:cases+=1
        # Low raw clock: exact easy upper in log space, sample borderline r(F).
        for width in (0,1,(1<<(L//2)),B):
            # each actual declared variable occupies >=1 bit; choose raw length ≥width
            n=max(1,width);allowed=d*(n+2).bit_length()-d  # safe floor log
            assert a*width+a*(n+2).bit_length()+a*L <= allowed
print('adaptive exact arithmetic schedules',cases,'stages',stages,'minimum cap/ceiling',round(min_h_ratio,6),flush=True)

# The universal interpreter work accounting is independent of program semantics.
for h in range(21):
    unit=sum(2**l*2**(h-l) for l in range(h+1))
    assert unit==(h+1)*2**h
print('universal program/time schedule controls',21,flush=True)

def check_packet(E,u,F,z,ep):
    rec=Q.decode(E,F,u,z,ep)
    assert rec is not None
    q=ep[0];n=len(Q.unmark(F));T=rec.t;d=len(Q.unmark(u))
    trace_len=Q.P.shape(q,n,T)
    clock_len=(d+1)*(T+1)+1
    assert len(rec.trace)==trace_len and len(rec.clock)==clock_len
    fields=(T.bit_length(),1,trace_len,clock_len,len(rec.assignment))
    assert len(z)==2*sum(fields)+6
    assert T<=(n+2)**d
    return len(z)

# Actual historical same-raw NO initially passes invalid challenge and then
# fails the later genuine challenge. Host early program enumerates literal words
# independently of future packets. Native repair is literal portfolio compilation.
records=bits=0;tests=0
for truth in ((0,1),(1,0)):
    F=enc(tuple(((i,b),) for i,b in enumerate(truth)))
    invalid=Q.mark(tuple(1-b for b in truth));good=Q.mark(truth)
    E,ep,u=compile_portfolio([])
    z,hit,T=run_portfolio(E,ep,u,[],F)
    assert hit is None and Q.qcheck(E,u,F,invalid,z,ep)
    assert not Q.qcheck(E,u,F,good,z,ep)
    bits+=check_packet(E,u,F,z,ep);records+=1
    early=None
    # Program-label toy is literal encoding of candidate bits, no future record.
    for x in product((0,1),repeat=len(truth)):
        tests+=1
        if Q.val(F,Q.mark(x)):early=x;break
    assert early==truth
    H,hp,v=compile_portfolio([early])
    zz,hit,T=run_portfolio(H,hp,v,[early],F)
    assert hit==truth and Q.qcheck(H,v,F,invalid,zz,hp) and Q.qcheck(H,v,F,good,zz,hp)
    bits+=check_packet(H,v,F,zz,hp);records+=1
print('actual historical immutable NO and early YES controls',records,'Q packets',bits,'bits',tests,'candidate Val checks',flush=True)
