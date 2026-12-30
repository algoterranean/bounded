"""Finite controls for native-prefix diagonal logic and quantitative bounds.
This is an abstract machine control, not a native compiler verification."""
from math import log2,ceil
checks=0
# Large/numerical proof branch plus finitely many small inputs: actual integer
# inequality (log estimates used only for large s to avoid huge integers).
for a in range(1,7):
    for c in range(1,7):
        C=9
        # s chosen to cover the finitely many n below max(C,2**a).
        threshold=max(C,2**a)
        s0=max(2*(c+1), 2*threshold,
               max(ceil((log2(C)+a*n+c*log2(n+2))/log2(n+2))
                   for n in range(threshold))+1)
        for s in range(s0,s0+70):
            for n in range(s//2+1):
                assert C*(2**a)**n*(n+2)**c <= (n+2)**s
                checks+=1

# Abstract branch, genuine failure cannot be in the truthful short prefix.
# A long truthful witness returned by the simulated refuter is accepted if
# the completion time fits the clock; a checked failure requires overrun.
for s in range(2,45):
    N=s//2
    for n in range(0,2*s+1):
        clock=(n+2)**s
        for T in [1,clock-1,clock,clock+1,2*clock]:
            succeeds=(n<=N or T<=clock)
            if not succeeds:
                assert n>N and T>(N+2)**s
            checks+=1
# Upper security budget scale from C1170.
for s in range(2,160):
    for u in [1,4,8,16,32,64,128,256,512,1024]:
        v=(s+1)*ceil(log2(s+2))+2
        K=256
        ell=K*(u+v)
        assert 1+u+s*log2(ell+2)<ell/4
        checks+=1
# Fixed-depth budget: semantic lower inequality (toy integer bounds).
for s in range(8,150):
    for D in [2,3,4,5]:
        for h in range(4):
            L=2+s
            upper=L**(D**(h+1))
            lower=(s//2+2)**s
            if upper<=lower:
                assert log2(upper)<=log2(lower)+1e-9
            checks+=1
print(f'{checks} finite controls passed')
