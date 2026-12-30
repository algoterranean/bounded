"""Finite arithmetic calibration for exact J/F/H window criterion.
Not EF proof lengths. All synthetic lengths in exponent (log2) notation."""
def logQ(h):
    # For n=2^h, |n|=h+1, Q(n)=2^((h+1)^2)
    return (h+1)**2

def iterate(h,k):
    for _ in range(k):
        h=logQ(h)
    return h

def synthetic_test():
    count=0
    # J(n)=Q(n) everywhere, except sparse exact spikes n=2^b with J(n)=2Q(n).
    # Between adjacent powers, a spike can persist in F until next power.
    # At n=2^(b+1) maximum is again Q(n), so H(n)=Q(n).
    # Choose next spike beyond k finite H-iterations; all intervals are good.
    for k in range(1,15):
        for b in (8,11,16,64,128,1024):
            m=b+1
            hs=[iterate(m,j) for j in range(k+1)]
            next_spike=hs[-1]+1
            assert logQ(b)+1 < logQ(m)
            assert all(b<h<next_spike for h in hs)
            assert all(x<y for x,y in zip(hs,hs[1:]))
            # J(n)>=Q(n) at every point: no H-closed length cut containing
            # anchor can stay <= Q(anchor); second H step already overshoots.
            assert hs[2] > logQ(m) if k>=2 else iterate(m,2)>logQ(m)
            count+=1
    print(f"synthetic exact safe-window and quasi-cap-escape arithmetic: {count} controls")

def square_bound_test():
    cases=0
    for m in range(2,20):
        for d in range(1,13):
            r=(d-1).bit_length()
            cap=m
            for _ in range(r):
                cap=cap*cap+2
            assert cap>=m**d
            cases+=1
    print(f"fixed-polynomial closure under square step: {cases} controls")

def finite_rate_test():
    # Arbitrary finite monotone cumulative proof profiles and exact-length
    # good flags; equivalence of recursive closure window and generated set in
    # finite truncations. H is clipped only in this finite control.
    import random
    rng=random.Random(2543)
    cases=0
    for _ in range(500):
        N=100
        J=[rng.randrange(0,N+1) for _ in range(N+1)]
        F=[];v=0
        for x in J:v=max(v,x);F.append(v)
        H=lambda n:min(N,max(F[n],n*n+2))
        Q=lambda n:min(N,(n+1)**2)
        m=rng.randrange(1,20);k=rng.randrange(0,5)
        cap=m
        for j in range(k):cap=H(cap)
        window=all(J[n]<=Q(n) for n in range(m,cap+1))
        cut=any(J[n]>Q(n) for n in range(cap+1) if n>=m)
        assert window==(not cut)
        if m<=cap:
            assert all(F[n]<=H(cap) for n in range(cap+1))
        cases+=1
    print(f"finite synthetic cumulative exact-length gap controls: {cases}")

if __name__=='__main__':
    synthetic_test(); square_bound_test(); finite_rate_test()
