"""Integer checks for the proposed PI-10 weighted schedule. No machine simulation."""
if not __debug__:
    raise RuntimeError("enable assertions")

def schedule(n):
    L = (n+1).bit_length()  # ceil(log2(n+2))
    G = L.bit_length()      # ceil(log2(L+1))
    B = n*n//(L*G)
    J = B.bit_length()-1
    trials = fuel = costs = 0
    for j in range(1,J+1):
        for s in range(J+1):
            divisor = (1<<(j+s))*(s+1)**2
            f = B//divisor
            assert f*divisor <= B < (f+1)*divisor
            # Check the first possible missed prefix after rounding,
            # taking normalized time as its own witness.
            missing = max(n,f+1)
            assert (1<<s)*(s+1)**2 * missing * (1<<j) > B
            if f<n:
                continue
            trials += 1<<s
            fuel += f<<s
            costs += (j*j*f)<<s
    assert trials*n<=fuel<=2*B
    # sum j^2 / 2^j = 6; sum 1/(s+1)^2 < 2
    assert costs<=12*B
    return B,trials,fuel,costs

def ripple(limit):
    touches=0
    for i in range(1,limit+1):
        # Reverse order of countdown events, counting through the first set bit.
        touches+=(i&-i).bit_length()
        assert touches==2*i-i.bit_count()

if __name__=='__main__':
    ripple(100000)
    cases=sorted({(1<<k)+i for k in range(3,97) for i in (-2,-1,0,1)})
    for n in cases:
        schedule(n)
    print(len(cases),schedule(1<<16),schedule(1<<32))
