from math import log2
# Finite rescaling envelope C1131-style but varying code/degree <=m.
# Use symbolic exponent inequalities to avoid materializing tower-sized clocks.
checks=0
for k in range(0,8):
    r=k+4; L=r+k; B=2**r
    assert B>=L+3
    for C in [2,3,5,8]:
        D=2*C+3
        for m in [D**L+2,2*(D**L+2),10*(D**L+2)]:
            assert m>=D**L
            # log_2 bound d*(Dm)^L*log2(m+2) <= m^(L+3), <=m^B
            assert m*(D*m)**L*m<=m**(L+3)
            assert L+3<=B
            checks+=1
# Actual prime-power idempotents and composite CRT mismatches.
ids=0
for p in [2,3,5,7,11]:
    for b in range(1,4):
        q=p**b
        assert [x for x in range(q) if (x*x-x)%q==0]==[0,1]
        ids+=q
assert 4%2==0 and 4%3==1 and (4*4-4)%6==0 and 4 not in (0,1)
# Explicit runtime logarithm bound with raw encoding polynomial, slack chosen large enough.
# Work in logs to avoid generating giant circuits: n=2^(a*logm), d<=m.
win=0
for a in [16,32,64,128]:
    eps=8/a
    for k in [1,2,4,8]:
        for logm in [16,32,64,128]:
            # For n in [m^a,m^(ak)] log2(T) <= constant*m*log2(n)
            # Compare log2(log2(T)) <= logm+log2(64*logn) to eps/2*logn.
            for logn in [a*logm,a*k*logm]:
                assert logm+log2(64*logn) < (eps/2)*logn
                win+=1
print(f'{checks} symbolic finite rescaling checks; {ids} prime-power residue idempotent checks; 1 explicit CRT non-Boolean idempotent; {win} finite window exponent checks passed.')
