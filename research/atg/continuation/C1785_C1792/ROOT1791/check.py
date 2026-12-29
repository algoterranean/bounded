from itertools import product
# Explicit ordinary fixed-power arithmetic; paid base B = m+s+2.
n=0
for m,s,k,b,c in product(range(0,25),range(1,25),range(1,5),range(1,4),range(1,4)):
    B=m+s+2
    H=B**b
    hproof=H**k
    projected=(H+hproof+s+2)**c
    # H, hproof, s+2 each <= B^(bk) and 3 <= B^2, so exponent c(bk+2).
    E=c*(b*k+2)
    assert projected<=B**E
    n+=1
n2=0
for m,s,K in product(range(0,50),range(2,50),range(1,12)):
    if s>=m:
        # B<=3s and 3<=s^2; thus B^K<=s^(3K).
        assert (m+s+2)**K<=s**(3*K)
        n2+=1
print(f'{n} paid-padding bounds and {n2} eventual absorption bounds passed')
