from itertools import product
from math import gcd,lcm
from fractions import Fraction
def val(x,p):
    k=0
    while x%p==0:
        k+=1;x//=p
    return k
controls=[0,0,0,0]
for m in range(1,8):
    for labels in product(range(3),repeat=m):
        # labels 0 neutral, 1 accepted positive, 2 accepted negative
        b=1 in labels;c=2 in labels
        if b and c:continue
        rows=[36]+[{0:36,1:18,2:12}[i] for i in labels]
        I=36 if not b else 18
        K=lcm(*(3**(1+(i==1)) for i in labels))
        assert val(I,3)==2
        assert 4*K==(12 if not b else 36)
        assert gcd(*rows)==36//(2**b*3**c)
        controls[0]+=3
        d=36
        bad=[r for r in rows if r%d]
        if bad:d=bad[0]
        assert all(r%d==0 for r in rows) and d in rows and d==gcd(*rows)
        controls[1]+=1
        for N in range(1,5):
            assert val(I**N,3)==2*N
            assert val(K**N,3)==(1+b)*N
            controls[2]+=2
        # explicit positive row maps from reordered/zero-padded canonical labels
        src=[36]+[18 if i==1 else 36 for i in labels]
        dst=[36]+list(reversed(src[1:]))+[36,36]
        def src_to_dst(i):return m-i+1 if i and src[i]==18 else 0
        def dst_to_src(j):return m-j+1 if 1<=j<=m and dst[j]==18 else 0
        assert all(src[i]==dst[src_to_dst(i)] for i in range(len(src)))
        assert all(dst[j]==src[dst_to_src(j)] for j in range(len(dst)))
        controls[3]+=len(src)+len(dst)
print("span/intersection, exact arithmetic learner, power, row transport:", *controls)
