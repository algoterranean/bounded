from itertools import product,combinations
# GF(4) with irreducible x^2+x+1
def mul(a,b):
    out=0
    while b:
        if b&1:out^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return out
codes=[]
for a0,a1 in product(range(4),repeat=2):
    codes.append(tuple(((a0^mul(a1,a))&b).bit_count()%2 for a in range(4) for b in range(4)))
assert len(set(codes))==16
assert min(sum(v!=w for v,w in zip(x,y)) for x,y in combinations(codes,2)) >= 6
m=16;delta=6
profiles=0
for c in range(4):
    for cuts in combinations(range(m+c),c):
        if c:
            ends=(-1,)+cuts+(m+c,)
            ell=[ends[i+1]-ends[i]-1 for i in range(c+1)]
        else:ell=[m]
        assert sum(ell)==m
        sides=tuple(j%2 for j,l in enumerate(ell) for z in range(l))
        remote=[i for i in range(m) if sides[i]!=i%2]
        assert 2*len(remote)>=m-c-1
        groups={}
        for x in codes: groups.setdefault(tuple(x[i] for i in remote),[]).append(x)
        s=m-len(remote)
        for g in groups.values():
            h=len(g)
            if 2*delta>s: assert h*(2*delta-s)<=2*delta
        for x,y in combinations(codes,2):
            z=tuple((x[i] if i%2==0 else y[i]) for i in range(m))
            out=tuple((x[i] if sides[i]==0 else y[i]) for i in range(m))
            assert (out!=z)==any(x[i]!=y[i] for i in remote)
        profiles+=1
print('A284: 16 field codewords; 120 pair distances;',profiles,'phase profiles/splice checks')
