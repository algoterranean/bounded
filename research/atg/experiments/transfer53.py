"""Small checks of rank transfer and offset coding."""
from itertools import product,combinations
cube=list(product(range(3),repeat=5))
V=[v for v in cube if v.count(0)>max(v.count(1),v.count(2))+2]
balls=[x for x in cube if any(sum(a!=b for a,b in zip(x,v))<=1 for v in V)]
assert len({tuple((a-x[0])%3 for a in x) for x in balls})==len(balls)
rows=[(1+sum(1<<(2*i+a) for i,a in enumerate(x) if a),sum(x)%3) for x in cube]
for mask in range(2048):
    counts=[0]*3
    for row,fiber in rows:
        counts[fiber]+=(mask & row).bit_count()%2
    assert min(counts)*len(cube)>=len(V)*sum(counts)
cases=0
for u,q in product((1,2,4,8,16),(1,2,4,8)):
    width=(u+q-1)//q
    for r in range(min(q,u)+1):
        for xs in combinations(range(u),r):
            unary,rest=[],[]
            for bucket in range(q):
                lows=[a%width for a in xs if a//width==bucket]
                unary.extend([1]*len(lows)+[0])
                rest.extend(lows)
            assert len(unary)<=2*q
            bucket=0
            got=[]
            for bit in unary:
                if bit:
                    got.append(bucket*width+rest[len(got)])
                else:
                    bucket+=1
            assert tuple(got)==xs
            cases+=1
print("transfer",len(V),len(balls),3*(mask+1),"offsets",cases)
