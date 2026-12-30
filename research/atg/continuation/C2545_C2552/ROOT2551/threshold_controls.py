"""Actual literal circuit code embedding/restriction and finite recovery controls."""
import struct, sys, pathlib, random
from itertools import product
BASE=pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2521_C2528/ROOT2527'))
from controls import eval_code,tt,compile_sparse

def code(n,gates,out):
    return struct.pack('<III',n,len(gates),out)+b''.join(struct.pack('<BII',*g) for g in gates)

def parse(c):
    n,s,out=struct.unpack_from('<III',c)
    assert len(c)==12+9*s
    return n,[struct.unpack_from('<BII',c,12+9*i) for i in range(s)],out

def embed(c,n):
    m,g,out=parse(c);assert n>=m
    def tr(v):return v if v<m else n+v-m
    return code(n,[(op,tr(a),tr(b)) for op,a,b in g],tr(out))

def restrict(c,m):
    n,g,out=parse(c); assert 1<=m<=n
    # All high input bits fixed 0; one new explicit zero gate.
    def tr(v):return v if v<m else m if v<n else m+1+v-n
    return code(m,[(0,0,0)]+[(op,tr(a),tr(b)) for op,a,b in g],tr(out))

def randcode(n,s,r):
    gates=[]
    for i in range(s):
        gates.append((r.randrange(4),r.randrange(n+i),r.randrange(n+i)))
    return code(n,gates,r.randrange(n+s))

def all_codes(n,smax):
    # exhaustive real grammar incl arbitrary redundant gates; output can be any wire
    for s in range(smax+1):
        arr=[list(product(range(4),range(n+i),range(n+i))) for i in range(s)]
        for gates in product(*arr):
            for out in range(n+s):
                yield code(n,gates,out)

def check():
    r=random.Random(2551); cases=checks=0
    for m,n in [(2,6),(3,8),(4,10),(6,8),(7,16)]:
        for _ in range(120):
            c=randcode(m,r.randrange(0,15),r);d=embed(c,n)
            assert len(parse(d)[1])==len(parse(c)[1])
            for x in range(1<<m):
                assert eval_code(c,x)==eval_code(d,x)
                checks+=1
            c=randcode(n,r.randrange(0,15),r);d=restrict(c,m)
            assert len(parse(d)[1])==len(parse(c)[1])+1
            for x in range(1<<m):
                assert eval_code(c,x)==eval_code(d,x)
                checks+=1
            cases+=2
    print(f"actual literal embedding/restriction circuits={cases}; prefix bit matches={checks}")
    # Exhaustive finite actual circuit generator, not a scalable recovery claim.
    n=2;s=2;M=4
    table={};count=0
    for c in all_codes(n,s):
        y=tt(n,M,c);table.setdefault(y,c);count+=1
    missing=[y for y in range(1<<M) if y not in table]
    assert missing
    hit=next(iter(table))
    # Fixed two-round strategy: first proposal hit; second uses actual reply
    # data to choose one of the fully enumerated missing truth tables.
    asks=[hit,missing[sum(table[hit])%len(missing)]]
    recovered=[table.get(y) for y in asks]
    i=next(i for i,(y,c) in enumerate(zip(asks,recovered)) if c is None or tt(n,M,c)!=y)
    assert asks[i] in missing and i==1
    print(f"exhaustive actual n=2 budget=2 gate codes={count}; distinct prefixes={len(table)}; missing={len(missing)}; two-round first failure verified")
    # Scalar bit oracle B and compact mismatch index for every actual code.
    avoid=missing[0]
    refuters=0
    def B(j): return (avoid>>j)&1
    collector=sum(B(j)<<j for j in range(M))
    assert collector==avoid
    for c in all_codes(n,s):
        J=next(j for j in range(M) if eval_code(c,j)!=B(j))
        assert 0<=J<M and eval_code(c,J)!=((collector>>J)&1)
        refuters+=1
    print(f"actual compact mismatch-index oracle checks={refuters}")

    for k in range(1,10):
        for m in range(k+1,90):
            t=m//(k+1);n=1<<t; M=n**(k+1)
            assert M<=1<<m and (1<<(k*t))==n**k
            assert (k+1)*t <= m < (k+1)*(t+1)
            # Exponent slack numerical relation: epsilon m floor at worst k bits.
            assert (k*t+k)*(k+1) >= k*m
    print("power-prefix threshold and constant slack controls passed")
if __name__=='__main__':check()
