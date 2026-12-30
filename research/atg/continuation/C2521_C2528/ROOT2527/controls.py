"""Literal gate-code circuit truth-table prefix, sparse-output & tensor feature tests."""
from itertools import combinations, product
from math import ceil, log2
import random, struct

def subsets(m,d):
    for k in range(d+1):
        for t in combinations(range(m),k):
            yield sum(1<<j for j in t)

def compile_sparse(n,m,U):
    """Binary gate code: header n,count,out; op, in1, in2 per gate.
    Operands numbered inputs first, then prior gates. Gate 0 constant zero.
    Reuse all needed negated selector bits, then OR point indicators.
    First m lex inputs use only low ell bits, higher bits fixed zero."""
    ell=(m-1).bit_length()
    assert ell<=n and all(0<=i<m for i in U)
    gates=[]
    def add(op,a=0,b=0):
        gates.append((op,a,b)); return n+len(gates)-1
    out=add(0)
    if U:
        neg=[add(1,i,0) for i in range(ell)]
        for point in U:
            l=[i if point>>i&1 else neg[i] for i in range(ell)]
            val=l[0]
            for v in l[1:]:
                val=add(2,val,v)
            out=add(3,out,val)
    return struct.pack('<III',n,len(gates),out)+b''.join(struct.pack('<BII',*g) for g in gates)

def eval_code(code,x):
    n,s,out=struct.unpack_from('<III',code)
    assert len(code)==12+9*s and 0<=out<n+s
    vals=[x>>i&1 for i in range(n)]
    for k in range(s):
        op,a,b=struct.unpack_from('<BII',code,12+k*9)
        assert op<=3 and a<len(vals) and b<len(vals)
        vals.append(0 if op==0 else 1^vals[a] if op==1 else vals[a]&vals[b] if op==2 else vals[a]|vals[b])
    return vals[out]

def tt(n,m,code): return sum(eval_code(code,x)<<x for x in range(m))

def eval_poly(coeff,point,p): return sum(v for mask,v in coeff.items() if mask&point==mask)%p

def minimum_nonzero(coeff,p):
    return min((u for u,v in coeff.items() if v%p),key=lambda u:(u.bit_count(),u))

def check():
    r=random.Random(2527)
    total=0; evals=0; maxgates=0
    # Actual ordinary binary-coded circuits, full prefix truth tables.
    for n,m,d in [(6,17,2),(8,30,2),(10,55,2),(9,17,3)]:
        ell=(m-1).bit_length()
        S=list(subsets(m,d))
        for mask in S:
            inp=[i for i in range(m) if mask>>i&1]
            c=compile_sparse(n,m,inp)
            _,cnt,_=struct.unpack_from('<III',c)
            assert cnt<=1+ell+len(inp)*ell
            assert tt(n,m,c)==mask
            maxgates=max(maxgates,cnt)
            total+=1; evals+=m
        for p in [2,4,8,3,9,27,5,25]:
            for _ in range(100):
                coeff={mask:r.randrange(p) for mask in r.sample(S,min(40,len(S)))}
                if not any(coeff.values()): continue
                u=minimum_nonzero(coeff,p)
                code=compile_sparse(n,m,[i for i in range(m) if u>>i&1])
                assert eval_poly(coeff,tt(n,m,code),p)==coeff[u]%p!=0
    print(f"sparse literal circuits={total}; literal circuit evaluations={evals}; max gates={maxgates}; eight prime-power moduli")
    cases=0
    # Box-degree supports across 4 separate sources. No tensor-power annihilator
    # of bounded degree per block can vanish on all independent prefix outputs.
    m=8; d=2; k=4; small=list(subsets(m,d))
    for p in (2,4,8,16,3,9,27,81,25):
        for _ in range(250):
            coeff={}
            for j in range(25):
                U=sum(r.choice(small)<<(i*m) for i in range(k))
                coeff[U]=(coeff.get(U,0)+r.randrange(p))%p
            if not any(coeff.values()): continue
            U=minimum_nonzero(coeff,p)
            image=0
            for i in range(k):
                u=(U>>(i*m))&((1<<m)-1)
                c=compile_sparse(5,m,[j for j in range(m) if u>>j&1])
                image|=tt(5,m,c)<<(i*m)
            assert image==U and eval_poly(coeff,image,p)==coeff[U]%p!=0
            cases+=1
    print(f"replicated block low-weight nonvanishing controls={cases}; copies={k}")
    # Real modular valuation: choose 2^t multiple of coefficient before reducing.
    for p in (2,3,5):
        for s in range(1,6):
            mod=p**s
            for t in range(s):
                C={1:p**t,3:p**(s-1),7:p**(s-1)}
                if len(C)>0:
                    u=minimum_nonzero(C,mod)
                    assert eval_poly(C,u,mod)==p**t%mod
    print("valuation nonunit controls passed")
if __name__=="__main__":check()
