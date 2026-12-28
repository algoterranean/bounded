"""Exact small GF(3) controls for coefficient TT row spans and terminal-state lifts."""
import itertools, random
import numpy as np
K=3
rng=np.random.default_rng(1417)
random.seed(1417)

def rref(rows, width):
    a=np.array(rows,dtype=np.int64).reshape(-1,width)%K
    j=0
    for col in range(width):
        piv=next((i for i in range(j,len(a)) if a[i,col]),None)
        if piv is None: continue
        a[[j,piv]]=a[[piv,j]]
        a[j]=(a[j]*pow(int(a[j,col]),-1,K))%K
        for i in range(len(a)):
            if i!=j and a[i,col]: a[i]=(a[i]-a[i,col]*a[j])%K
        j+=1
        if j==len(a): break
    return a[:j]

def randtt(n):
    widths=[1]+[random.randint(1,4) for _ in range(n-1)]+[1]
    return [(rng.integers(0,K,size=(widths[t],widths[t+1])),rng.integers(0,K,size=(widths[t],widths[t+1]))) for t in range(n)]

def coeff(t, bits):
    v=np.ones((1,1),dtype=np.int64)
    for mats,b in zip(t,bits):v=(v@mats[b])%K
    return int(v[0,0])

def expand(t): return np.array([coeff(t,b) for b in itertools.product(range(2),repeat=len(t))],dtype=np.int64)

def implicit_rows(ts):
    basis=np.ones((1,len(ts)),dtype=np.int64)
    for k in range(len(ts[0])):
        widths=[t[k][0].shape[0] for t in ts]
        next_width=sum(t[k][0].shape[1] for t in ts)
        cuts=np.cumsum(widths)[:-1]
        rows=[]
        for v in basis:
            segs=np.split(v,cuts)
            for bit in range(2): rows.append(np.concatenate([(s@t[k][bit])%K for s,t in zip(segs,ts)]))
        basis=rref(rows,next_width)
    return basis

def tt_mul(a,b):
    out=[]
    for (a0,a1),(b0,b1) in zip(a,b):
        out.append((np.kron(a0,b0)%K,(np.kron(a0,b1)+np.kron(a1,b0)+np.kron(a1,b1))%K))
    return out

def brute_mul(a,b):
    out=np.zeros(len(a),dtype=np.int64)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i|j]=(out[i|j]+x*y)%K
    return out

def indicator_train(transitions,start,target):
    cores=[]
    for i,(b0,b1) in enumerate(transitions):
        a0=b0.copy();a1=(b1-b0)%K
        if i==0:
            a0=a0[start:start+1,:];a1=a1[start:start+1,:]
        if i==len(transitions)-1:
            a0=a0[:,target:target+1];a1=a1[:,target:target+1]
        cores.append((a0,a1))
    return cores

def evaltt(t,bits):
    v=np.ones((1,1),dtype=np.int64)
    for (a0,a1),b in zip(t,bits):v=(v@(a0+b*a1))%K
    return int(v[0,0])

rank_tests=product_tests=stream_tests=0
for n in range(1,8):
    for _ in range(35):
        ts=[randtt(n) for _ in range(random.randrange(1,8))]
        C=np.column_stack([expand(t) for t in ts])
        assert np.array_equal(rref(C,len(ts)),implicit_rows(ts))
        rank_tests+=1
        a,b=randtt(n),randtt(n)
        assert np.array_equal(expand(tt_mul(a,b)),brute_mul(expand(a),expand(b)))
        product_tests+=1
for n in range(1,8):
    for _ in range(15):
        widths=[random.randint(1,5) for __ in range(n+1)]
        ts=[]
        for i in range(n):
            mats=[]
            for bit in range(2):
                M=np.zeros((widths[i],widths[i+1]),dtype=np.int64)
                for j in range(widths[i]): M[j,random.randrange(widths[i+1])]=1
                mats.append(M)
            ts.append(tuple(mats))
        start=random.randrange(widths[0]);scalars=rng.integers(0,K,size=widths[-1])
        trains=[indicator_train(ts,start,target) for target in range(widths[-1])]
        for bits in itertools.product(range(2),repeat=n):
            s=start
            for mats,b in zip(ts,bits):s=int(np.argmax(mats[b][s]))
            vals=[evaltt(t,bits) for t in trains]
            assert vals==[int(j==s) for j in range(widths[-1])]
            assert sum(c*v for c,v in zip(scalars,vals))%K==scalars[s]
            stream_tests+=1
# Equality in interleaved terminal order: boundary memory 1 bit between pair,
# zero state needed between pairs (reject is represented by zero transition).
for m in range(1,7):
    local=[(np.array([[1,0]]),np.array([[-1,1]])%K),
           (np.array([[1],[0]]),np.array([[-1],[1]])%K)]
    t=local*m
    values=[]
    for bits in itertools.product(range(2),repeat=2*m):
        expected=int(all(bits[2*i]==bits[2*i+1] for i in range(m)))
        assert evaltt(t,bits)==expected
        stream_tests+=1
    # Reorder interleaved coefficient vector to x-half/y-half flattening.
    C=np.zeros((2**m,2**m),dtype=np.int64)
    for x in itertools.product(range(2),repeat=m):
        for y in itertools.product(range(2),repeat=m):
            C[int(''.join(map(str,x)),2),int(''.join(map(str,y)),2)]=coeff(t,tuple(v for pair in zip(x,y) for v in pair))
    assert len(rref(C,2**m))==2**m
print(f'GF(3) exact controls: {rank_tests} implicit row-span; {product_tests} quotient TT product; {stream_tests} streaming/equality evaluation; 6 equality flattening ranks.')
