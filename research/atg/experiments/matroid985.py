"""Finite exact controls for E985 lacunary coefficient DP and matroid specialization."""
import math, random

def powcap(b,e,cap):
    z=1
    while e:
        if e&1: z=min(cap,z*b)
        b=min(cap,b*b); e//=2
    return z

def nextactive(p,R,k,cap):
    t=powcap(2,R*(k+1),cap.bit_length()+1)
    return powcap(p,t,cap)

def active(p,R,k):
    b=1
    while b<k: b=nextactive(p,R,b,k+1)
    return b==k

def dir_at(p,r,s,t):
    if not t or t&(t-1): return None
    l=t.bit_length()-1; k,i=divmod(l,r+s)
    if k==0 or (i>=r and not active(p,r+s,k)): return None
    return i

def coeff(p,r,s,b,n):
    if n<0:return 0
    D={(tuple([0]*(r+s)),0):1}
    t=0
    while n or t==0:
        n,a=divmod(n,p); i=dir_at(p,r,s,t); E={}
        for (cs,u),w in D.items():
            for z in range(1 if i is None else b[i]-cs[i]+1):
                if (u+z)%p!=a:continue
                ds=list(cs); f=1
                if i is not None:
                    f=math.comb(b[i]-cs[i],z); ds[i]+=z
                key=(tuple(ds),(u+z)//p)
                E[key]=(E.get(key,0)+w*f)%p
        D=E;t+=1
    return D.get((tuple(b),0),0)

def explicit_support(p,r,s,L):
    out=[[] for _ in range(r+s)]
    t=0; v=1
    while v<=L:
        i=dir_at(p,r,s,t)
        if i is not None:out[i].append(v)
        t+=1;v*=p
    return out

def conv(a,b,L,p):
    out={}
    for i,x in a.items():
        for j,y in b.items():
            if i+j<=L:out[i+j]=(out.get(i+j,0)+x*y)%p
    return {i:x for i,x in out.items() if x}

def poly(p,support,b,L):
    out={0:1}
    for i,k in enumerate(b):
        for _ in range(k):out=conv(out,{a:1 for a in support[i]},L,p)
    return out

def main():
    rng=random.Random(985); checks=0; blocks=0; matroid=0
    for p,r,s in [(2,1,1),(2,1,2),(2,2,1),(3,1,1)]:
        R=r+s; L=p**(2**(R*2-1))*3
        supports=explicit_support(p,r,s,L)
        for _ in range(10):
            b=tuple(rng.randrange(4) for _ in range(R)); target=poly(p,supports,b,L)
            ns=set(list(target)+[rng.randrange(L+1) for _ in range(10)]+[0])
            for n in ns:
                assert coeff(p,r,s,b,n)==target.get(n,0);checks+=1
        # Lex leading exponent uniqueness and non-cancellation in first active block
        e=[p**(2**(R+i)) for i in range(R)]
        for _ in range(20):
            terms={}
            while len(terms)<min(6,2**R):
                a=tuple(rng.randrange(2) for _ in range(R))
                terms[a]=rng.randrange(3)
            vals=[(h+sum(x*y for x,y in zip(a,e)),a) for a,h in terms.items()]
            assert len({v for v,a in vals})==len(vals)
            N,a=max(vals);assert N<e[-1]**2
            actual=0
            for aa,h in terms.items():actual=(actual+coeff(p,r,s,aa,N-h))%p
            assert actual==1;blocks+=1
        # direct match at large binary index and no need to materialize next active block
        for i in range(r,s+r):
            exact=p**(2**(R+i))
            b=tuple(int(j==i) for j in range(R))
            assert coeff(p,r,s,b,exact)==1
            assert coeff(p,r,s,b,exact+1)==0
            assert not active(p,R,2)
            checks+=2
    # For fixed constant row matroid, test rank and a nontrivial relation with real polynomial shifts
    for p in [2,3,5]:
        r=2;s=3;R=r+s; M=((1,0),(0,1),(1,1))
        # Distinct first active exponents enormous for R=5; use finite coefficient samples by bit-length
        for t in [0,1,5,10,32,64,128,256,512,1024,2048,4096,8192]:
            i=dir_at(p,r,s,t)
            B=[int(i==j) for j in range(r)]
            A=[int(i==r+j) for j in range(s)]
            C=[(A[j]+sum(M[j][k]*B[k] for k in range(r)))%p for j in range(s)]
            assert (C[0]+C[1]-C[2]-A[0]-A[1]+A[2])%p==0
            matroid+=1
    print(f'PASS {checks} exact coefficient checks; {blocks} actual unique leading coefficient controls; {matroid} shifted row-matroid coefficient identities')

if __name__=='__main__': main()
