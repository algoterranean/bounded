"""Finite control for L917's actual balanced monotone heap reduction.

Checks supplied-prefix reconstruction against direct heap evaluation, and
reverse one-hot/prefix projections. Not a bounded-arithmetic proof.
"""
from itertools import product


def ceil_pow2(n):
    return 1 << (max(1,n)-1).bit_length()


def fixture(q, bits):
    t = len(bits)
    N = ceil_pow2(t)
    h = N.bit_length()-1
    B = ceil_pow2(q)
    b = B.bit_length()-1
    c = b+1
    P = ceil_pow2((t+1)*q+1)
    a = P*(N**c)
    top = P.bit_length()-1
    bottom = c*h
    G = [0]*(2*a)  # 1 AND, 0 OR
    I = [0]*a
    predicted = [0]*(2*a)
    prefix = [0]
    for bit in bits:
        prefix.append((prefix[-1]+bit)%q)
    occurrences = {}

    def metadata(v):
        d = v.bit_length()-1
        path = bin(v)[3:]  # heap root bit stripped
        if d < top:
            return ("host", path)
        slot = int(path[:top] or "0", 2)
        path = path[top:]
        if slot >= (t+1)*q:
            return ("const", int(slot==(t+1)*q))
        j,k = divmod(slot,q)
        l,r = 0,N
        while len(path)>=c:
            x=int(path[:b],2)
            side=int(path[b],2)
            path=path[c:]
            if x>=q:
                return ("const",0)
            mid=(l+r)//2
            if side==0: r=mid; k=x
            else: l=mid; k=(k-x)%q
        return ("real",j,k,l,r,path)

    def residue(j,l,r):
        return (prefix[min(r,j)]-prefix[min(l,j)])%q

    def slot_root(s):
        if s==(t+1)*q: return 1
        if s>(t+1)*q: return 0
        j,k=divmod(s,q)
        return int(prefix[j]==k)

    for v in range(1,2*a):
        meta=metadata(v)
        ty=meta[0]
        if ty=="host":
            path=meta[1]; d=len(path)
            s0=int(path or "0",2) << (top-d)
            s1=s0+(1 << (top-d))
            value=int(any(slot_root(s) for s in range(s0,s1)))
            gate=0
        elif ty=="const":
            value=meta[1]; gate=0
        else:
            _,j,k,l,r,path=meta
            if not path:
                occurrences.setdefault((j,l,r,k),[]).append(v)
            if r-l==1:
                assert not path and v>=a
                value=int(residue(j,l,r)==k); gate=0
            else:
                mid=(l+r)//2
                dp=len(path)
                aa=int(path or "0",2) << (b-dp)
                zz=aa+(1 << (b-dp))
                value=int(any(x<q and residue(j,l,mid)==x
                              and residue(j,mid,r)==(k-x)%q
                              for x in range(aa,zz)))
                gate=int(dp==b)
        predicted[v]=value
        if v>=a: I[v-a]=value
        else: G[v]=gate
    actual=[0]*(2*a)
    actual[a:]=I
    for v in range(a-1,0,-1):
        actual[v]=(actual[2*v]&actual[2*v+1]) if G[v] else (actual[2*v]|actual[2*v+1])
    assert actual==predicted and actual[1]==1
    roots=[]
    for j in range(t+1):
        vals=[actual[P+j*q+k] for k in range(q)]
        assert sum(vals)==1
        roots.append(vals.index(1))
    assert roots==prefix
    for (j,l,r,k),sites in occurrences.items():
        assert all(actual[v]==int(residue(j,l,r)==k) for v in sites)
    return 2*a-1, sum(len(v) for v in occurrences.values())

if __name__=="__main__":
    cases=nodes=occ=0
    for q in (2,3,5):
        for t in range(5):
            for bits in product((0,1), repeat=t):
                n,o=fixture(q,bits)
                cases+=1; nodes+=n; occ+=o
    print("PASS:",cases,"fixtures;",nodes,"actual heap nodes;",occ,"residue occurrence projections")
