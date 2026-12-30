"""Literal two-sorted-style one-hot circuit/valuation/input tables.
Local Match has only bounded number loops, no circuit-evaluation oracle."""
import random,struct

def code(n,gates,out):
    return struct.pack('<III',n,len(gates),out)+b''.join(struct.pack('<BII',*g) for g in gates)

def parse(c):
    n,g,o=struct.unpack_from('<III',c)
    assert len(c)==12+9*g
    return n,[struct.unpack_from('<BII',c,12+9*i) for i in range(g)],o

def local_apply(op,a,b):return 0 if op==0 else 1^a if op==1 else a&b if op==2 else a|b

def truth_row(c,j,s):
    n,gates,o=parse(c)
    v=[(j>>i)&1 for i in range(n)]
    for op,a,b in gates:v.append(local_apply(op,v[a],v[b]))
    v.extend([0]*(s-len(gates)))
    return v

def tables(c,s,M):
    n,gates,o=parse(c);assert len(gates)<=s and o<n+len(gates)
    g=gates+[(0,0,0)]*(s-len(gates)); W=n+s
    C=bytearray(s*(4+2*W)+W)
    def off(i):return i*(4+2*W)
    for i,(op,a,b) in enumerate(g):
        C[off(i)+op]=1;C[off(i)+4+a]=1;C[off(i)+4+W+b]=1
    C[s*(4+2*W)+o]=1
    X=bytes((j>>i)&1 for j in range(M) for i in range(n))
    V=bytes(v for j in range(M) for v in truth_row(c,j,s))
    Y=bytes(V[j*W+o] for j in range(M))
    return Y,bytes(C),X,V

def match(n,s,M,Y,C,X,V):
    W=n+s
    if (len(Y),len(C),len(X),len(V))!=(M,s*(4+2*W)+W,M*n,M*W):return False
    if any(x not in (0,1) for x in Y+C+X+V):return False
    def off(i):return i*(4+2*W)
    # Verify one-hot circuit fields using only bounded scans.
    for i in range(s):
        z=off(i)
        if sum(C[z:z+4])!=1:return False
        for a0 in (z+4,z+4+W):
            if sum(C[a0:a0+n+i])!=1 or any(C[a0+n+i:a0+W]):return False
    if sum(C[s*(4+2*W):])!=1:return False
    if any(X[:n]):return False
    # All rows of the input table are consecutive binary words, low bit first.
    for j in range(M-1):
        for i in range(n):
            carry=all(X[j*n+r] for r in range(i))
            if X[(j+1)*n+i]!=(X[j*n+i]^carry):return False
    # Local literal truth-table checks, no actual C execution inside verifier.
    for j in range(M):
        if V[j*W:j*W+n]!=X[j*n:j*n+n]:return False
        for i in range(s):
            z=off(i)
            for p in range(4):
                if not C[z+p]:continue
                for a in range(n+i):
                    if not C[z+4+a]:continue
                    for b in range(n+i):
                        if C[z+4+W+b] and V[j*W+n+i]!=local_apply(p,V[j*W+a],V[j*W+b]):return False
        for o in range(W):
            if C[s*(4+2*W)+o] and Y[j]!=V[j*W+o]:return False
    return True

def indexed_code(c,s,k):
    n,g,o=parse(c);W=n+s; row=4+2*W
    if k>=s*row:return int(k-s*row==o)
    i,t=divmod(k,row)
    op,a,b=g[i] if i<len(g) else (0,0,0)
    return int(t in (op,4+a,4+W+b))

def check():
    r=random.Random(2559); fixtures=0; comps=0; bad=0
    for n in (5,7,9,11):
        M=n*n;s=n
        for _ in range(8):
            gates=[(r.randrange(4),r.randrange(n+i),r.randrange(n+i)) for i in range(r.randrange(1,s+1))]
            c=code(n,gates,r.randrange(n+len(gates)))
            Y,C,X,V=tables(c,s,M)
            assert match(n,s,M,Y,C,X,V);fixtures+=1
            for k,b in enumerate(C):
                assert indexed_code(c,s,k)==b
                comps+=1
            for j in range(M):
                v=truth_row(c,j,s)
                for i,b in enumerate(v):
                    assert V[j*(n+s)+i]==b
                    comps+=1
                for i in range(n):
                    assert X[j*n+i]==((j>>i)&1)
                    comps+=1
            for idx,W in enumerate((Y,C,X,V)):
                tam=bytearray(W);tam[r.randrange(len(W))]^=1
                inp=[Y,C,X,V];inp[idx]=bytes(tam)
                assert not match(n,s,M,*inp)
                bad+=1
    print(f"literal two-sorted trace matches={fixtures}; compact-table indexed-bit matches={comps}; tampered table rejections={bad}")

if __name__=='__main__':check()
