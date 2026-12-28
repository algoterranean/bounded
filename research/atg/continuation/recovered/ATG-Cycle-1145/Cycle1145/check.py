import random,itertools
random.seed(1145)
def mv(A,v,p): return tuple(sum(a*x for a,x in zip(row,v))%p for row in A)
def lin(B,c,w,p): return tuple(sum(c[k]*B[k][i] for k in range(len(B)))%p for i in range(w))
def coords(B,v,p):
    w=len(v); r=len(B)
    M=[[B[j][i]%p for j in range(r)]+[v[i]%p] for i in range(w)]
    pivot=0; cols=[]
    for j in range(r):
        q=next((i for i in range(pivot,w) if M[i][j]),None)
        if q is None: continue
        M[pivot],M[q]=M[q],M[pivot]
        inv=pow(M[pivot][j],-1,p)
        M[pivot]=[(x*inv)%p for x in M[pivot]]
        for i in range(w):
            if i!=pivot:
                a=M[i][j]
                M[i]=[(x-a*y)%p for x,y in zip(M[i],M[pivot])]
        cols.append(j);pivot+=1
    if any(not any(row[:-1]) and row[-1] for row in M):return None
    c=[0]*r
    for i,j in enumerate(cols):c[j]=M[i][-1]
    return tuple(c)
def cert(A,b,p):
    w=len(b);m=len(A)
    B=[None]*(m+1); H=[None]*(m+1); L=[None]*m
    B[m]=[b] if any(b) else []
    H[m]=[()] if any(b) else []
    for j in range(m-1,-1,-1):
        B[j]=[];H[j]=[]
        for bit in (0,1):
            for v,h in zip(B[j+1],H[j+1]):
                u=mv(A[j][bit],v,p)
                if coords(B[j],u,p) is None:
                    B[j].append(u);H[j].append((bit,)+h)
        L[j]=[[coords(B[j],mv(A[j][bit],v,p),p) for v in B[j+1]] for bit in (0,1)]
        for bit in (0,1):
            for v,c in zip(B[j+1],L[j][bit]):
                assert c is not None and lin(B[j],c,w,p)==mv(A[j][bit],v,p)
    return B,H,L
def eval_vec(A,b,h,p):
    for j in range(len(h)-1,-1,-1): b=mv(A[j][h[j]],b,p)
    return b
def check(A,b,p):
    B,H,L=cert(A,b,p);m=len(A);w=len(b)
    assert len(B[0])<=w
    for v,h in zip(B[0],H[0]): assert eval_vec(A,b,h,p)==v
    checks=0
    for h in itertools.product((0,1),repeat=m):
        c=(1,) if any(b) else ()
        for j in range(m-1,-1,-1): c=lin(L[j][h[j]],c,len(B[j]),p)
        v=eval_vec(A,b,h,p)
        assert lin(B[0],c,w,p)==v
        # Every linear row functional also reconstructs, and nonzero implies a nonzero pivot.
        u=tuple(random.randrange(p) for _ in range(w))
        dot=lambda v: sum(x*y for x,y in zip(u,v))%p
        assert dot(v)==sum(a*dot(z) for a,z in zip(c,B[0]))%p
        assert not dot(v) or any(dot(z) for z in B[0])
        checks+=1
    return checks
count=0; instances=0
for p in (2,3,5):
    for w in range(1,5):
        for _ in range(120):
            m=random.randrange(0,7)
            A=[[[tuple(random.randrange(p) for _ in range(w)) for _ in range(w)] for bit in range(2)] for j in range(m)]
            b=tuple(random.randrange(p) for _ in range(w))
            count+=check(A,b,p);instances+=1
# Exhaustive width-one binary matrices up to 4 layers, incl zero final vectors.
for m in range(5):
    for flat in itertools.product((0,1),repeat=2*m):
        A=[([ (flat[2*j],) ],[ (flat[2*j+1],) ]) for j in range(m)]
        for b in [(0,),(1,)]:
            count+=check(A,b,2);instances+=1
print(f'ordered suffix systems={instances}; history reconstruction & row-functional checks={count}; all passed')

def mm(A,B,p):
    return tuple(tuple(sum(a*b for a,b in zip(row,col))%p for col in zip(*B)) for row in A)
def flat(M):return tuple(x for row in M for x in row)
def mat(v,w):return tuple(tuple(v[i*w:(i+1)*w]) for i in range(w))
def eye(w):return tuple(tuple(int(i==j) for j in range(w)) for i in range(w))
def left_lift(A,p):
    w=len(A);d=w*w
    cols=[]
    for j in range(d):
        v=tuple(int(i==j) for i in range(d))
        cols.append(flat(mm(A,mat(v,w),p)))
    return tuple(zip(*cols))
def randmat(w,p):return tuple(tuple(random.randrange(p) for _ in range(w)) for _ in range(w))
def block_check(p,w,k):
    blocks=[[tuple(randmat(w,p) for _ in (0,1)) for j in range(3)] for t in range(k)]
    certs=[]
    for A in blocks:
        Ls=[tuple(left_lift(M,p) for M in pair) for pair in A]
        B,H,L=cert(Ls,flat(eye(w)),p)
        certs.append((B,H,L))
    # Interleaving formula-side matrices may be arbitrary.
    separators=[randmat(w,p) for _ in range(k+1)]
    def full(Ms):
        P=separators[0]
        for M,S in zip(Ms,separators[1:]):P=mm(mm(P,M,p),S,p)
        return P[0][0]
    pivots=list(itertools.product(*(range(len(B[0])) for B,_,_ in certs)))
    assert len(pivots)<=w**(2*k)
    pivot_G=[full([mat(certs[j][0][0][idx],w) for j,idx in enumerate(t)]) for t in pivots]
    checks=0
    for bits in itertools.product((0,1),repeat=3*k):
        co=[];actual=[]
        for j,(B,H,L) in enumerate(certs):
            h=bits[3*j:3*j+3];c=(1,)
            for d in range(2,-1,-1):c=lin(L[d][h[d]],c,len(B[d]),p)
            co.append(c)
            M=eye(w)
            for pair,bit in zip(blocks[j],h): M=mm(M,pair[bit],p)
            actual.append(M)
            assert flat(M)==lin(B[0],c,w*w,p)
        import math
        value=full(actual)
        assert value==sum(math.prod(co[j][idx] for j,idx in enumerate(t))*v for t,v in zip(pivots,pivot_G))%p
        assert not value or any(pivot_G)
        checks+=1
    return checks
bc=0;bi=0
for p in (2,3,5):
    for w in (2,3):
        for k in (1,2,3):
            for _ in range(3):
                bc+=block_check(p,w,k);bi+=1
print(f'interleaved tensor blocks={bi}; complete pivot expansions={bc}; all passed')
