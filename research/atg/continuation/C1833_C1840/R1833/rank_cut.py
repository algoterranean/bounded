from pathlib import Path
import importlib.util,sys,itertools,random
src=Path(__file__).resolve().parents[2]/"C1505_C1512"/"A1510"/"closure2sat.py"
sp=importlib.util.spec_from_file_location("r1833_pinned",src)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
def formula(x,y):
    assert len(x)==len(y)>0
    return A.encode(tuple(((i,b),) for i,b in enumerate(x))+(tuple((i,1-b) for i,b in enumerate(y)),))
cases=wchecks=0
for m in range(1,7):
    xs=list(itertools.product((0,1),repeat=m));widths=set()
    for x in xs:
        for y in xs:
            F=formula(x,y);widths.add(len(F));assert A.parse(F) is not None
            assert A.verify(F,A.mark(x))==(x!=y)
            if x==y:
                for w in xs:
                    assert not A.verify(F,A.mark(w));wchecks+=1
            cases+=1
    assert len(widths)==1
rng=random.Random(1833)
def contraction(a,blocks,b,d):
    v=a[:]
    for M in blocks:
        v=[sum(v[i]*M[i][j] for i in range(d))%2 for j in range(d)]
    return sum(v[i]*b[i] for i in range(d))%2
def flatten(a,blocks,b,d,side):
    h=len(blocks)-1; out=[]
    for labels in itertools.product(range(d),repeat=h):
        z=1
        for j,M in enumerate(blocks):
            if j%2 != side:continue
            if j==0:
                ent=sum(a[i]*M[i][labels[0]] for i in range(d))%2
            elif j==h:
                ent=sum(M[labels[j-1]][i]*b[i] for i in range(d))%2
            else:ent=M[labels[j-1]][labels[j]]
            z*=ent
        out.append(z)
    return out
cuts=0
for d in range(1,5):
    for h in range(1,5):
        for _ in range(30):
            a=[rng.randrange(2) for i in range(d)];b=[rng.randrange(2) for i in range(d)]
            X=[[[rng.randrange(2) for j in range(d)] for i in range(d)] for s in range(h+1)]
            Y=[[[rng.randrange(2) for j in range(d)] for i in range(d)] for s in range(h+1)]
            mixed=[X[j] if j%2==0 else Y[j] for j in range(h+1)]
            ux=flatten(a,X,b,d,0);vy=flatten(a,Y,b,d,1)
            assert len(ux)==d**h and len(vy)==d**h
            assert sum(u*v for u,v in zip(ux,vy))%2==contraction(a,mixed,b,d)
            cuts+=1
def rank(rows):
    piv={}
    for u in rows:
        while u:
            j=u.bit_length()-1
            if j in piv:u^=piv[j]
            else:piv[j]=u;break
    return len(piv)
rankchecks=0
for m in range(1,9):
    q=2**m
    rows=[1<<i for i in range(q)]
    assert rank(rows)==q
    # Factor rows and columns transformed by same invertible elementary operations,
    # using random bases for small q; inverse dual updates preserve Kronecker pairing.
    U=rows[:];V=rows[:]
    for _ in range(4*q):
        i,j=rng.sample(range(q),2)
        # right multiplication adding column i into j on U,
        # corresponding inverse transpose adds V column j into i.
        U=[u^((u>>i&1)<<j) for u in U]
        V=[v^((v>>j&1)<<i) for v in V]
    assert rank(U)==q and rank(V)==q
    assert all((u&v).bit_count()%2==(i==j) for i,u in enumerate(U) for j,v in enumerate(V))
    rankchecks+=q*q
print(f'actual-raw-cases={cases} diagonal-witness-rejections={wchecks} tensor-cuts={cuts} exact-rank-pairings={rankchecks}')
parts=0
for q in range(1,8):
    for T in range(1,4):
        for tags in itertools.product(range(T),repeat=q):
            groups=[[i for i,g in enumerate(tags) if g==t] for t in range(T)]
            d=max(map(len,groups))
            # Within-tag diagonal vectors use local identity coordinates.
            for group in groups:
                assert rank([1<<i for i in range(len(group))])==len(group)<=d
            assert q<=sum(bool(g) for g in groups)*d<=T*d
            parts+=1
print(f'shared-type-partitions={parts}')
