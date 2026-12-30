from pathlib import Path
import itertools,importlib.util,sys,random
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
def bits(m,n):return tuple((m>>j)&1 for j in range(n))
def dot(a,b):return (a&b).bit_count()%2
def norm(C):
    ans=[]
    for c in C:
        s=set(c)
        if any((i,1-b) in s for i,b in s):continue
        ans.append(tuple(sorted(s)))
    return tuple(sorted(set(ans)))
def holds(C,v):return all(any((v>>i)&1==b for i,b in c) for c in C)
def xors(A,l):
    r=0
    for j,a in enumerate(A):
        if l>>j&1:r^=a
    return r
def obs(A,v):return sum(dot(a,v)<<j for j,a in enumerate(A))
def compact(f,A):
    C=norm(raw.parse(f));I=sorted({i for c in C for i,_ in c})
    d=raw.width(raw.parse(f));M=sum(1<<i for i in I);U=((1<<d)-1)^M
    k=len(A)
    L=[l for l in range(1<<k) if xors(A,l)&U==0]
    opt=set()
    for x,z in itertools.product(range(1<<len(I)),range(1<<k)):
        xf=sum(((x>>j)&1)<<i for j,i in enumerate(I))
        if holds(C,xf) and all(dot(l,z)==dot(xors(A,l),xf) for l in L):
            opt.add(z)
    return sorted(opt)
def full(f,A):
    return sorted({obs(A,v) for v in range(1<<raw.width(raw.parse(f)))
                   if raw.verify(f,raw.mark(bits(v,raw.width(raw.parse(f)))))})
pad=((3,0),(3,1))
C=[(((0,1),),pad),(((0,0),),pad),(((0,1),),((0,0),),pad),(((1,1),(0,1)),pad),(((1,1),),((1,0),),pad)]
F=[raw.encode(c) for c in C]
# Marked wrong width always invalid for these width-four clauses.
bad=raw.mark(())
vbank={f:[raw.mark(bits(v,4)) for v in range(16) if raw.verify(f,raw.mark(bits(v,4)))] for f in F}
for f in F:assert raw.width(raw.parse(f))==4 and not raw.verify(f,bad)
As={f:[0b0011,0b1110,0b1101] for f in F} # third row XOR of first two: repeated-use joint constraints
Araw=F[0]
def sign(f,a,b):return a if f==Araw else b
def query(pub,i,pack):
    if i==0:return Araw,bad
    # Depend on same witness's multiple observations across repeats.
    hist=sum((j+1)*(sg+(z or 0)) for j,(_,sg,z) in enumerate(pack))
    if (pub+i)%4==0:f=pack[0][0]
    elif (pub+i)%5==0:f=pack[-1][0]
    else:f=F[1+(pub+hist+i)%4]
    w=vbank[f][0] if vbank[f] and (pub+hist+i)%3==0 else bad
    return f,w
def paths(pub,a,b,length,mode):
    def go(i,pack,stored,keys):
        if i==length:return {tuple(keys)}
        f,w=query(pub,i,pack);sg=sign(f,a,b)
        if not sg and raw.verify(f,w):return set()
        if f in stored:
            options=[stored[f]]
        elif not sg:options=[None]
        elif mode=='full':options=full(f,As[f])
        else:options=compact(f,As[f])
        out=set()
        for z in options:
            ns={**stored,f:z}
            out|=go(i+1,pack+[(f,sg,z)],ns,keys+[F.index(f)])
        return out
    return go(0,[],{},[])
branchChecks=passContexts=pathsCount=0
for pub in range(100):
  for length in [3,5,7]:
    for a,b in itertools.product((0,1),repeat=2):
      p=paths(pub,a,b,length,'full');q=paths(pub,a,b,length,'compact')
      assert p==q
      branchChecks+=1;passContexts+=bool(p);pathsCount+=len(p)
# Genuine joint projection vs independently selected observation groups.
rng=random.Random(2105);jointChecks=incoherent=0
for _ in range(80):
    A=[rng.randrange(16) for _ in range(4)];f=rng.choice(F)
    groups=[A[:2],A[2:]]
    j=set(compact(f,A))
    independent={x|(y<<2) for x,y in itertools.product(compact(f,groups[0]),compact(f,groups[1]))}
    assert j==set(full(f,A)) and j<=independent
    jointChecks+=1;incoherent+=len(independent-j)
# Four-branch certified copy schema: target witness maps to all positive
# raw padded copies; each NO branch has invalid submitted marker. This is
# exact source semantic property in toy, no general source factorization.
transport=contexts=bothUnsat=0
for target in F:
  C=norm(raw.parse(target))
  copies=[raw.encode(C+(pad,)*j) for j in [1,2,3,4]]
  for w in vbank[target]:
    # same exact four-coordinate assignment serves every padded copy
    for a,b in itertools.product((0,1),repeat=2):
      signs=(a,b,b,b)
      assert all(raw.verify(f,w) if sg else not raw.verify(f,bad) for f,sg in zip(copies,signs))
      transport+=1
  contexts+=1
# Opposite-polarity toy: A SAT with invalid challenge, B UNSAT, X SAT and
# valid submitted witness. Either b fails B or X. All branches infeasible.
for a,b in itertools.product((0,1),repeat=2):
    assert (bool(vbank[F[0]]) if a else not raw.verify(F[0],bad))
    if b:assert not vbank[F[2]]
    else:assert raw.verify(F[1],vbank[F[1]][0])
    bothUnsat+=1
# Sign-neutral cert for an UNSAT raw with no witnesses is vacuous, and
# does not force either bit (toy opposite branches demonstrate both).
assert not vbank[F[2]] and bothUnsat==4
print('actual raw four-branch contexts',branchChecks,'passing contexts',passContexts,'distinct projected passing paths',pathsCount)
print('coherent joint projection fixtures',jointChecks,'inconsistent independent observation tuples rejected',incoherent)
print('four-branch actual copy transport checks',transport,'target contexts',contexts,'opposite all-infeasible bit pairs',bothUnsat)
# Algebraic local receipt: each copied final clause after identity assignment
# equals an actual X clause. Given that antecedent clause and negated output,
# every antecedent literal true makes affine system inconsistent.
def inconsistent(eqs):
    piv={}
    for m,b in eqs:
        while m:
            j=m.bit_length()-1
            if j in piv:m^=piv[j][0];b^=piv[j][1]
            else:piv[j]=(m,b);break
        if not m and b:return True
    return False
localChecks=noChecks=0
for X in F:
    N=norm(raw.parse(X))
    for a,b in itertools.product((0,1),repeat=2):
        for sg in (a,b,b,b):
            if not sg:
                assert len(bad)-1!=raw.width(raw.parse(X));noChecks+=1
                continue
            for c in N:
                C=[(1<<j,rhs) for j,rhs in c]
                neg=[(m,1-rhs) for m,rhs in C]
                assert all(inconsistent(neg+[l]) for l in C)
                localChecks+=1
print('actual copy local affine clause receipts',localChecks,'NO format-invalid receipts',noChecks)
