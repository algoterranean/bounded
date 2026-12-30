from itertools import product
from random import Random

OPEN, CLOSE, POS, NEG, STROKE, END = "000","001","010","011","100","101"

def encode(clauses):
    return "".join(OPEN+"".join((POS if sign else NEG)+STROKE*var+END
                        for var,sign in clause)+CLOSE for clause in clauses)+"1"

def parse(raw):
    if not raw or raw[-1]!="1" or (len(raw)-1)%3: raise ValueError("marker or token length")
    toks=[raw[i:i+3] for i in range(0,len(raw)-1,3)]
    clauses=[]; i=0
    while i<len(toks):
        if toks[i]!=OPEN: raise ValueError("opening token")
        i+=1; clause=[]
        while i<len(toks) and toks[i]!=CLOSE:
            if toks[i] not in (POS,NEG): raise ValueError("sign")
            sign=toks[i]==POS; i+=1; start=i
            while i<len(toks) and toks[i]==STROKE: i+=1
            n=i-start
            if n<1 or i==len(toks) or toks[i]!=END: raise ValueError("literal")
            clause.append((n,sign)); i+=1
        if i==len(toks): raise ValueError("no close")
        clauses.append(clause); i+=1
    return toks,clauses

def direct_matrix(raw):
    # Validate with independent reference grammar; compute matrix from individual
    # token addresses and local bounded lookups, not parser clause counters.
    toks,_=parse(raw)
    N=max(1,(len(raw)-1)//3)
    active=tuple(i<len(toks) and toks[i]==OPEN for i in range(N))
    pos=[0]*(N*N); neg=[0]*(N*N)
    for j, token in enumerate(toks):
        if token not in (POS,NEG): continue
        k=next(k for k in range(j+1,len(toks)) if toks[k]!=STROKE)
        assert toks[k]==END and k>j+1
        v=k-j-1
        i=max(i for i in range(j) if toks[i]==OPEN)
        assert not any(toks[u]==CLOSE for u in range(i+1,j))
        (pos if token==POS else neg)[i*N+(v-1)]=1
    return N,active,tuple(pos),tuple(neg)

def eval_old(raw,a):
    _,clauses=parse(raw)
    m=max((v for row in clauses for v,_ in row),default=0)
    assert len(a)==m
    return all(any(a[v-1]==b for v,b in c) for c in clauses)

def eval_matrix(mat,a):
    N,active,pos,neg=mat
    assert len(a)==N
    return all(not active[i] or any((pos[i*N+j] and a[j]) or
          (neg[i*N+j] and not a[j]) for j in range(N)) for i in range(N))

def max_id(mat):
    N,active,pos,neg=mat
    return max((j+1 for i in range(N) if active[i] for j in range(N)
                if pos[i*N+j] or neg[i*N+j]),default=0)

# small exhaustive source formulas, including empty clauses and duplicates;
# padding bits beyond greatest id varied independently in controls.
lits=list(product(range(1,4),(False,True)))
clauses=[()] + [(l,) for l in lits]+list(product(lits,repeat=2))
forms=[()] + [(c,) for c in clauses]+list(product(clauses,repeat=2))
n_forms=transports=0
rng=Random(2383)
for f in forms:
    raw=encode(f)
    mat=direct_matrix(raw)
    N=mat[0]
    m=max((v for c in f for v,_ in c),default=0)
    assert max_id(mat)==m
    for a in product((False,True),repeat=m):
        aa=a+(False,)*(N-m)
        ab=a+tuple(bool(rng.getrandbits(1)) for _ in range(N-m))
        assert eval_old(raw,a)==eval_matrix(mat,aa)==eval_matrix(mat,ab)
        assert eval_old(raw,ab[:m])==eval_matrix(mat,ab)
        transports+=2
    n_forms+=1
bad=("", "0", "0001", "0001010011", "0000101010011","1111","0000010")
for b in bad:
    try: direct_matrix(b)
    except ValueError: pass
    else: raise AssertionError(("accepted malformed",b))

selectors=0
for N in range(1,12):
    for y in product((False,True),repeat=N):
        if not y[0]: t=0; assert not y[t]
        elif y[-1]: t=N-1; assert y[t]
        else:
            t=next(i for i in range(1,N) if not y[i])
            assert y[t-1] and not y[t]
        selectors+=1
print("actual marked CNF formulas:",n_forms)
print("literal witness transports:",transports)
print("malformed guards:",len(bad))
print("ambient finite boundary selectors:",selectors)
