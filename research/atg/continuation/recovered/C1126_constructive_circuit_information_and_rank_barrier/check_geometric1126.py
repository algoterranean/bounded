"""Finite exact grammar, verified self-reduction, and sparse-scale controls.
No tests are claimed to establish P/NP or nonstandard model independence.
"""
from itertools import product
from math import factorial
OPEN,CLOSE,POS,NEG,NAME,END=('000','001','010','011','100','101')
def encode(f):
    return ''.join(OPEN+''.join((POS if l>0 else NEG)+NAME*abs(l)+END for l in c)+CLOSE for c in f)
def parse(s):
    if len(s)%3 or set(s)-{'0','1'}: return None
    ts=[s[i:i+3] for i in range(0,len(s),3)]
    at=0; out=[]
    while at<len(ts):
        if ts[at]!=OPEN: return None
        at+=1; c=[]
        while at<len(ts) and ts[at]!=CLOSE:
            sign=ts[at]; at+=1
            if sign not in (POS,NEG): return None
            n=0
            while at<len(ts) and ts[at]==NAME: at+=1; n+=1
            if not n or at==len(ts) or ts[at]!=END: return None
            at+=1; c.append(n if sign==POS else -n)
        if at==len(ts): return None
        at+=1; out.append(c)
    return out
def vmax(f): return max((abs(l) for c in f for l in c),default=0)
def verify(f,b): return f is not None and all(any(b[abs(l)-1]==(l>0) for l in c) for c in f)
def sat(f):
    return f is not None and any(verify(f,b) for b in product([False,True],repeat=vmax(f)))

def word_units(u):return [[i+1 if b else -i-1] for i,b in enumerate(u)]
def equality_controls():
    count=0
    for v in range(1,7):
        zs=list(product([False,True],repeat=v))
        rows=[word_units(z) for z in zs]
        assert len({len(encode(r)) for r in rows})==1
        # Evaluate every half directly and compute its satisfying mask.
        masks=[]
        for i,r in enumerate(rows):
            raw=encode(r);assert parse(raw)==r
            mask=sum(1<<j for j,z in enumerate(zs) if verify(r,z))
            assert mask ==1<<i
            masks.append(mask)
        for i,a in enumerate(masks):
            for j,b in enumerate(masks):
                assert bool(a&b)==(i==j);count+=1
    print(f'{count} equality submatrix entries')
def mask_cnf(mask,v):
    result=[]
    for j,z in enumerate(product([False,True],repeat=v)):
        clause=[-(i+1) if b else i+1 for i,b in enumerate(z)]
        # extra x1 is opposite (tautology) iff the assignment is allowed
        clause.append(-clause[0] if (mask>>j)&1 else clause[0])
        result.append(clause)
    return result
def gf2_rank(rows):
    piv={}
    for r in rows:
        while r:
            j=r.bit_length()-1
            if j not in piv:
                piv[j]=r;break
            r^=piv[j]
    return len(piv)
def intersection_controls():
    checks=0; parsechecks=0; signchecks=0
    for v in range(1,4):
        zs=list(product([False,True],repeat=v));N=2**v; M=2**N
        expected_clause_tokens=v*(v+1)//2+2*v+5
        encodings=[]; masks=[]
        for u in range(M):
            f=mask_cnf(u,v)
            raw=encode(f)
            assert len(raw)==3*N*expected_clause_tokens
            assert parse(raw)==f
            mask=sum(1<<i for i,z in enumerate(zs) if verify(f,z))
            assert mask==u
            encodings.append(raw);masks.append(mask);parsechecks+=1
        assert len(set(encodings))==M
        base=encodings[0]
        for u,raw in enumerate(encodings):
            positions=[i for i,(a,b) in enumerate(zip(base,raw)) if a!=b]
            expected=[(i+1)*3*expected_clause_tokens-10 for i in range(N) if (u>>i)&1]
            assert positions==expected
            signchecks+=1
        D=[];ND=[]
        for u in range(M):
            d=0;nd=0
            for v_ in range(M):
                truth=bool(masks[u]&masks[v_])
                assert truth==bool(u&v_)
                d|=int(not truth)<<v_;nd|=int(truth)<<v_;checks+=1
            D.append(d);ND.append(nd)
        assert gf2_rank(D)==M
        assert gf2_rank(ND)==M-1
        print(f'vars={v}, mask bits={N}, raw concatenated length={6*N*expected_clause_tokens}: ranks D={M}, ND={M-1}')
    print(f'{parsechecks} exact mask grammar/valuation checks, {signchecks} exact sign-coordinate checks, {checks} non-disjointness entries')
def rank_one_controls():
    # All nonzero factors u give pairwise distinct matrices u*ones.
    n=8
    mats=set()
    for u in range(1,2**n):
        matrix=tuple(((1<<n)-1) if u>>i&1 else 0 for i in range(n))
        assert gf2_rank(matrix)==1
        mats.add(matrix)
    assert len(mats)==(1<<n)-1
    print(f'{len(mats)} distinct rank-one matrices with arbitrary factor information')
if __name__=='__main__':
    equality_controls();intersection_controls();rank_one_controls()
