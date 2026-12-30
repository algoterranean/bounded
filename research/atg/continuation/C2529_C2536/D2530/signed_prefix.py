"""D2522 literal shared-affine prefixes and checkable zero-boundary proof objects.
The proof objects record algebraic clauses and exhaustive boundary cases, not
native ER bytes. R2529 separately implements ER. Actual raw positive witnesses
and literal source equality here use the historical raw verifier."""
from pathlib import Path
from itertools import product
import sys,random
base=Path(__file__).resolve().parents[2]/'C2521_C2528/D2522'
sys.path.insert(0,str(base))
import separator as S
from separator import basis,span_inter,tree_span,evaluator,eval_cnf,projection,parametrize,raw_compile,lift,dot,Node,TooWide,balanced,solve

def linear_combo(vs,v):
    P={}
    for i,x in enumerate(vs):
        m=x;c=1<<i
        while m:
            p=m&-m
            if p not in P:P[p]=(m,c);break
            y,a=P[p];m^=y;c^=a
    m=v;c=0
    while m:
        p=m&-m
        if p not in P:return None
        y,a=P[p];m^=y;c^=a
    return c

def xor_combo(vs,c):
    assert 0<=c<1<<len(vs)
    out=0
    for i,v in enumerate(vs):
        if c>>i&1:out^=v
    return out

def prune(t,limit):
    if isinstance(t,int):return t if t<limit else None
    l,r=map(lambda u:prune(u,limit),t)
    return r if l is None else l if r is None else (l,r)

def flats_literal(C,forms):
    # Every original clause occurrence, no antichain/global deletion. Keep
    # tautological inconsistent falsification sets, which never yield leaf zeros.
    return [tuple((forms[i][0],forms[i][1]^1^sig) for i,sig in c) for c in C]

def make_certificate(node,d):
    p={}
    if node.children is None:
        for s,c in node.count.items():
            if c:continue
            hs=[]
            for v,b in node.flat:
                co=linear_combo(node.W,v)
                assert co is not None and xor_combo(s,co)==b
                hs.append(co)
            p[s]=('leaf',tuple(hs))
        return (p,None)
    L,R=node.children
    for s,c in node.count.items():
        if c:continue
        cases={}
        for a in L.states:
            for b in R.states:
                U=L.W+R.W;bits=a+b
                z=evaluator(U,bits,d)
                if z is None:
                    aug=[v|(e<<d) for v,e in zip(U,bits)]
                    co=linear_combo(aug,1<<d);assert co is not None
                    cases[a,b]=('inconsistent',co);continue
                cur=S.evaluate(node.W,z)
                if cur!=s:
                    j=next(j for j in range(len(s)) if cur[j]!=s[j])
                    co=linear_combo(U,node.W[j]);assert co is not None
                    cases[a,b]=('mismatch',j,co);continue
                assert not (L.count[a] and R.count[b])
                cases[a,b]=('left',) if not L.count[a] else ('right',)
        p[s]=('fork',cases)
    return p,(make_certificate(L,d),make_certificate(R,d))

def all_bits(k):return tuple(product((0,1),repeat=k))

def verify_certificate(t,flats,d,B,cert,outside=(),stats=None):
    # Independently recompute boundary spaces; no counts and no call to Node.
    # Each accepted state is justified by local checked parity identities and
    # already accepted child exclusions. Root empty assignment required.
    p,ch=cert
    U=tree_span(t,flats,d);W=span_inter(U,outside,d)
    assert (1<<len(W))<=B
    assert all(len(s)==len(W) and set(s)<={0,1} for s in p)
    if isinstance(t,int):
        assert ch is None
        for s,(tag,cos) in p.items():
            assert tag=='leaf' and len(cos)==len(flats[t])
            for (v,b),co in zip(flats[t],cos):
                assert xor_combo(W,co)==v and xor_combo(s,co)==b
                if stats is not None:stats['leaf parity']+=1
        return W,set(p)
    l,r=t;Lu,Ru=tree_span(l,flats,d),tree_span(r,flats,d)
    assert ch is not None and len(ch)==2
    WL,ZL=verify_certificate(l,flats,d,B,ch[0],basis(outside+Ru,d),stats)
    WR,ZR=verify_certificate(r,flats,d,B,ch[1],basis(outside+Lu,d),stats)
    X=WL+WR
    for s,(tag,cases) in p.items():
        assert tag=='fork'
        assert set(cases)==set(product(all_bits(len(WL)),all_bits(len(WR))))
        for (a,b),case in cases.items():
            bits=a+b;tag,*args=case
            if tag=='inconsistent':
                co,=args
                assert xor_combo(X,co)==0 and xor_combo(bits,co)==1
            elif tag=='mismatch':
                j,co=args
                assert 0<=j<len(W)
                assert xor_combo(X,co)==W[j] and xor_combo(bits,co)!=s[j]
            elif tag=='left':assert not args and a in ZL
            elif tag=='right':assert not args and b in ZR
            else:raise AssertionError(tag)
            if stats is not None:stats[tag]+=1
    return W,set(p)

def prefix_query(C,rows,n,h,t,limit,B):
    assert 0<=limit<=len(C) and B>=1 and sorted(S.leaves(t))==list(range(len(C)))
    rr,piv=projection(rows,n,h)
    assert rr is not None # Separate inconsistent-projection branch R2521.
    d,forms=parametrize(rr,piv,n);flats=flats_literal(C,forms)
    tt=prune(t,limit)
    if tt is None:
        assert limit==0
        return lift([],rows,n,h,rr,piv,0),None
    node=Node(tt,flats,d,(),B)
    if node.count[()]:
        eq=node.witness_eq((),d)
        z=evaluator(tuple(v for v,b in eq),tuple(b for v,b in eq),d)
        return lift(C[:limit],rows,n,h,rr,piv,z),None
    return None,make_certificate(node,d)

def verify_raw_negative(raw,C,rows,n,h,t,limit,B,cert,stats):
    # Actual literal binding; malformed changes reject.
    assert 0<=limit<=len(C) and B>=1 and sorted(S.leaves(t))==list(range(len(C)))
    assert raw==raw_compile(C[:limit],rows,n,h)[0]
    rr,piv=projection(rows,n,h);assert rr is not None
    d,forms=parametrize(rr,piv,n);F=flats_literal(C,forms)
    tt=prune(t,limit);assert tt is not None
    W,Z=verify_certificate(tt,F,d,B,cert,stats=stats)
    assert W==() and () in Z

def controls():
    rng=random.Random(2530);stats=dict.fromkeys(['leaf parity','inconsistent','mismatch','left','right'],0)
    positives=negatives=prefixes=widthchecks=0
    for _ in range(120):
        d=rng.randrange(1,7);n=d;h=0;rows=[]
        C=[tuple((j,rng.randrange(2)) for j in rng.sample(range(n),rng.randrange(0,n+1))) for _ in range(rng.randrange(1,10))]
        t=balanced(list(range(len(C))));forms=tuple((1<<i,0) for i in range(n));flats=flats_literal(C,forms)
        B=1<<S.width(t,flats,d)
        for j in range(len(C)+1):
            tr=prune(t,j);prefixes+=1
            if tr is not None:
                assert S.width(tr,flats,d)<=B.bit_length()-1;widthchecks+=1
            pos,cert=prefix_query(C,rows,n,h,t,j,B)
            truth=any(eval_cnf(C[:j],z) for z in range(1<<n))
            assert (pos is not None)==truth
            if pos:positives+=1
            else:
                raw=raw_compile(C[:j],rows,n,h)[0]
                verify_raw_negative(raw,C,rows,n,h,t,j,B,cert,stats);negatives+=1
                # Tamper root state justification by deleting the unique case.
                if cert[0][()][0]=='fork':
                    bad=dict(cert[0]);cases=dict(bad[()][1]);cases.pop(next(iter(cases)))
                    bad[()]=('fork',cases)
                    try:verify_raw_negative(raw,C,rows,n,h,t,j,B,(bad,cert[1]),None)
                    except AssertionError:pass
                    else:raise AssertionError('incomplete case split accepted')
    # Actual shared dense affine parity c on 8 free bits and two independent
    # private core forms x,y. No units; 4 clauses jointly contradictory.
    # Prefixes 0..3 SAT and last UNSAT; original source retained at every i.
    d=10;copies=3;n=d+copies;h=0
    cform=sum(1<<(copies+i) for i in range(8))
    rows=[(1|cform,0),((1<<1)|(1<<(copies+8)),0),((1<<2)|(1<<(copies+9)),0)]
    C=[((0,1),(1,1)),((0,1),(1,0)),((0,0),(2,1)),((0,0),(2,0))]
    t=((0,1),(2,3));rr,piv=projection(rows,n,h);dd,forms=parametrize(rr,piv,n);F=flats_literal(C,forms)
    B=1<<S.width(t,F,dd)
    assert B==4
    for j in range(5):
        pos,cert=prefix_query(C,rows,n,h,t,j,B)
        assert (pos is not None)==(j<4)
        if cert:
            raw=raw_compile(C[:j],rows,n,h)[0]
            verify_raw_negative(raw,C,rows,n,h,t,j,B,cert,stats)
    print(f'PASS {prefixes} literal prefixes ({positives} actual marked Val witnesses, {negatives} actual zero table receipts without count recheck), {widthchecks} inherited width checks, tampered case deletion rejected; shared dense parity 4-clause actual row, first zero prefix 4, paid B={B}, literal raw bytes={len(raw)}.')
    print('Checked proof records:',stats)
if __name__=='__main__':controls()
