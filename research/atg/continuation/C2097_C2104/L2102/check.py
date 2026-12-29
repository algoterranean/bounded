"""Actual marked CNF signed-cut-rank SAT DP. Diagnostic, not native compiler."""
from pathlib import Path
import importlib.util,sys,itertools,random
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw2102',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
rng=random.Random(2102)
stats=dict(formulas=0,order_runs=0,greedy_runs=0,cut_checks=0,
           transition_checks=0,merged_witnesses=0,dominance_drops=0,
           brute_assignments=0,wide_examples=0,tight_profiles=0,component_runs=0)
def rank(rows):
    piv={}
    for a in rows:
        while a:
            j=a.bit_length()-1
            if j in piv:a^=piv[j]
            else:piv[j]=a;break
    return len(piv)
def mask(inds):return sum(1<<i for i in set(inds))
def literals(C,n):
    rows=[[0,0] for _ in range(n)]
    for i,c in enumerate(C):
        for j,b in c:rows[j][b]|=1<<i
    return rows
def cut(C,rows,pre):
    live=mask(i for i,c in enumerate(C) if any(j in pre for j,b in c) and any(j not in pre for j,b in c))
    r=rank(rows[j][b]&live for j in pre for b in (0,1))
    return live,r
def profile(C,O):
    rows=literals(C,len(O));pre=set();out=[cut(C,rows,pre)]
    for j in O:
        pre.add(j);out.append(cut(C,rows,pre))
    return out
def greedy(C,n):
    rows=literals(C,n);pre=set();remain=set(range(n));O=[]
    while remain:
        j=min(remain,key=lambda v:(cut(C,rows,pre|{v})[1],v))
        O.append(j);pre.add(j);remain.remove(j)
    return O
def component_order(C,n):
    parent=list(range(n))
    def root(v):
        while parent[v]!=v:
            parent[v]=parent[parent[v]];v=parent[v]
        return v
    for c in C:
        if c:
            a=root(c[0][0])
            for v,b in c:
                z=root(v)
                if z!=a:parent[z]=a
    groups={}
    for v in range(n):groups.setdefault(root(v),[]).append(v)
    O=[]
    for group in sorted(groups.values(),key=lambda a:a[0]):
        idx={v:j for j,v in enumerate(group)}
        sub=tuple(tuple((idx[v],b) for v,b in c) for c in C if c and c[0][0] in idx)
        m=len(group)
        first=list(dict.fromkeys(j for c in sub for j,b in c));first+=sorted(set(range(m))-set(first))
        opts=[list(range(m)),list(range(m-1,-1,-1)),first,greedy(sub,m)]
        best=min(opts,key=lambda o:(max(k for l,k in profile(sub,o)),o))
        O.extend(group[j] for j in best)
    return O
def output(F,O,dominance=False):
    C=raw.parse(F); assert C is not None
    n=raw.width(C);assert sorted(O)==list(range(n))
    if any(not c for c in C):return None,[],[]
    P=profile(C,O);rows=literals(C,n);pos={j:i for i,j in enumerate(O)}
    closed=[0 for _ in O]
    for i,c in enumerate(C):closed[max(pos[j] for j,b in c)]|=1<<i
    D={0:()};sizes=[1];profiles=[set(D)]
    for t,j in enumerate(O):
        live,r=P[t+1];new={}
        for a,w in D.items():
            for b in (0,1):
                stats['transition_checks']+=1
                sat=a|rows[j][b]
                if sat&closed[t]!=closed[t]:continue
                key=sat&live;v=w+(b,)
                if key in new:stats['merged_witnesses']+=1
                new[key]=min(v,new.get(key,v))
        if dominance:
            keep={a:w for a,w in new.items() if not any(a!=z and a&z==a for z in new)}
            stats['dominance_drops']+=len(new)-len(keep);new=keep
        D=new;sizes.append(len(D));profiles.append(set(D))
        # Number of possible subspaces bound.
        assert len(D)<=(r+1)*2**(r*r//4+r)
        stats['cut_checks']+=1
    if not D:return None,sizes,profiles
    assert set(D)=={0};w=D[0];a=[0]*n
    for j,b in zip(O,w):a[j]=b
    result=raw.mark(a);assert raw.verify(F,result)
    return result,sizes,profiles
def try_random(F):
    C=raw.parse(F);assert C is not None;n=raw.width(C)
    sats=[]
    for a in itertools.product((0,1),repeat=n):
        w=raw.mark(a)
        if raw.verify(F,w):sats.append(w)
        stats['brute_assignments']+=1
    first=list(dict.fromkeys(j for c in C for j,b in c));first+=sorted(set(range(n))-set(first))
    Oset=[list(range(n)),list(range(n-1,-1,-1)),first,greedy(C,n),component_order(C,n)];stats['greedy_runs']+=1;stats['component_runs']+=1
    O=list(range(n));rng.shuffle(O);Oset.append(O)
    for O in Oset:
        w,_,_=output(F,O);wd,_,_=output(F,O,True)
        assert bool(w)==bool(sats)==bool(wd)
        if sats and w is not None:
            assert w==min(sats,key=lambda a:tuple(a[i] for i in O))
        stats['order_runs']+=2
    stats['formulas']+=1
for n in range(0,8):
    for _ in range(75):
        C=tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(5))) if n else ()
                for _ in range(rng.randrange(12)))
        try_random(raw.encode(C))
# High width, active cut rank ≤1 in path order.
for n in (16,40,96,160,256):
    F=raw.encode(tuple(((j,0),(j+1,1)) for j in range(n-1))+(((0,1),),))
    C=raw.parse(F);O=list(range(n))
    assert max(r for l,r in profile(C,O))<=1
    w,_,_=output(F,O);assert raw.verify(F,w)
    stats['wide_examples']+=1
# Interleaved independent pairs: natural split rank M, component menu rank 1.
for M in (8,16,24,40):
    C=tuple(((j,1),(M+j,0)) for j in range(M));F=raw.encode(C)
    assert max(r for l,r in profile(C,list(range(2*M))))==M
    O=component_order(C,2*M)
    assert max(r for l,r in profile(C,O))==1
    w,_,_=output(F,O);assert raw.verify(F,w)
    stats['component_runs']+=1
# Rank r signed matrix with one row per nonzero x, one column per
# nonzero y, positive dot-product literal, common last suffix variable.
# All spans have distinct OR supports at the middle cut.
def gaussian(r,k):
    num=den=1
    for i in range(k):num*=2**r-2**i;den*=2**k-2**i
    assert num%den==0
    return num//den
for r in range(1,6):
    M=(1<<r)-1
    C=tuple(tuple((x-1,1) for x in range(1,M+1) if (x&y).bit_count()%2)+((M,1),)
            for y in range(1,M+1))
    F=raw.encode(C);C=raw.parse(F)
    P=profile(C,list(range(M+1)));assert max(k for l,k in P)==r and P[M][1]==r
    w,sizes,profiles=output(F,list(range(M+1)))
    expected=sum(gaussian(r,k) for k in range(r+1))
    assert sizes[M]==expected and raw.verify(F,w)
    assert expected>=2**(r*r//4)
    stats['tight_profiles']+=expected
print(stats)
