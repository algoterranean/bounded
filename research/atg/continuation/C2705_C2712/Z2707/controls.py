"""Exact historical marked CNF path compiler and witness projection/lift."""
from pathlib import Path
import itertools,random,sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
import outer as Q
sys.path.insert(0,str(R/'C2537_C2544/D2538'))
import ef_signed as EF

def raw(cs):
    return bytes(Q.mark(Q.N.encode_formula([[(abs(x)-1,x>0) for x in c] for c in cs])))
def width(cs):return max((abs(x) for c in cs for x in c),default=0)
def shift(cs,d):return [[(abs(x)+d) if x>0 else -(abs(x)+d) for x in c] for c in cs]
def join(f,g):
    j=width(f)+width(g)+1
    return f+shift(g,width(f))+[[j,-j]]
def path(fs):return [] if not fs else join(fs[0],path(fs[1:]))
def pack(ws):return [] if not ws else ws[0]+pack(ws[1:])+[0]
def unpack(fs,a):
    if not fs:return []
    w=width(fs[0]);return [a[:w]]+unpack(fs[1:],a[w:w+width(path(fs[1:]))])
def disj(f,g):
    i=max(width(f),width(g))+1
    return [[i]+c for c in f]+[[-i]+c for c in g]+[[i,-i]]
def family(fs):return [[]] if not fs else disj(fs[0],family(fs[1:]))
def inj(a,n,b):return a+[0]*(n-len(a))+[b]
def inject(fs,j,a):
    n=max(width(fs[0]),width(family(fs[1:])))
    return inj(a,n,0) if j==0 else inj(inject(fs[1:],j-1,a),n,1)
def val(f,a):return bool(Q.val(raw(f),bytes(Q.mark(a))))
def proj(fs,a):
    for i,f in enumerate(fs):
        q=a[:width(f)]
        if val(f,q):return i,q
    raise AssertionError('no actual path')
def allvals(f):
    return [list(a) for a in itertools.product((0,1),repeat=width(f)) if val(f,a)]
rng=random.Random(2707)
paths_checked=guards=rows=projections=injects=checks=0
for case in range(42):
    ps=[]
    for _ in range(rng.randrange(0,4)):
        fs=[]
        for _ in range(rng.randrange(0,4)):
            n=rng.randrange(0,3)
            f=[]
            for _ in range(rng.randrange(0,4)):
                f.append([rng.choice([-1,1])*rng.randrange(1,n+1) for _ in range(rng.randrange(0,3))] if n else [])
            fs.append(f)
        ps.append(fs)
    qs=list(map(path,ps)); g=family(qs)
    budget=sum(1+sum(len(raw(f)) for f in fs) for fs in ps)
    B=budget*(12*budget+(3*budget+6)*(3*budget)+1)
    assert len(raw(g))<=B+7+B*((B+3)*(3*(B+1)+6)+6)
    for fs,p in zip(ps,qs):
        b=sum(len(raw(f)) for f in fs)
        assert width(p)<=b and len(raw(p))<=12*b+(3*b+6)*(3*b)+1
        rows+=len(fs);paths_checked+=1
        ws=list(map(allvals,fs))
        for tup in itertools.product(*ws):
            a=pack(list(tup));assert val(p,a) and unpack(fs,a)==list(tup)
            j=ps.index(fs)
            q=inject(qs,j,a);assert val(g,q)
            i,x=proj(qs,q);assert all(val(f,b) for f,b in zip(ps[i],unpack(ps[i],x)))
            injects+=1;projections+=1
    # modest exhaustive global controls (witness projection cannot trust an oracle)
    if width(g)<=10:
        for a in itertools.product((0,1),repeat=width(g)):
            checks+=1
            if val(g,list(a)):
                j,w=proj(qs,list(a));ws=unpack(ps[j],w)
                assert len(ws)==len(ps[j]) and all(val(f,b) for f,b in zip(ps[j],ws))
                projections+=1
    guards+=1
# Genuine local bounded proof-existence query for historical 7-bit cap.
# Encode exactly rejected bit codes by their blocking clauses on 7 bits.
P=R/'C2545_C2552/R2545'; source=(P/'small.raw.bits').read_bytes()
k=len(source); reject=[]
for a in itertools.product((0,1),repeat=k):
    p=bytes(a[:max([j+1 for j,b in enumerate(a) if b]+[0])])
    assert not EF.check_ef(source,p)
    reject.append([-(j+1) if b else j+1 for j,b in enumerate(a)])
# One actual proof-domain absence query; compiler combines with genuine
# empty-CNF falsifier row. Every 7-bit assignment rejected at cap 1.
assert not allvals(reject)
q=path([[],reject]); truth=family([q])
assert not val(truth,[0]*width(truth))
print('native path rosters',paths_checked,'receipt CNF rows',rows,'guards',guards,
      'actual injection controls',injects,'actual project controls',projections,'exhaustive global candidates',checks)
print('actual historical c=1 proof codes rejected',1<<k,'literal blocker clauses',len(reject),
      'actual proof-existence guard raw bits',len(raw(truth)))
# Genuine local resolution proof lifts across all nested selector paths.
# Use one real independently UNSAT local row per path (possibly not the
# first), not full global exhaustive enumeration.
def guarded_refutation(ps,bad):
    qs=list(map(path,ps));g=family(qs)
    db=[frozenset(c) for c in g];idx={c:i for i,c in enumerate(db)};rec=[]
    def save(c,r):
        if c in idx:return idx[c]
        rec.append(r);idx[c]=len(db);db.append(c);return idx[c]
    # Exact selector index for each branch, as recursive historical family.
    selectors=[max(width(qs[j]),width(family(qs[j+1:])))+1 for j in range(len(qs))]
    prefix=frozenset()
    path_blocks=[]
    for j,fs in enumerate(ps):
        T=prefix|{selectors[j]};path_blocks.append(T)
        row=bad[j];C=fs[row];n=width(C)
        off=sum(width(f) for f in fs[:row])
        assert not allvals(C)
        # Local full blocking clauses, lifted to original literal row
        # under exact selectors. Fresh shifted local variables not in T.
        for a in itertools.product((0,1),repeat=n):
            block=frozenset(-(off+k+1) if b else off+k+1 for k,b in enumerate(a))
            out=T|block
            c=next(c for c in C if not any(bool(a[abs(l)-1])==(l>0) for l in c))
            parent=T|frozenset(shift([c],off)[0]);assert parent in idx and parent<=out
            save(out,['w',idx[parent],sorted(out)])
        for k in range(n,0,-1):
            for a in itertools.product((0,1),repeat=k-1):
                out=T|frozenset(-(off+i+1) if b else off+i+1 for i,b in enumerate(a))
                pivot=off+k
                save(out,['s',idx[out|{pivot}],idx[out|{-pivot}],pivot,sorted(out)])
        assert T in idx
        prefix=prefix|{-selectors[j]}
    # Historical terminal family([])=[[]] becomes all-negative selector clause.
    assert prefix in idx
    for j in range(len(ps)-1,-1,-1):
        T=path_blocks[j];pivot=selectors[j];target=T-{pivot}
        assert prefix==target|{-pivot}
        save(target,['s',idx[T],idx[prefix],pivot,sorted(target)])
        prefix=target
    assert not prefix
    er=EF.N.encode_proof(rec,idx[prefix])
    assert EF.N.check_er_native(raw(g),er)
    return g,er,len(rec)
examples=[
    ([[[[1]],[[1],[-1]]],[[[]]],[[[1],[2,-2]],[[1],[-1]]]], [1,0,1]),
    ([[[[1,2],[-1,2],[1,-2],[-1,-2]]],[[[1],[1,-1]],[[1],[-1]]]], [0,1]),
    ([[[[]]]],[0]),
]
total_records=total_er=0
for j,(ps,bad) in enumerate(examples):
    g,er,n=guarded_refutation(ps,bad)
    total_records+=n;total_er+=len(er)
    # selected smallest native EF conversion guards actual full path compiler.
    if j==2:
        ef=EF.convert(raw(g),er)
        assert EF.check_ef(raw(g),ef) and not EF.check_ef(raw(g),ef[:-1])
        efbits=len(ef)
print('actual local-refutation guard compositions',len(examples),
      'native ER records',total_records,'native ER wire bits',total_er,
      'selected converted actual EF bits',efbits)

# Failure of naïve conjunction on independent slot assignments.
fs=[[[1]],[[-1]]]
g=path(fs)
assert not allvals(fs[0]+fs[1])
assert val(g,pack([[1],[0]])) and unpack(fs,pack([[1],[0]]))==[[1],[0]]
print('independent-slot name collision: naive conjunction rejects, actual shifted compiler accepts')
