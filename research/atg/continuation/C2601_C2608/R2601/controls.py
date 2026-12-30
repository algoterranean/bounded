"""Independent physical EF wire-field/step relation compared to D2538 Decode."""
from pathlib import Path
import sys,gzip,itertools,random
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2537_C2544/D2538'))
import ef_signed as E

def field(w,u):
    b=len(w)-1
    if u>=b:return None
    j=u
    while j<b and w[j]:j+=1
    if j==b:return None
    k=j-u;p=j+1;r=p+k
    if r>b or (k and not w[r-1]):return None
    x=sum(w[p+i]<<i for i in range(k))
    assert x.bit_length()==k and u<r<=b
    return x,r

def literal(w,u):
    f=field(w,u)
    if f is None:return None
    n,p=f
    if n==0 or p>=len(w)-1:return None
    return (n if w[p] else -n),p+1

def step(w,u):
    f=field(w,u)
    return f if f is not None else (0,u)

def compare_small():
    nchecks=0
    for n in range(11):
        for bits in itertools.product((0,1),repeat=n):
            w=bytes(bits+(1,));D=E.N.Decode(w)
            for u in range(n+1):
                for f,name in ((field,'nat'),(literal,'lit')):
                    D.i=u
                    try:x=getattr(D,name)();expected=x,D.i
                    except ValueError:expected=None
                    assert f(w,u)==expected
                    nchecks+=1
                # Counted loop stops progressing exactly on first failed field.
                p=u
                for i in range(3):
                    expected=field(w,p)
                    x,r=step(w,p)
                    assert ((r>p)==(expected is not None))
                    if expected is None:assert step(w,r)==(0,r)
                    p=r;nchecks+=1
    print('exhaustive fields/literals/sticky states',nchecks)

def physical(label,proof):
    D=E.N.Decode(proof);u=0;ns=0;ls=0
    def nat():
        nonlocal u,ns
        f=field(proof,u);x=D.nat()
        assert f==(x,D.i)
        u=D.i;ns+=1
        return x
    def lit():
        nonlocal u,ls
        f=literal(proof,u);x=D.lit()
        assert f==(x,D.i)
        u=D.i;ls+=1
        return x
    def many():
        k=nat()
        assert k<=D.N-u
        for _ in range(k):nat()
    nodes=nat()
    assert nodes<=D.N-u
    for _ in range(nodes):
        op=nat()
        assert 0<=op<=7
        for _ in range(E.arity[op]):nat()
    lines=nat()
    assert lines<=D.N-u
    for _ in range(lines):
        nat();r=nat();many()
        if r==100:nat();lit();lit()
        else:
            for _ in E.vars_rule(r):nat()
    nat()
    assert u==D.N and D.done()
    print(label,'nat fields',ns,'literal fields',ls,'arena',nodes,'lines',lines)

compare_small()
tiny=root/'C2561_C2568/R2561'
physical('tiny',(tiny/'tiny.ef.bits').read_bytes())
large=root/'C2537_C2544/D2538'
physical('stored-affine',gzip.decompress((large/'m3-full.ef.gz').read_bytes()))
