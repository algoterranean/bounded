"""Raw marked SAT witness transport and profile blowup controls.
Does not implement wrapper physical compiler or a hypothetical Herbrand source."""
from pathlib import Path
import importlib.util,sys,random,itertools
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1513_C1520/A1518/proofkeys.py'
sp=importlib.util.spec_from_file_location('proofkeys',p);a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
def expand(C,m,l):
    n=a.width(C);x=n;nextid=n+1;extra=[]
    for j in range(m):
        extra.append(((x,1),)+tuple((v,1) for v in range(nextid,nextid+l)))
        nextid+=l
    return tuple(C)+tuple(extra),n,nextid
def lift(w,n,N):
    b=a.unmark(w)
    if b is None or len(b)!=n:return ()
    return a.mark(tuple(b)+(0,)+(1,)*(N-n-1))
def project(w,n,N):
    b=a.unmark(w)
    if b is None or len(b)!=N:return ()
    return a.mark(tuple(b[:n]))
r=random.Random(1954);raw=forward=backward=0
for i in range(120):
    n=r.randrange(0,5)
    C=tuple(tuple((r.randrange(n),r.randrange(2)) for _ in range(r.randrange(1,4))) for _ in range(r.randrange(1,7))) if n else ()
    if n:C+=tuple(((j,0),(j,1)) for j in range(n))
    F=a.encode(C);D,n,N=expand(C,2,2);G=a.encode(D)
    for bits in itertools.product((0,1),repeat=n):
        w=a.mark(bits);v=lift(w,n,N)
        assert a.verify(F,w)==a.verify(G,v)
        forward+=1
    for bits in itertools.product((0,1),repeat=N):
        v=a.mark(bits)
        if a.verify(G,v):
            assert a.verify(F,project(v,n,N));backward+=1
    raw+=1
# All distinct intersections of bad events: affine systems are coordinate fixings.
# Check actual events from encoded actual clauses with distinct private variable sets.
profiles=0
for m in range(1,13):
    C,n,N=expand((((0,1),),),m,5)
    assert a.parse(a.encode(C))==C
    E=[frozenset(i for i,b in cl if b==1) for cl in C[-m:]]
    dic={frozenset():1}
    for j,e in enumerate(E):
        nov=dict(dic)
        for key,c in dic.items():
            k=key|e;nov[k]=nov.get(k,0)-c
        dic={k:c for k,c in nov.items() if c}
        assert len(dic)==1<<(j+1)
        assert set(dic.values())<= {-1,1}
        profiles+=len(dic)
# Numeric degree envelope calibration for polynomial raw-size overhead.
clock=0
for d in (1,2,4,8,32,100):
    for n in (0,1,2,10,100,1000):
        dprime=100*(d+1)*(d+10).bit_length()
        L=20*(n+d+2)**4
        # hypothetical uniform wrapper s^3(n+d+2)^5, s=(L+2)^d.
        assert ((L+2)**(3*d))*(n+d+2)**5 < (n+2)**dprime
        clock+=1
print(f'raw={raw}; forward marked Val equivalences={forward}; backward projected witnesses={backward}; actual profile recurrence entries={profiles}; degree-budget examples={clock}')
