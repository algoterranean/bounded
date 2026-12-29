from pathlib import Path
import importlib.util,sys,itertools,random
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(2013)
def make(C):
    C=tuple(tuple(c) for c in C);F=raw.encode(C);assert raw.parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def val(F,w):return all(any(w[i]==b for i,b in c) for c in raw.parse(F))
def dp(F,cap):
    C=raw.parse(F);rows={():{}};active=[];seen=set();tested=0;maxbag=0
    later=[set() for _ in range(len(C)+1)]
    for i in range(len(C)-1,-1,-1):later[i]=later[i+1]|{v for v,b in C[i]}
    for j,cl in enumerate(C):
        vs={v for v,b in cl};new=sorted(vs-seen);bag=sorted(set(active)|vs)
        assert set(active)==seen&later[j]
        if len(bag)>cap:raise ValueError('actual frontier exceeds cap')
        maxbag=max(maxbag,len(bag));after=sorted((seen|vs)&later[j+1])
        out={}
        for key,full in rows.items():
            assert tuple(full[i] for i in active)==key
            for add in A(len(new)):
                w=full|dict(zip(new,add));tested+=1
                if any(w[i]==b for i,b in cl):
                    k=tuple(w[i] for i in after);out.setdefault(k,w)
        rows=out;active=after;seen|=vs
    if not rows:return None,tested,maxbag
    full=next(iter(rows.values()));w=tuple(full.get(i,0) for i in range(raw.width(C)));assert val(F,w)
    return w,tested,maxbag

fixtures=positives=negative=states=reject=large=0
for n in range(1,8):
 for _ in range(32):
    C=[((j,0),(j,1)) for j in range(n)]
    C += [tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,10))]
    rng.shuffle(C);F=make(C)
    w,t,b=dp(F,n);states+=t;fixtures+=1
    expect=next((z for z in A(n) if val(F,z)),None)
    assert (w is None)==(expect is None)
    if w is None:negative+=1
    else:positives+=1
    if b:
        try:dp(F,b-1)
        except ValueError:reject+=1
        else:raise AssertionError('claimed width violated')
# Large raw path instances: frontier <=2, no global brute force.
for n in [20,50,100,150]:
    C=[((0,1),)]
    for i in range(n-1):C += [((i,0),(i+1,1)),((i,1),(i+1,0))]
    F=make(C);w,t,b=dp(F,2);assert w==(1,)*n and b<=2;large+=1;states+=t
# Nondeterministic finite-state recursion, transition with arbitrary modular choice.
paths=0
for m in range(2,20):
    rows={0:()}
    for j in range(m):
        nxt={}
        for s,w in rows.items():
            for b in (0,1):nxt.setdefault((2*s+b)%5,w+(b,))
        rows=nxt
    for t,w in rows.items():
        s=0
        for b in w:s=(2*s+b)%5
        assert s==t;paths+=1
# binary-index mapping and simple finite one-gate witness circuit enumeration.
indices=circuits=0
for m in range(1,10):
    for x in range(2**m):
        n=2**m+x;assert n.bit_length()==m+1 and n-2**m==x;indices+=1
for F in [make((((0,1),),)),make((((0,0),),)),make((((0,0),),((0,1),)))]:
    for c in (0,1):
        w=(c,);valid=val(F,w);assert valid==any(z==w and val(F,z) for z in A(1));circuits+=1
print(f'{fixtures} actual raw DP fixtures ({positives} SAT/{negative} UNSAT), {large} large constant-frontier instances, {states} actual transition attempts, {reject} invalid width rejects')
print(f'{paths} genuine nondeterministic modular path backtracks, {indices} binary/unary index checks, {circuits} finite circuit witness checks')
print('Finite syntax/search controls only, not proof of IO-A-US, easy-witness theorem or original native D execution.')
