from itertools import product

# Explicit bit-level evidence records. Formula is tuple of clauses of signed literals;
# toy negative certificate is list of failing clauses, one per assignment of fixed 3 vars.
def signed(f):
    bad=[]
    for mask in range(8):
        failures=[i for i,cl in enumerate(f) if not any(bool(mask & (1<<(abs(x)-1))) == (x>0) for x in cl)]
        if not failures: return (1,mask)
        bad.append(failures[0])
    return (0,tuple(bad))

def valid(f,r):
    b,w=r
    if b==1:
        return isinstance(w,int) and 0<=w<8 and all(any(bool(w & (1<<(abs(x)-1))) == (x>0) for x in cl) for cl in f)
    return b==0 and len(w)==8 and all(0<=i<len(f) and not any(bool(mask & (1<<(abs(x)-1))) == (x>0) for x in f[i]) for mask,i in enumerate(w))

F=[((1,),),((1,),(-1,)),((1,2),(-2,3)),((2,),(-2,)),((3,),)]

def prefix(roster,j,p): return len(p)==j and all(valid(f,r) for f,r in zip(roster[:j],p))

nchecks=bits=0
for n in range(7):
    for ids in product(range(len(F)),repeat=n):
        roster=[F[i] for i in ids]
        pack=[]
        assert prefix(roster,0,pack)
        for j in range(n):
            pack.append(signed(roster[j]))
            assert prefix(roster,j+1,pack)
            # Simulates the exact saturated length transition.
            a=j; b=a+1
            assert min(b,n)==len(pack)
            bits+=1
        assert prefix(roster,n,pack)
        nchecks+=1

# Adaptive path: next real input depends on previous verified answer, not a precomputed list.
adaptive=records=0
for seed in range(21):
    for n in range(1,33):
        s=seed; log=[]
        for j in range(n):
            f=F[s%len(F)]; r=signed(f); assert valid(f,r)
            s=(11*s+3*r[0]+j)%37
            log.append((f,r,s)); records+=1
        replay=seed
        for j,(f,r,s) in enumerate(log):
            assert f==F[replay%len(F)] and valid(f,r)
            replay=(11*replay+3*r[0]+j)%37; assert replay==s
        adaptive+=1
print(f'{nchecks} explicit rosters, {bits} witnessed prefix extensions, {adaptive} adaptive transcripts, {records} checked adaptive steps')
print('finite toy negative checks are exhaustive over exactly 3 variables; not a general NP=coNP claim')
