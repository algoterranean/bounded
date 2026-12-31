"""Actual raw formula fibers and coordinate singleton tests.
Finite enumeration only, not compact EXP solver or arbitrary proof compiler."""
from itertools import product,combinations
from pathlib import Path
import random,sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N

def raw_for(S,n):
    # each clause excludes exactly the omitted n-bit word
    U=set(product((0,1),repeat=n))
    f=[[(i,not bool(w[i]))for i in range(n)]for w in sorted(U-S)]
    f.append([(n-1,True),(n-1,False)]) # exact width, even full support
    return tuple(N.encode_formula(f))
def minority(S,n):
    T=set(S);mask=[]
    while len(T)>1:
        i=next(i for i in range(n)if len({w[i]for w in T})==2)
        H=[{w for w in T if w[i]==b}for b in (0,1)]
        b=min((0,1),key=lambda b:len(H[b]))
        assert H[b] and 2*len(H[b])<=len(T)
        mask.append((i,b));T=H[b]
    return mask,next(iter(T))
def minTeach(S,n):
    for k in range(n+1):
        for I in combinations(range(n),k):
            cnt={}
            for w in S:
                a=tuple(w[i]for i in I);cnt[a]=cnt.get(a,0)+1
            if 1 in cnt.values():return k
def vcdim(S,n):
    return max(k for k in range(n+1)if any(
        len({tuple(w[i]for i in I)for w in S})==2**k
        for I in combinations(range(n),k)))
def succ(f,w):return N.raw_verify(f,w)
# fixed actual YES machine, all raw Val witness alternatives retain Z.
q=1
rs=tuple(N.Row(q,(0,0,0,0,0)+(1,)*6)for a in range(4)
         for _ in product(range(3),repeat=5))
E=N.serialize(rs,q,5);assert N.parse(E,5)==(q,rs)
cases=vals=halves=queries=qc=rowsbits=large=0
rng=random.Random(3581)
for n in (3,4):
    U=list(product((0,1),repeat=n))
    masks=range(1,1<<len(U)) if n==3 else [rng.randrange(1,1<<len(U))for _ in range(100)]
    for m in masks:
        S={w for j,w in enumerate(U)if m>>j&1};f=raw_for(S,n)
        T={w for w in U if succ(f,w)};vals+=len(U)
        assert S==T
        a,w=minority(S,n);halves+=len(a)
        k=minTeach(S,n);v=vcdim(S,n)
        assert k<=len(a)<=(len(S).bit_length()-1)
        assert k==0 if v==0 else k<=40*v*v
        # same compact partial coordinate mask supports one/two/bit tests
        def current_fiber():
            return [x for x in U if succ(f,x) and all(x[i]==b for i,b in a)]
        # Independently replay the literal Val check for each compact mode.
        assert bool(current_fiber()) and not len(current_fiber())>=2
        result=tuple(int(any(x[j]for x in current_fiber()))for j in range(n))
        queries+=2+n;vals+=len(U)*(2+n)
        assert result==w and succ(f,result);vals+=1
        # exact physical same Z for any genuine a, selected and one alternative
        M=N.Machine(f,5,q,lambda s,i,ww:rs[N.scan_index(s,i,ww)])
        snaps=[P.snap(M)];M.step();snaps.append(P.snap(M));assert M.s==q
        z=P.build(E,f,snaps,1,result)
        for ww in {result,min(S)}:
            z2=P.build(E,f,snaps,1,ww)
            assert z.trace==z2.trace and z.clock==z2.clock
            assert P.check_q(E,P.mark(f),P.mark((1,)),P.mark(()),z2,(q,rs))
            qc+=1;rowsbits+=len(z2.trace)
        cases+=1;large=max(large,len(S))
print('actual raw positive fibers',cases,'historical Val evaluations',vals,
      'minority mask steps',halves,'compact test modes',queries,'max fiber',large)
print('actual canonical-like YES Q checks',qc,'same physical Z bit total',rowsbits)
