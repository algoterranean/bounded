from affine_er import *
from random import Random
rng=Random(2115)
# Check relation proofs with dense masks and aliases, every actual raw
# source base/definition clause uses legal deterministic topological gates.
for n in (2,4,8):
    A=ER(n,[])
    for _ in range(35):
        a=rng.randrange(1<<n);b=rng.randrange(1<<n)
        refs=A.relation(a,b)
        goals=[c for c in xor_clauses(A.form(a),A.form(b),A.form(a^b)) if not taut(c)]
        assert set(A.P.lines[i] for i in refs)==set(goals)
        assert A.P.checked([A.P.lines[i] for i in refs],refs)
    print('dense XOR exact relations',n,len(A.rels),'local proof blocks',A.loc,'rows',len(A.P.lines),'fresh defs',len(A.P.defs))
# Defect-only parity triangle; each pair of line spans independent.
for n,C in [(2,[[(1,0)],[(2,0)],[(3,1)]]),(5,[[(31,0)],[(22,0)],[(9,1)]])]:
    z,w,A,r,st=solve(n,C,3);assert z=='no' and st['h']==0 and st['defect']==1
    assert not A.P.lines[r]
    print('actual affine shell contradiction',n,'raw vars',A.initial_width,'rows',len(A.P.lines),st)
    C[-1]=[(C[-1][0][0],0)]
    z,w,A,r,st=solve(n,C,3);assert z=='yes'
    F=N.encode_formula(tuple(tuple((abs(l)-1,int(l>0)) for l in sorted(c)) for c in A.base))
    assert N.raw_verify(F,w)
    print('actual affine shell SAT',n,'raw vars',A.initial_width,'genuine raw Val PASS')
# Small random dense actual gate shells. All comparisons to ambient GF2
# brute truth are controls, never proof inputs.
stats={'yes':0,'no':0,'unknown':0,'rows':0,'local':0}
for case in range(70):
    n=rng.randrange(1,5);C=[[(rng.randrange(1<<n),rng.randrange(2)) for _ in range(rng.randrange(0,4))] for _ in range(rng.randrange(1,6))]
    truth=any(all(any((x&v).bit_count()%2==b for v,b in c) for c in C) for x in range(1<<n))
    z,w,A,r,st=solve(n,C,4)
    assert z==('yes' if truth else 'no')
    if truth:
        F=N.encode_formula(tuple(tuple((abs(l)-1,int(l>0)) for l in sorted(c)) for c in A.base))
        assert N.raw_verify(F,w)
    stats[z]+=1;stats['rows']+=len(A.P.lines);stats['local']+=A.loc
print('70 exhaustive affine-raw ER/witness controls',stats)
