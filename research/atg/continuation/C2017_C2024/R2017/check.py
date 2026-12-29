from itertools import product
import random,json
rng=random.Random(2017)
def words(n):return list(product((0,1),repeat=n))
def val(F,w):return all(any(bool(w[abs(i)-1])==(i>0) for i in cl) for cl in F)
def key(F):return json.dumps(F,separators=(',',':')).encode()
def witness(F,n):return next((w for w in words(n) if val(F,w)),None)
cases=roster_count=branches=queries=challenges=repeats=0
for test in range(50):
    n=rng.randint(2,5);r=4
    # Public chart: each stage one affine bit of private table/prior records.
    # Include a pool with duplicates across paths, and random clauses.
    pool=[]
    for _ in range(8):
        pool.append(tuple(tuple(rng.choice((-1,1))*rng.randint(1,n)
                                for __ in range(rng.randint(1,3)))
                          for j in range(rng.randint(1,7))))
    selector={p:rng.randrange(len(pool)) for i in range(1,r+1) for p in product((0,1),repeat=i)}
    R={key(pool[j]):pool[j] for j in selector.values()}
    tbl={k:witness(F,n) for k,F in R.items()}
    # Test all private code bits, adaptively obtain labels from code+prior witnessed data.
    for private in product((0,1),repeat=3):
        prefix=[];seen={}
        for i in range(r):
            coeff=(private[i%3] ^ (sum(seen[k] is not None for k in seen)%2))
            prefix.append(coeff)
            F=pool[selector[tuple(prefix)]];k=key(F);w=tbl[k]
            assert k in R and (w is not None)==any(val(F,z) for z in words(n))
            # Adversarial checker challenge can be ANY raw assignment.
            for z in words(n):
                assert (val(F,w) if w is not None else not val(F,z))
                challenges+=1
            if k in seen: assert seen[k]==w;repeats+=1
            seen[k]=w;queries+=1
        branches+=1
    cases+=1;roster_count+=len(R)
# Hard-conjunction projection check on independent coordinates.
projections=0
for _ in range(60):
    n=3;m=3
    F=((1,-2),(3,));H=tuple(tuple(rng.choice((-1,1))*rng.randint(1,m)
                                  for __ in range(2)) for j in range(4))
    shifted=tuple(tuple((1 if k>0 else -1)*(abs(k)+n) for k in cl) for cl in H)
    B=F+shifted
    for w in words(n+m):
        assert val(B,w)==(val(F,w[:n]) and val(H,w[n:]))
        if val(B,w):assert val(H,w[n:]);projections+=1
print(f'{cases} toy source charts; {roster_count} explicit dedup roster keys; {branches} adaptive private branches')
print(f'{queries} actual truthful table queries; {challenges} arbitrary checker challenges; {repeats} repeated literals')
print(f'{projections} actual conjunct witness projections; toy codec, not historical native Q')
# Danger-only chart: source may query many real SAT raws with invalid challenge;
# a later actual valid repeat must be in the precommitted YES subset.
danger_tests=unknown_sat=late_repeat=0
for _ in range(40):
    n=4;F=((1,),);unknown=tuple([(2,)]+[(j,-j) for j in range(1,n+1)])
    # First and third raw same; second raw truly positive but invalid checker challenge.
    seq=[(F,(0,0,0,0)),(unknown,(0,0,0,0)),(F,(1,0,0,0))]
    R={key(f):f for f,w in seq if val(f,w)}
    table={k:witness(f,n) for k,f in R.items()}
    signs=[]
    for f,w in seq:
        c=table.get(key(f))
        assert (val(f,c) if c is not None else not val(f,w))
        if c is None and witness(f,n) is not None:unknown_sat+=1
        signs.append(c is not None);danger_tests+=1
    assert signs==[True,False,True];late_repeat+=1
print(f'{danger_tests} dangerous-key interactions; {unknown_sat} safe physical default NO on ambient SAT invalid challenges; {late_repeat} precommitted late valid repeats')
# Dynamic restart: adversarial source changes queries after every insertion.
updates=restart_rounds=0
for N in range(1,25):
    # Distinct actual SAT literals; syntactic tautology repetitions distinguish keys.
    pool=[((1,),)+tuple((1,-1) for j in range(i)) for i in range(N)]
    table={}
    while True:
        # Learner scans one currently absent key, choosing largest first to vary path.
        absent=[f for f in reversed(pool) if key(f) not in table]
        if not absent:
            assert len(table)==N
            break
        f=absent[0];w=(1,)
        assert val(f,w) and key(f) not in table
        table[key(f)]=w
        updates+=1;restart_rounds+=1
    assert all(val(f,table[key(f)]) for f in pool)
print(f'{restart_rounds} adaptive restart failures, {updates} strict new-key upgrades')
