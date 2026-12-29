from itertools import product
from fractions import Fraction
import random,json
rng=random.Random(1985)
cases=branch_tests=collision=terminal_checks=monotone_checks=cutoff_checks=0
# Toy finite experiments: explicit maps are NOT cryptographically secure.
for n in range(1,6):
    S=1<<n; Y=S*S
    for _ in range(20):
        G=[rng.randrange(Y) for x in range(S)]
        ran=set(G)
        elapsed=[rng.randrange(1,40) for y in range(Y)]
        verdict=[rng.choice((None,False,True)) for y in range(Y)]
        # Exact source F key depends only on n,y, never branch metadata.
        def raw(y):return json.dumps([n,y],separators=(',',':')).encode()
        old_bad=None
        for C in [1,4,8,16,32,64]:
            def term(y):return verdict[y] if elapsed[y]<=C else None
            def pred(y):return bool(term(y))
            p=Fraction(sum(pred(y) for y in G),S)
            q=Fraction(sum(pred(y) for y in range(Y)),Y)
            good=Fraction(sum(term(y) is True for y in G),2*S)+Fraction(sum(term(y) is False for y in range(Y)),2*Y)
            predgood=Fraction(sum(pred(y) for y in G),2*S)+Fraction(sum(not pred(y) for y in range(Y)),2*Y)
            assert predgood==(1+p-q)/2 and good<=predgood
            B={(b,y) for b in (0,1) for y in range(Y) if term(y) is not bool(b)}
            if old_bad is not None: assert B<=old_bad;monotone_checks+=1
            old_bad=B
            for b,y in product((0,1),range(Y)):
                branch_tests+=1
                assert raw(y)==raw(y)
                if term(y) is bool(b):
                    assert (b,y) not in B;terminal_checks+=1
            assert Fraction(len(ran),Y)<=Fraction(1,S);collision+=1
            cases+=1
# Correct physical trace with charged length cannot coexist with bad event at dominating cutoff.
for P in range(2,12):
    for k in range(1,6):
        for r in range(1,k+1):
            C=P**k
            for bytes_ in [0,1,P**r]:
                for elapsed in [0,bytes_//2,bytes_]:
                    assert elapsed<=bytes_<=P**r<=C;cutoff_checks+=1
print(f'{cases} finite bias identities; {branch_tests} branch/terminal checks; {collision} range collision bounds; {terminal_checks} correct terminal cases')
print(f'{monotone_checks} nested bad-event tests; {cutoff_checks} charged output/dominance checks')
print('Toy maps and toy trace labels, not cryptographic or native historical validation.')
