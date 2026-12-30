import random
from itertools import product

# Each class has two aliases; candidate validity is actual formula truth and
# submitted witness bit. Source sequence may vary after a table recompile.
R = random.Random(1428)
count = visits = restarts = old_calls = 0
outcomes = {'full':0,'old_fail':0}
for truth in product((0,1),repeat=3):
    for old in product((0,1),repeat=3):
        for _ in range(64):
            # 8 possible positive table states, 4-round source; first pair and
            # later aliases/candidates deliberately change across recompiles.
            paths = [[(R.randrange(3),R.randrange(2),R.randrange(2)) for _ in range(4)] for t in range(8)]
            A = [[R.randrange(2) and not truth[k] for k in range(3)] for t in range(8)]
            T=0; C={}; num_repairs=0; num_old=0
            while True:
                first=paths[T][0]; F,w0=first[0],bool(first[2] and truth[first[0]])
                restart=False; failed=False
                for k,alias,submission in paths[T]:
                    visits+=1
                    valid=bool(submission and truth[k]); recognized=A[T][k]
                    if recognized:
                        assert not valid
                        new_yes=False; separate=False
                    elif T&(1<<k):
                        new_yes=True; separate=bool(truth[k]); assert separate
                    elif k==F:
                        if w0:
                            new_yes=True; separate=True
                        elif valid:
                            assert not (T&(1<<k)); assert truth[k]
                            T|=1<<k; restart=True
                            break
                        else:
                            new_yes=False; separate=False
                    else:
                        if k not in C:
                            num_old+=1; old_calls+=1
                            if (old[k] and not truth[k]) or (not old[k] and valid):
                                failed=True;break
                            C[k]=old[k]
                        if C[k]:
                            assert truth[k]
                            new_yes=True; separate=True
                        elif valid:
                            assert not (T&(1<<k)); assert truth[k]
                            T|=1<<k;restart=True
                            break
                        else:
                            new_yes=False;separate=False
                    assert separate if new_yes else not valid
                if restart:
                    num_repairs+=1; restarts+=1
                    assert num_repairs<=sum(truth)
                    continue
                outcomes['old_fail' if failed else 'full']+=1
                break
            assert num_old<=3
            assert num_old==len(C)+int(failed)
            count+=1
print(f'{count} adaptive replay controls; {visits} simulated steps; {restarts} genuine-positive patches; {old_calls} old query events; {outcomes}')
