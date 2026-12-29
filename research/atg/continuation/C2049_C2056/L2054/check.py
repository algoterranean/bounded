from itertools import product
# Ideal independent bits finite toy tester. In actual theorem code-dependence is
# handled by hardness, not by literal independence.
counts = dict(ok=0, mixed=0, out_of_order=0, badsign=0)
sources=0
for profile in product(range(8), repeat=5):
    good=[0]*4
    for seeds in product(range(2),repeat=3):
        seen={}; max_rank=-1; hist=0; fail=None; result='ok'
        for t,q in enumerate(profile):
            # Adaptive rank and truth depend on earlier history incl witness.
            v=(q+hist)%8
            if v>=6: # known sound branch
                truth=v%2
                hist=(hist*3+truth+t)%8
                continue
            rank,truth=divmod(v,2)
            if rank in seen:
                if truth!=seen[rank]:
                    result='mixed'; break
                assert seeds[rank]==truth
            elif rank<max_rank:
                result='out_of_order'; break
            else:
                if seeds[rank]!=truth:
                    fail=rank; result='badsign'; break
                seen[rank]=truth; max_rank=rank
            assert seeds[rank]==truth
            hist=(hist*3+truth+rank+t)%8
        counts[result]+=1
        for j in range(4):
            if fail is None or fail>=j:
                good[j]+=1
    assert good[0]==8
    for a,b in zip(good,good[1:]):
        assert 2*b>=a
    assert good[-1]>0
    sources+=1
print(sources, 'adaptive sources;', 8*sources, 'dialogues;', counts)
