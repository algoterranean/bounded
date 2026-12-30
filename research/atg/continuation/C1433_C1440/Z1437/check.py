from itertools import product

# Two small keys {0,1}, two large keys {2,3}; candidate validity is
# conditioned on real SAT regardless of which abstract strategy chose it.
def run(truth, seq):
    cache={}; seen={}
    for j,(key,submit) in enumerate(seq):
        sat=bool(truth[key]); valid=bool(submit and sat); small=key<2
        if key not in cache:
            cache[key]=(sat if small else valid)
            seen[key]=(j,valid)
        yes=cache[key]
        # If YES truthful or forced by valid submitted witness, genuine
        # separate witness exists and is remembered, not guessed from NO.
        assert not yes or sat
        if not yes and valid:
            prior,oldvalid=seen[key]
            assert not small and prior<j and not oldvalid
            return (j,prior,key)
    return None

n2=n3=n4=fail3=fail4=0
for truth in product((0,1),repeat=4):
    for key1,w1 in product(range(2),range(2)):
        for suffix in product(product(range(4),range(2)),repeat=3):
            seq=((key1,w1),)+suffix
            assert run(truth,seq[:2]) is None
            n2+=1
            h3=run(truth,seq[:3]); n3+=1
            if h3:
                assert h3[:2]==(2,1);fail3+=1
            h4=run(truth,seq);n4+=1
            if h4:
                assert h4[0]>=2 and h4[1]>=1;fail4+=1
print(f'{n2} two-round passes; {n3} three-round controls ({fail3} large-key upgrades); {n4} four-round controls ({fail4} large-key upgrades)')
