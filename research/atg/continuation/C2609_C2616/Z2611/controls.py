"""Adaptive SAT transcript YES-witness verification on original marked raw Q.val."""
from pathlib import Path
import sys, itertools, random
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"))
import outer as Q
N=Q.N

width=4
steps=6
val_checks=0
query_cache={}

def query(seed,prefix):
    global val_checks
    key=seed,prefix
    if key in query_cache:return query_cache[key]
    rnd=random.Random(31337*seed+10007*len(prefix)+37*sum(b<<i for i,b in enumerate(prefix)))
    cs=[[(width-1,True),(width-1,False)]]
    regime=(seed+len(prefix)+sum(prefix)*3)%3
    if regime==0:
        j=rnd.randrange(width)
        cs += [[(j,True)],[(j,False)]]
    elif regime==1:
        for _ in range(5):
            cs.append([(rnd.randrange(width),bool(rnd.randrange(2))) for _ in range(3)])
    else:
        a=rnd.randrange(1<<width)
        cs += [[(j,bool(a>>j&1))] for j in range(width)]
    raw=bytes(Q.mark(N.encode_formula(cs)))
    W=[]
    for a in range(1<<width):
        w=bytes(Q.mark(tuple((a>>i)&1 for i in range(width))))
        checked=bool(Q.val(raw,w))
        expected=all(any(bool(a>>i&1)==sg for i,sg in cl) for cl in cs)
        assert checked==expected
        val_checks+=1
        if checked:W.append(a)
    query_cache[key]=raw,W
    return raw,W

def answer_code(ans):
    r=0
    for b in ans:r=2*r+(1-b)
    return r

candidate_checks=legal_paths=payload_checks=adaptive=0
for seed in range(48):
    real=[]
    for _ in range(steps):
        real.append(int(bool(query(seed,tuple(real))[1])))
    # Full candidate traces; YES requires actual witness, NO needs no receipt.
    # Numeric code reserves highest significant field for complemented answers.
    accepted=[]
    payload_bound=1<<(width*steps)
    for ans in itertools.product((0,1),repeat=steps):
        possible=True
        lo=hi=0
        for i,b in enumerate(ans):
            _,wits=query(seed,ans[:i])
            if b and not wits:
                possible=False
                break
            if b:
                lo|=min(wits)<<(width*i)
                hi|=max(wits)<<(width*i)
        candidate_checks+=1
        if possible:
            legal_paths+=1
            assert 0<=lo<=hi<payload_bound
            marker=1<<(steps+width*steps)
            top=marker+answer_code(ans)*payload_bound
            accepted.append((top+lo,top+hi,ans))
            payload_checks+=2
    assert accepted
    assert min(accepted,key=lambda row:row[0])[2]==tuple(real)
    assert min(accepted,key=lambda row:row[1])[2]==tuple(real)
    # Deliberate answer-prefix differences affect subsequent raw query words.
    adaptive+=int(query(seed,(0,))[0]!=query(seed,(1,))[0])
print("native adaptive SAT traces",48,"steps",steps,"different next query after altered answer",adaptive)
print("actual marked raw Val comparisons",val_checks,"distinct queries",len(query_cache))
print("candidate transcripts",candidate_checks,"legal YES-certified transcripts",legal_paths)
print("extreme payload field-order checks",payload_checks)
