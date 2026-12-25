"""E12 finite checks. Standard library, Python >=3.10, assertions enabled."""
from itertools import product
from math import comb
from random import Random


def encode(exceptions, a=2):
    # One-based exception positions, digits in 1..a. One fixed state omitted.
    k = len(exceptions)
    header = bin(k+1)[2:]
    rank = sum(comb(i-1,j) for j,(i,v) in enumerate(exceptions,1))
    for _, v in exceptions:
        rank = rank*a + v-1
    return '0'*(len(header)-1)+header+(bin(rank)[2:] if rank else '')


def decode(z, a=2):
    b = z.index('1')
    k = int(z[b:2*b+1],2)-1
    value = int(z[2*b+1:] or '0',2)
    result = []
    digits = []
    for _ in range(k):
        value, d = divmod(value,a)
        digits.append(d+1)
    for j in range(k,0,-1):
        lo,hi = j-1,j
        while comb(hi,j)<=value:
            hi *= 2
        while lo+1 < hi:
            mid=(lo+hi)//2
            if comb(mid,j)<=value:
                lo=mid
            else:
                hi=mid
        value -= comb(lo,j)
        result.append((lo+1,digits[k-j]))
    assert value==0
    return result[::-1]


def control(state, a, b):
    # First four fields are globally observed. Last two are local tape updates.
    return [
        (1,1,1,None,0,(2*b)%3),                   # blind erase and local update
        (2,-1,0,None,a,b),
        (3,0,-1,None,b,a),                         # cross-copy
        (4,1,1,a%2,a,b),
        (5,1,0,b%2 if a==1 else None,a,b),
        (6,1,1,None,a,(b+1)%3),
        (0,-1,-1,None,a if b else 0,b),
    ][state]


def simulate(initial, oracle=None):
    # Two bilateral tapes. A cell holds a unary map of its original symbol.
    state,heads = 0,[0,0]
    tape = [{},{}]
    asks,log = [],[]
    for _ in range(150):
        fs = [tape[i].get(h,(0,1,2)) for i,h in enumerate(heads)]
        while True:
            actions = {(a,b):control(state,fs[0][a],fs[1][b])
                       for a,b in product(range(3),repeat=2)}
            def need(i):
                for x,act in actions.items():
                    other=list(x)
                    other[i]=0
                    alt=actions[tuple(other)]
                    if act[:4]!=alt[:4] or act[5-i]!=alt[5-i]:
                        return True
                return False
            i = next((i for i in [0,1] if need(i)),None)
            if i is None:
                break
            addr = i,heads[i]
            v = initial[i].get(heads[i],0) if oracle is None else oracle.get(len(asks)+1,0)
            asks.append((addr,v))
            fs[i] = (fs[i][v],)*3
        state,d,e,bit = actions[0,0][:4]
        tape[0][heads[0]]=tuple(actions[w,0][4] for w in range(3))
        tape[1][heads[1]]=tuple(actions[0,w][5] for w in range(3))
        heads[0]+=d
        heads[1]+=e
        log.append((state,*heads,bit))
    assert len({addr for addr,v in asks})==len(asks)
    return log,asks


def brute(initial):
    state,heads = 0,[0,0]
    tape=[t.copy() for t in initial]
    log=[]
    for _ in range(150):
        state,d,e,bit,a,b=control(state,*(tape[i].get(h,0) for i,h in enumerate(heads)))
        tape[0][heads[0]],tape[1][heads[1]]=a,b
        heads[0]+=d
        heads[1]+=e
        log.append((state,*heads,bit))
    return log


if __name__=='__main__':
    for y in product(range(3),repeat=10):
        exc=[(i,v) for i,v in enumerate(y,1) if v]
        assert decode(encode(exc))==exc
    rng=Random(1205)
    queries=errors=0
    for _ in range(128):
        init=[{i:rng.randrange(3) for i in range(-100,101)} for _ in range(2)]
        log,asks=simulate(init)
        exc=[(i,v) for i,(a,v) in enumerate(asks,1) if v]
        queries+=len(asks)
        errors+=len(exc)
        assert log == brute(init) == simulate([{},{}],dict(decode(encode(exc))))[0]
    for d in range(1,257):
        unit='000010100101001'
        F=unit*d
        y='1'*len(F)+'0'+F+'1'
        frame='1'*len(y)+'0'+y
        assert frame=='1'*(30*d+2)+'0'+'1'*(15*d)+'0'+unit*d+'1'
        assert len(frame)==60*d+5
    print(3**10,128,queries,errors,256)
