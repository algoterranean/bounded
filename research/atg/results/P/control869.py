"""Independent finite controls for the P869 displayed B protocol.
This is a raw-step finite simulation, not a bounded-arithmetic proof.
"""
from random import Random
from itertools import product
R = Random(869)
BLOCK = ("000010100101011100101001", "000011100101010100101001")
assert len(BLOCK[0]) == len(BLOCK[1]) == 24
assert [x[5] for x in BLOCK] == ["0", "1"]
def word(commands):
    return "".join(BLOCK[int(b)] for op in commands for b in f"{op:04b}")
def run(raw, checkpoints):
    # Input position 0=left sentinel; raw bits 1..n; n+1=right sentinel.
    tapes = [{}, {}]; heads = [0,0]
    src = acc = mode = phase = buf = 0
    out=[]; ip=0; steps=0; seen={}
    while True:
        if steps in checkpoints:
            seen[steps] = (tuple(heads),src,tuple(tapes[src].get(j,None) for j in range(checkpoints[steps])))
        if ip == 0:
            ip += 1
        elif ip > len(raw):
            out.append(1); steps += 1
            break
        else:
            v = int(raw[ip-1])
            phase += 1
            if phase in (6,30,54,78): buf = 2*buf+v
            if phase == 96:
                dst=1-src
                if buf<2: tapes[src][heads[src]]=buf; heads[src]+=1
                elif buf==2: heads[src]=max(0,heads[src]-1)
                elif buf<5: mode=acc=buf-3
                elif buf<7:
                    if buf==6:
                        old=tapes[src].get(heads[src],0)
                        acc=(acc&old) if mode else (acc|old)
                    heads[src]+=1
                elif buf==7: tapes[dst][heads[dst]]=acc; heads[dst]+=1
                elif buf==8: heads[dst]=max(0,heads[dst]-1)
                elif buf==9: src=dst
                phase=buf=0
            ip += 1
        steps += 1
    assert out == [1] and steps == len(raw)+2
    return seen,steps
def check(g,d,init,desc):
    ops=list(init)+[2]*g; expected=[tuple(init)]
    L=2*g*g+3*g+1
    for layer in desc:
        nxt=[]
        for mode,selected in layer:
            args=[v for v,flag in zip(expected[-1],selected) if flag]
            nxt.append(int(all(args) if mode else any(args)))
            ops += [3+mode]+[5+v for v in selected]+[2]*g+[7]
        ops += [8]*g+[9]; expected.append(tuple(nxt))
    assert len(ops)==2*g+d*L
    raw=word(ops)
    # Real guard x>=1: at N=0 pad with harmless one incomplete data block.
    if not raw: raw=BLOCK[0]
    checkpoints={1+96*(2*g+z*L):g for z in range(d+1)}
    seen,steps=run(raw,checkpoints)
    for z,row in enumerate(expected):
        assert seen[1+96*(2*g+z*L)][0]==(0,0)
        assert seen[1+96*(2*g+z*L)][1]==z%2
        assert seen[1+96*(2*g+z*L)][2]==row
    return steps
total=0
for g,d in product(range(9),range(7)):
    for _ in range(4):
        init=[R.randrange(2) for _ in range(g)]
        desc=[[(R.randrange(2),[R.randrange(2) for _ in range(g)]) for _ in range(g)] for _ in range(d)]
        total+=check(g,d,init,desc)
for n in range(25):
    for _ in range(3):
        raw="".join(BLOCK[R.randrange(2)] for _ in range(n))
        run(raw,{})
# Check guard inequalities exactly at randomized fixed rational scales.
guard=0
for i,j,D in product(range(1,6),range(1,6),range(1,5)):
    if i>j: continue
    K=D
    while K**i<(3*D)**j: K+=1
    for _ in range(10):
        x=R.randrange(1,10**6)
        r=R.randrange(1,x+1)
        while r.bit_length()**j>x.bit_length()**i: r=max(1,r//2)
        rp=R.randrange(1,(2*r+2)**D+1)
        xp=(2*x+2)**K
        assert rp<=xp and rp.bit_length()**j<=xp.bit_length()**i
        guard+=1
print(f"P869: 252 random layered circuits ({total} actual raw steps), 75 residual/arbitrary block words, {guard} exact guard controls PASS")
