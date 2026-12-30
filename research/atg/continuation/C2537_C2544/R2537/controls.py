from native_prefix import *
import random
Q=S.ctx['Q']
rng=random.Random(2537);pc=nc=0
# D2530 dense affine source, followed by duplicate later clauses and tautology.
d=10;copies=3;n=d+copies;h=0
cform=sum(1<<(copies+i) for i in range(8))
rows=[(1|cform,0),((1<<1)|(1<<(copies+8)),0),((1<<2)|(1<<(copies+9)),0)]
C=[((0,1),(1,1)),((0,1),(1,0)),((0,0),(2,1)),((0,0),(2,0)),((0,1),(1,1)),((2,0),(2,1))]
t=S.balanced(list(range(len(C))))
maxcap=8
for i in range(len(C)+1):
    raw,tag,w=prefix_er(C,rows,n,h,t,i,maxcap)
    assert raw==S.raw_compile(C[:i],rows,n,h)[0] and (tag==0)==(i<4)
    if tag==0:assert Q.val(raw,w);pc+=1
    else:
        assert check_er_native(raw,w);nc+=1
        assert not check_er_native(raw,w[:-1]) and not check_er_native(raw,w[:-1]+b'\x00\x01')
        assert not check_er_native(S.raw_compile(C[:2],rows,n,h)[0],w)
        if i==4:
            Path('prefix4.raw.bits').write_bytes(raw);Path('prefix4.er.bits').write_bytes(w)
    print('prefix',i,'tag',tag,'raw bits',len(raw),'witness/proof bits',len(w),flush=True)
# Include impossible falsification sets, duplicates, empty clauses.
for _ in range(25):
 n=rng.randrange(1,5);h=0;rows=[]
 C=[tuple((j,rng.randrange(2)) for j in rng.sample(range(n),rng.randrange(0,n+1))) for _ in range(rng.randrange(1,7))]
 t=S.balanced(list(range(len(C))))
 for i in range(len(C)+1):
    raw,tag,w=prefix_er(C,rows,n,h,t,i,16)
    truth=any(S.eval_cnf(C[:i],z) for z in range(1<<n))
    assert truth==(tag==0)
    if truth:assert Q.val(raw,w);pc+=1
    else:assert check_er_native(raw,w);nc+=1
print('PASS',pc,'positive signed prefixes',nc,'native ER negative prefixes',flush=True)
