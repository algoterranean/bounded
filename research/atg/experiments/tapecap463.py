"""G463 genuine serialized native prefix cap controls (not full NFA enumeration)."""
from pathlib import Path
import sys,collections
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
from complete406 import start,step
def tapevec(conf,Q):
    A,B=conf[4:6];v=0
    for k,arr in enumerate((A,B)):
        for j in range(Q+1):
            trit=arr.get(j,0);assert 0<=trit<3
            v|=1<<(3*(k*(Q+1)+j)+trit)
    return v
def reduce(x,basis):
    while x:
        j=x.bit_length()-1
        if j not in basis:return x
        x^=basis[j]
    return 0
def observe(e,F,c,base=None,basis=None,layers=None):
    q,rows=read_table(e);Q=(len(F)+2)**2;z=[start()];cross=collections.Counter()
    for h in range(1,Q+1):
        old=z[-1];new=step(q,rows,F,old);z.append(new)
        if old[1]!=new[1]:cross[min(old[1],new[1])]+=1
        outside=(h not in layers or reduce(tapevec(new,Q)^layers[h][0],layers[h][1])!=0) if layers is not None else (base is not None and reduce(tapevec(new,Q)^base,basis)!=0)
        cut=any(v>c for v in cross.values())
        if outside:return z,'tape',cross
        if cut:return z,'cut',cross
        if new[0]>=q or h==Q:return z,'normal',cross
    raise AssertionError
def check_spatial(e,F,z,reason,c,base,basis,layers=None):
    q,rows=read_table(e);Q=(len(F)+2)**2;last=len(z)-1
    # Group actual prefix rows by scanned physical cell; replay each local visit
    # independently from its deposited entry record and match all chronological rows.
    groups=collections.defaultdict(list);a=0
    for h in range(1,last+1):
        if z[h-1][1]!=z[h][1] or h==last:
            groups[z[a][1]].append((a,h,z[a]));a=h
    bytime={0:z[0]};boundary=collections.defaultdict(list)
    for cell,visits in sorted(groups.items()):
        for a,b,entry in visits:
            x=entry
            for h in range(a,b):
                assert x[1]==cell
                y=step(q,rows,F,x)
                if x[1]!=y[1]:
                    assert h==b-1
                    boundary[min(x[1],y[1])].append((h+1,y[1]-x[1],y))
                if h in bytime:assert bytime[h]==x
                bytime[h]=x
                if h+1 in bytime:assert bytime[h+1]==y
                bytime[h+1]=y;x=y
    assert [bytime[h] for h in range(last+1)]==z
    full=[(j,list(sorted(rs,key=lambda r:r[0]))) for j,rs in boundary.items()]
    excess=[(j,rs) for j,rs in full if len(rs)>c]
    assert len(excess)<=1
    if excess:assert len(excess[0][1])==c+1 and excess[0][1][-1][0]==last
    def inside(h,x):
        tv=tapevec(x,Q)
        if layers is not None:return h in layers and reduce(tv^layers[h][0],layers[h][1])==0
        return reduce(tv^base,basis)==0
    assert all(inside(h,x) for h,x in enumerate(z[:-1]))
    outside=not inside(last,z[-1])
    assert reason==('tape' if outside else 'cut' if excess else 'normal')
    if reason=='normal':assert z[-1][0]>=q or last==Q
    return last
def acquire(e,words,c,d):
    Q=(len(words[0])+2)**2;assert all((len(f)+2)**2==Q for f in words)
    target=[observe(e,f,c)[0] for f in words]
    actual_vectors={tapevec(x,Q) for z in target for x in z}
    base=tapevec(start(),Q);basis={};points=[base];checked=0;simultaneous=0
    while True:
        observations=[observe(e,f,c,base,basis) for f in words]
        for f,(z,reason,cross) in zip(words,observations):
            checked+=check_spatial(e,f,z,reason,c,base,basis)
            if reason=='tape' and any(v>c for v in cross.values()):simultaneous+=1
        exits=[z[-1] for z,reason,_ in observations if reason=='tape']
        if not exits:
            assert all(reduce(x^base,basis)==0 for x in actual_vectors)
            return 'closed',len(basis),any(reason=='cut' for _,reason,_ in observations),checked,simultaneous
        x=tapevec(exits[0],Q);v=reduce(x^base,basis);assert v and x in actual_vectors
        if len(basis)==d:return 'rank',len(points)+1,False,checked,simultaneous
        basis[v.bit_length()-1]=v;points.append(x)
# Real native examples, all words positive and padded-state interpretation exact.
F=[cnf([[1]]),cnf([[-1]])];assert V(F[0],'1') and V(F[1],'0')
blankwalk=table(1,lambda s,i,a,b:(2 if i==3 else 0,a,b,1 if i==3 else 2,2,1,0))
writewalk=table(1,lambda s,i,a,b:(2 if i==3 else 0,1,b,1 if i==3 else 2,2,1,0))
bounce=table(1,lambda s,i,a,b:(0,a,b,2 if i==0 else 0,1,1,0))
# First c+1 crossing simultaneously writes a nonblank at physical origin.
both=table(3,lambda s,i,a,b:(min(s+1,2),1 if s==2 else a,b,2 if i==0 else 0,1,1,0))
terminal=table(1,lambda s,i,a,b:(2,1,b,1,1,1,2))
r1=acquire(blankwalk,F,2,2);assert r1[:3]==('closed',0,False)
assert max(x[2] for x in observe(blankwalk,F[0],2)[0])>10
r2=acquire(writewalk,F,2,3);assert r2[:2]==('rank',5)
r3=acquire(bounce,F,2,3);assert r3[:3]==('closed',0,True)
r4=acquire(both,F,2,3);assert r4[:3]==('closed',1,True) and r4[4]>=1
r5=acquire(terminal,F,2,3);assert r5[:3]==('closed',1,False)
print(f"passed actual blank far-head rank0, write rank escape5, blank bounce crossing escape, simultaneous/terminal-write priority; {sum(r[3] for r in (r1,r2,r3,r4,r5))} genuine prefix row comparisons")
import random
rng=random.Random(463);counts=collections.Counter();total=0
for _ in range(150):
    q=rng.randrange(1,5)
    e=table(q,lambda s,i,a,b:(rng.randrange(q+2),rng.randrange(3),rng.randrange(3),
                              rng.randrange(3),rng.randrange(3),rng.randrange(3),rng.randrange(3)))
    rr=acquire(e,F,2,3)
    counts[(rr[0],rr[2])]+=1;total+=rr[3]
print(f"passed 150 random serialized finite-source cap controls, {total} actual prefix row comparisons; cases {dict(counts)}")
def acquire_layers(e,words,c,d):
    Q=(len(words[0])+2)**2;assert all((len(f)+2)**2==Q for f in words)
    target=[observe(e,f,c)[0] for f in words]
    target_bytime=collections.defaultdict(set)
    for z in target:
        for t,x in enumerate(z):target_bytime[t].add(tapevec(x,Q))
    layers={0:(tapevec(start(),Q),{})};points={0:[tapevec(start(),Q)]};checked=0
    while True:
        observations=[observe(e,f,c,layers=layers) for f in words]
        for f,(z,reason,cross) in zip(words,observations):
            checked+=check_spatial(e,f,z,reason,c,None,None,layers)
        escapes=[(len(z)-1,z[-1]) for z,reason,_ in observations if reason=='tape']
        if not escapes:
            assert set(layers)==set(target_bytime)
            for h,vs in target_bytime.items():
                base,basis=layers[h]
                assert all(reduce(v^base,basis)==0 for v in vs)
            return 'closed',max(len(b) for a,b in layers.values()),len(layers),checked
        h,x=escapes[0];v=tapevec(x,Q);assert v in target_bytime[h]
        if h not in layers:layers[h]=(v,{});points[h]=[v];continue
        base,basis=layers[h];a=reduce(v^base,basis);assert a
        if len(basis)==d:return 'rank',len(points[h])+1,h,checked
        basis[a.bit_length()-1]=a;points[h].append(v)
lr=acquire_layers(writewalk,F,2,0)
assert lr[0:2]==('closed',0) and lr[2]>10
# Two raw histories differing in scanned data give an actual same-time rank exit at cap zero.
datawrite=table(1,lambda s,i,a,b:(2 if i==3 else 0,i-1 if i in (1,2) else a,b,1 if i==3 else 2,2,1,0))
lr2=acquire_layers(datawrite,F,2,0);assert lr2[0:2]==('rank',2)
print(f"passed time-indexed chart contrast: sequential writer global rank escape, layered rank0 on {lr[2]} elapsed layers; genuine same-row independent pair at t={lr2[2]}; {lr[3]+lr2[3]} prefix row comparisons")
