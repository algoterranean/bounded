from itertools import product
from collections import defaultdict
from random import Random
from math import prod
R=Random(1530);c=[0,0,0,0,0]
# Actual literal raw encoding for marked assignments.
def raw(f):
    z=[]
    for cl in f:
        z.extend((0,0,0))
        for j,p in cl:z.extend((0,1,0 if p else 1)+(1,0,0)*(j+1)+(1,0,1))
        z.extend((0,0,1))
    return tuple(z+[1])
def parse_raw(z):
    i=0;f=[]
    while z[i:]!=(1,):
        assert z[i:i+3]==(0,0,0);i+=3;cl=[]
        while z[i:i+3]!=(0,0,1):
            assert z[i:i+2]==(0,1);p=not z[i+2];i+=3;j=0
            while z[i:i+3]==(1,0,0):j+=1;i+=3
            assert j>0 and z[i:i+3]==(1,0,1);i+=3;cl.append((j-1,p))
        i+=3;f.append(cl)
    return f
def val(f,x):return all(any(x[j]==p for j,p in cl) for cl in f)
def eqgate(out,a,b,op):
    # actual CNF exclude every inconsistent Boolean local triple
    f=[]
    for i,j,k in product((0,1),repeat=3):
        expect=(i&j) if op=='and' else (i^j)
        if k!=expect:f.append([(a,1-i),(b,1-j),(out,1-k)])
    return f
def make_control(nblocks,private):
    # boundary variables x0..x_n, plus one fresh shared input y per stage.
    nb=nblocks+1+nblocks;off=nb;clauses=[];blocks=[]
    for t in range(nblocks):
        a=t;b=nblocks+1+t;out=t+1
        ps=list(range(off,off+private));off+=private
        # first private u=a xor b; remaining private copies u_i=u_0 AND u_0.
        # output boundary must equal last; all private values deterministically reconstructed.
        local=eqgate(ps[0],a,b,'xor')
        for v in ps[1:]:local+=eqgate(v,ps[0],ps[0],'and')
        local += [[(out,False),(ps[-1],True)],[(out,True),(ps[-1],False)]]
        # vary raw ordering to make private variable lives overlap
        local=local[::2]+local[1::2]
        clauses+=local;blocks.append(((a,b,out),ps,local))
    return nb,off,clauses,blocks
def section(block,z):
    (a,b,o),ps,cl=block
    u=z[a]^z[b]
    if z[o]!=u:return None
    d={p:u for p in ps}
    assert val(cl,{**z,**d})
    return d
def dp(blocks,pins,cond={},mod=None):
    # explicit bag order, compute live-support suffix boundary contraction
    nb=max(v for supp,_,_ in blocks for v in supp)+1
    sups=[list(s) for s,_,_ in blocks]
    fst={s:min(i for i,vs in enumerate(sups) if s in vs) for s in range(nb)}
    lst={s:max(i for i,vs in enumerate(sups) if s in vs) for s in range(nb)}
    pins=dict(pins)
    for s,b in cond.items():
        if s in pins and pins[s]!=b:return 0
        pins[s]=b
    prev=[];states={():1}
    for i,block in enumerate(blocks):
        new=[s for s in range(nb) if fst[s]==i];live=[s for s in range(nb) if fst[s]<=i<lst[s]]
        nxt=defaultdict(int)
        for k,n in states.items():
            for a in product((0,1),repeat=len(new)):
                z=dict(zip(prev,k));z.update(zip(new,a))
                if any(s in pins and pins[s]!=z[s] for s in new):continue
                if section(block,z) is None:continue
                key=tuple(z[s] for s in live);nxt[key]+=n
                if mod:nxt[key]%=mod
        states=nxt;prev=live
    return sum(states.values()) if mod is None else sum(states.values())%mod
def primes(num):
    out=[];p=2
    while len(out)<num:
        if all(p%q for q in out if q*q<=p):out.append(p)
        p+=1
    return out
def reconstruct(nb,blocks,pins):
    p=next((p for p in primes(nb+1) if dp(blocks,pins,mod=p)),None)
    if p is None:return None
    z={}
    for s in range(nb):
        z[s]=0
        if not dp(blocks,pins,z,p):z[s]=1
        assert dp(blocks,pins,z,p)
    for block in blocks:
        priv=section(block,z);assert priv is not None;z.update(priv)
    return [z[i] for i in range(len(z))]
def leaf_compile(off,f,B,leaves):
    G=list(f);loc=[]
    for t,s,sign in leaves:
        F=B[t];n=max((j+1 for cl in F for j,p in cl),default=0)
        loc.append((off,n))
        G+=[[(s,1-sign)]+[(off+j,p) for j,p in cl] for cl in F];off+=n
    return G,loc,off
def pins_for(leaves,b):
    pins={}
    for t,s,sign in leaves:
        if b[t]:continue
        if s in pins and pins[s]!=1-sign:return None
        pins[s]=1-sign
    return pins
def lift(z,B,leaves,loc,w):
    a=list(z)
    for (t,s,sign),(off,n) in zip(leaves,loc):
        assert len(a)==off
        a+=(w[t] if z[s]==sign else [0]*n)
    return a
for _ in range(80):
    nb,off,ctrl,blocks=make_control(2,2)
    B=[R.choice(([],[[]],[[(0,True)]],[[(0,False)]])) for k in range(2)]
    leaves=[(R.randrange(2),R.randrange(nb),R.randrange(2)) for i in range(3)]
    G,loc,n=leaf_compile(off,ctrl,B,leaves);assert parse_raw(raw(G))==G
    source=[]
    for b in product((0,1),repeat=2):
        pins=pins_for(leaves,b)
        count=0 if pins is None else dp(blocks,pins)
        brute=sum(val(ctrl,z) and (pins is not None and all(z[j]==v for j,v in pins.items())) for z in product((0,1),repeat=off))
        assert brute==count # private completions unique, so equals boundary support
        c[0]+=1
        rec=None if pins is None else reconstruct(nb,blocks,pins)
        assert (rec is not None)==bool(count)
        if rec is not None:
            assert all(rec[j]==v for j,v in pins.items()) and val(ctrl,rec)
            source.append((b,rec));c[1]+=1
    ws={}
    for i,F in enumerate(B):
        l=max((j+1 for cl in F for j,p in cl),default=0)
        w=next((z for z in product((0,1),repeat=l) if val(F,z)),None)
        if w is not None:ws[i]=list(w)
    b0=[i in ws for i in range(2)]
    brute=0
    for a in product((0,1),repeat=n):
        if val(G,a):
            brute+=1
            mask=[False,False]
            for (t,s,sign),(l,k) in zip(leaves,loc):
                if a[s]==sign:mask[t]=True;assert val(B[t],a[l:l+k])
            assert any(list(b)==mask for b,z in source)
            c[2]+=1
    eligible=[(b,z) for b,z in source if all(not bit or b0[i] for i,bit in enumerate(b))]
    assert bool(eligible)==bool(brute)
    if eligible:
        b,z=eligible[0];w=lift(z,B,leaves,loc,ws);assert val(G,w);c[3]+=1
# Large private width with only 3 boundary labels per stage.
# Deliberately order the equivalent private gate clauses as three passes so all private variables stay live.
nb,off,ctrl,blocks=make_control(12,40)
a=reconstruct(nb,blocks,{0:1,12:0})
assert a is not None and val(ctrl,a) and a[0]==1 and a[12]==0
# Raw clause first/last width:
indices=defaultdict(list)
for i,cl in enumerate(ctrl):
    for j,p in cl:indices[j].append(i)
raw_width=max(sum(v[0]<=i<=v[-1] for v in indices.values()) for i in range(len(ctrl)))
# Alternate a block's private gate constraints explicitly in first/last passes to force overlapping private lives.
assert max(map(lambda b:len(b[1]),blocks))==40
c[4]+=1
print('exact modular support counts, actual modular sections, exhaustive witness projections, basis lifts, large private gadget controls:',*c,'raw width',raw_width)
