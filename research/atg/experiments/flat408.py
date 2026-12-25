"""D408 finite control: bounded rank slicing, exact product/flat row conversion and traces."""
from itertools import product
from random import Random

H=3
SCANS=list(product(range(4),*([range(3)]*5)))
def rank(a):
    M=a+1;b=M.bit_length()
    p=[1<<j for j in range(b)]
    R=[tuple((i//j)%2 for j in p) for i in range(M+1)]
    assert R[0]==(0,)*b and R[-1][-1]==1
    for x,y in zip(R,R[1:]):
        assert y==tuple(v^(all(x[k] for k in range(j))) for j,v in enumerate(x))
    return R

def slice_rank(R,q):
    b=max(j for j,v in enumerate(R[q+1]) if v)+1
    assert all(not any(x[b:]) for x in R[:q+2])
    return [x[:b] for x in R[:q+2]]

def flatten(P,q):
    a=H*(q+2);R=rank(a);Rq=slice_rank(R,q);F={}
    for v in range(a):
        h,u=divmod(v,q+2)
        for sc in SCANS:
            dest,w,m=P[h,u,sc];tag=dest[0]
            if tag=='yes':d=a
            elif tag=='no':d=a+1
            else:
                h2=dest[1];u2=u if tag=='keep' else Rq.index(dest[2])
                d=h2*(q+2)+u2
            F[v,sc]=(R[d],w,m)
    return F

def unflatten(F,a):
    R=rank(a);P={}
    for h in range(H):
        for u in range(a+2):
            for sc in SCANS:
                if h==0 and u<a:
                    d,w,m=F[u,sc];v=R.index(d)
                    tag=('yes',) if v==a else ('no',) if v==a+1 else ('set',0,R[v])
                    P[h,u,sc]=(tag,w,m)
                else:P[h,u,sc]=(('no',),sc[1:],(1,)*6)
    return P

def walk(T,size,raw,steps,prod):
    tape=[0]+[int(x)+1 for x in raw]+[3]
    W=[{} for _ in range(5)];heads=[0]*6;s=(0,0) if prod else 0
    R=rank(size);rows=[]
    for t in range(steps+1):
        flat=s[0]*(size+2)+s[1] if prod and isinstance(s,tuple) else s
        if prod and s=='yes':flat=H*(size+2)
        if prod and s=='no':flat=H*(size+2)+1
        rows.append((s,flat,tuple(heads),tuple(tuple(sorted(w.items())) for w in W)))
        live=isinstance(s,tuple) if prod else s<size
        if t==steps or not live:
            continue
        sc=(tape[heads[0]],)+tuple(w.get(x,0) for w,x in zip(W,heads[1:]))
        row=T[s[0],s[1],sc] if prod else T[s,sc]
        dest,ww,mm=row
        for w,x,v in zip(W,heads[1:],ww):
            if v:w[x]=v
            else:w.pop(x,None)
        heads=[max(0,x+d-1) for x,d in zip(heads,mm)]
        heads[0]=min(len(tape)-1,heads[0])
        if not prod:s=R.index(dest)
        elif dest[0] in ('yes','no'):s=dest[0]
        elif dest[0]=='keep':s=(dest[1],s[1])
        else:s=(dest[1],R.index(dest[2]))
    return rows

rng=Random(408);traces=fields=0
for q in range(1,160):
    assert slice_rank(rank(H*(q+2)),q)==rank(q)
for q in (1,2,3,7):
    Rq=rank(q);P={}
    for h in range(H):
        for u in range(q+2):
            for sc in SCANS:
                mode=rng.choice(('keep','keep','set','set','set','yes','no'))
                d=(mode,rng.randrange(H)) if mode=='keep' else (mode,rng.randrange(H),rng.choice(Rq)) if mode=='set' else (mode,)
                P[h,u,sc]=(d,tuple(rng.randrange(3) for _ in range(5)),tuple(rng.randrange(3) for _ in range(6)))
    a=H*(q+2);F=flatten(P,q);P2=unflatten(F,a)
    for n in range(8):
        for raw in map(''.join,product('01',repeat=n)):
            x=walk(P,q,raw,35,True);y=walk(F,a,raw,35,False);z=walk(P2,a,raw,35,True)
            for r,s,t in zip(x,y,z):
                assert r[1:]==s[1:]
                st=t[0]
                v=st[1] if isinstance(st,tuple) else a if st=='yes' else a+1
                assert not isinstance(st,tuple) or st[0]==0
                assert (v,)+t[2:]==s[1:]
                fields+=2
            traces+=2
print('rank slices',159,'same-clock trace conversions',traces,'checkpoint comparisons',fields)
