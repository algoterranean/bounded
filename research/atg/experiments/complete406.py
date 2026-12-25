#!/usr/bin/env python3
"""R406 finite actual trace completion/reordering controls, not a formal V0 proof."""
from pathlib import Path
from random import Random
from collections import defaultdict
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf

def sym(F,x):
    return 0 if x==0 else 3 if x==len(F)+1 else int(F[x-1])+1

def start(): return (0,0,0,0,{}, {}, '')

def step(q,rows,F,c):
    s,x,j,k,A,B,out=c
    if s>=q:return c
    d,a,b,di,dj,dk,emit=rows[((s*4+sym(F,x))*3+A.get(j,0))*3+B.get(k,0)]
    A=A.copy(); B=B.copy(); A[j]=a; B[k]=b
    return d,min(len(F)+1,max(0,x+di-1)),max(0,j+dj-1),max(0,k+dk-1),A,B,out+('' if not emit else str(emit-1))

def trace(e,F):
    q,rows=read_table(e); out=[start()]
    for _ in range((len(F)+2)**2):out.append(step(q,rows,F,out[-1]))
    return out

def relevant(c):
    s,x,j,k,A,B,_=c
    return s,x,j,k,tuple(sorted((i,v) for i,v in A.items() if v)),tuple(sorted((i,v) for i,v in B.items() if v))

def pump(z,a,b,Q):
    assert relevant(z[a])==relevant(z[b])
    prefix=z[a][-1]; cycle=z[b][-1][len(prefix):]
    result=[]
    for t in range(Q+1):
        if t<=a:result.append(z[t]);continue
        u,r=divmod(t-a,b-a)
        c=z[a+r]
        suffix=c[-1][len(prefix):]
        result.append(c[:-1]+(prefix+cycle*u+suffix,))
    return result

def visits(z,bounds,tau):
    lists=[[] for _ in bounds]
    def which(x):return next(i for i,(l,r) in enumerate(bounds) if l<=x<=r)
    a=0; s=which(z[0][1])
    for t in range(1,tau+1):
        j=which(z[t][1])
        if j!=s or t==tau:
            lists[s].append((a,t,0 if t==tau else (1 if j>s else -1)))
            a=t;s=j
    return lists

def splice(z,oldbounds,sequence,Q,tau):
    lists=visits(z,oldbounds,tau)
    newbounds=[];left=0
    for seg in sequence:
        l,r=oldbounds[seg];newbounds.append((left,left+r-l));left+=r-l+1
    counts=[0]*len(sequence);order=[];i=0
    while True:
        seg=sequence[i];a,b,d=lists[seg][counts[i]];counts[i]+=1
        shift=newbounds[i][0]-oldbounds[seg][0]
        order.append((a,b,shift))
        if not d:break
        i+=d;assert 0<=i<len(sequence)
    assert all(count==len(lists[seg]) for count,seg in zip(counts,sequence))
    answer=[z[0]]
    for a,b,shift in order:
        c=z[a]; current=answer[-1]
        shifted=(c[0],c[1]+shift)+c[2:]
        assert relevant(shifted)==relevant(current)
        prefix=current[-1]; old_prefix=c[-1]
        for t in range(a+1,b+1):
            c=z[t];new=(c[0],c[1]+shift)+c[2:-1]+(prefix+c[-1][len(old_prefix):],)
            answer.append(new)
    if len(answer)>Q+1:return answer[:Q+1]
    answer.extend([answer[-1]]*(Q+1-len(answer)))
    return answer

def main():
    rng=Random(406)
    loops=edits=returns=0
    F=cnf([[1]]); G=F+cnf([[1,-1],[-1,1]])
    for _ in range(140):
        q=rng.randrange(1,7)
        # Live, never moves right of origin, work writes vary at actual origins.
        rr={(s,i,a,b):(rng.randrange(q),rng.randrange(3),rng.randrange(3),rng.randrange(2),1,1,rng.randrange(3))
            for s in range(q) for i in range(4) for a in range(3) for b in range(3)}
        e=table(q,lambda s,i,a,b:rr[s,i,a,b])
        z=trace(e,F); seen={}
        for b,c in enumerate(z):
            key=relevant(c)
            if key in seen:
                a=seen[key]
                W=pump(z,a,b,(len(G)+2)**2)
                actual=trace(e,G)
                assert all(relevant(x)==relevant(y) and x[-1]==y[-1] for x,y in zip(W,actual))
                loops+=1;break
            seen[key]=b
        else:raise AssertionError("finite profile cycle absent")
    for _ in range(25):
        def zig(s,i,a,b):
            if i==3:return 3,a,b,1,1,1,0
            if i==0:return 1,a,b,2,1,1,0
            return (s+1)%3,(a+1)%3,b,0 if s==0 else 2,1,1,1+(i-1)%2 if s==1 else 0
        e=table(3,zig); F=''.join(rng.choice('01') for _ in range(70))
        z=trace(e,F);tau=next(t for t,c in enumerate(z) if c[0]==3)
        cuts=defaultdict(list)
        for t in range(1,tau+1):
            x,y=z[t-1][1],z[t][1]
            if x!=y:
                # Cut coordinate separately; profile excludes absolute input coordinate.
                C=relevant(z[t]);cuts[min(x,y)].append((y-x,C[0],*C[2:]))
        cand=[]
        for g in range(1,12):
            blocks=[(a,a+g) for a in range(1,len(F)-g) if cuts[a]==cuts[a+g]]
            for a,b in blocks:
                for c,d in blocks:
                    if b<c:cand.append((a,b,c,d))
        for a,b,c,d in rng.sample(cand,min(15,len(cand))):
            bounds=[(0,a),(a+1,b),(b+1,c),(c+1,d),(d+1,len(F)+1)]
            for seq,G in [([0,1,1,2,4],F[:a]+F[a:b]*2+F[b:c]+F[d:]),
                          ([0,2,3,3,4],F[:a]+F[b:c]+F[c:d]*2+F[d:])]:
                rebuilt=splice(z,bounds,seq,(len(G)+2)**2,tau)
                actual=trace(e,G)
                assert all(relevant(x)==relevant(y) and x[-1]==y[-1] for x,y in zip(rebuilt,actual))
                edits+=1
            if any(len(v)>1 for v in visits(z,bounds,tau)):returns+=1
    print(f'R406: {loops} output-aware live-cycle completions, {edits} complete splice traces, {returns} visited-block revisitation cases passed.')

if __name__=='__main__':main()
