#!/usr/bin/env python3
"""R414 periodic visit-order and actual native row replay, not a formal V0 proof."""
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
from complete406 import start,step,relevant,visits

def shorttrace(e,F):
    q,rr=read_table(e);z=[start()]
    for _ in range((len(F)+2)**2):
        z.append(step(q,rr,F,z[-1]))
        if z[-1][0]>=q:return z
    raise AssertionError("control source did not halt")

def records(z):
    cuts={}
    for u in range(1,len(z)):
        x,y=z[u-1][1],z[u][1]
        if x!=y:
            r=relevant(z[u]);cuts.setdefault(min(x,y),[]).append((u,(y-x,r[0],*r[2:])))
    return cuts

def pump(z,F,a,b,K):
    n=len(F);d=b-a;rv=records(z)
    L,R=rv.get(a,[]),rv.get(b,[])
    assert [r for _,r in L]==[r for _,r in R] and L
    c=len(L)
    lidx={t:j+1 for j,(t,_) in enumerate(L)}
    ridx={t:j+1 for j,(t,_) in enumerate(R)}
    tau=len(z)-1
    vs=visits(z,[(0,a),(a+1,b),(b+1,n+1)],tau)
    vm={}; f={}
    for x,y,side in vs[1]:
        j=lidx[x] if z[x-1][1]<=a else ridx[x]
        k=lidx[y] if side==-1 else ridx[y]
        assert j not in vm
        vm[j]=(x,y);f[j]=k
    assert sorted(vm)==list(range(1,c+1)) and sorted(f.values())==list(range(1,c+1))
    assert all((j%2)==(z[vm[j][0]-1][1]<=a) for j in vm)
    order=[];copyseen=[[] for _ in range(K+1)]
    side=0;leftidx=rightidx=0;nontrivial=0
    while True:
        idx=leftidx if side==0 else rightidx
        x,y,ex=vs[side][idx]
        if side==0:leftidx+=1
        else:rightidx+=1
        order.append((x,y,0 if side==0 else (K-1)*d))
        if not ex:break
        j=lidx[y] if side==0 else ridx[y]
        i0=1 if side==0 else K
        assert (j%2)==(side==0)
        orbit=[j];v=f[j]
        while v!=j:orbit.append(v);v=f[v]
        p=len(orbit)
        ds=[1 if f[u]%2 else -1 for u in orbit]
        D=[0];E=[0];S=[0]
        for u,dx in zip(orbit,ds):
            t0,t1=vm[u]
            D.append(D[-1]+t1-t0);E.append(E[-1]+len(z[t1][-1])-len(z[t0][-1]));S.append(S[-1]+dx)
        def at(s):
            q,r=divmod(s,p)
            return i0+q*S[-1]+S[r],orbit[r],q*D[-1]+D[r],q*E[-1]+E[r]
        end=next(s for s in range(1,p*(K+1)+1) if not 1<=at(s)[0]<=K)
        explicit_duration=explicit_output=0
        for s in range(end):
            i,jj,T,O=at(s)
            assert (T,O)==(explicit_duration,explicit_output)
            x,y=vm[jj]
            copyseen[i].append(jj)
            order.append((x,y,(i-1)*d))
            explicit_duration+=y-x
            explicit_output+=len(z[y][-1])-len(z[x][-1])
        end_i,_,T,O=at(end)
        assert (T,O)==(explicit_duration,explicit_output)
        assert end_i in (0,K+1)
        nontrivial+=p>1
        side=0 if end_i==0 else 2
    assert leftidx==len(vs[0]) and rightidx==len(vs[2])
    orig_order=[next(j for j,v in vm.items() if v==(x,y)) for x,y,_ in vs[1]]
    assert all(visited==orig_order for visited in copyseen[1:])
    out=[z[0]]
    for a0,b0,shift in order:
        c0=z[a0]; shifted=(c0[0],c0[1]+shift)+c0[2:]
        assert relevant(shifted)==relevant(out[-1])
        pref=out[-1][-1]; oldpref=c0[-1]
        for t in range(a0+1,b0+1):
            cc=z[t];out.append((cc[0],cc[1]+shift)+cc[2:-1]+(pref+cc[-1][len(oldpref):],))
    assert len(out)-1==tau+(K-1)*sum(y-x for x,y in vm.values())
    G=F[:a]+F[a:b]*K+F[b:]
    return G,out,nontrivial

def main():
    rng=Random(414)
    controls=nontriv=positive=0
    # recurrent R,R,L local reversals, actual recorded right wall halt
    def zig(s,i,a,b):
        if i==3:return 3,a,b,1,1,1,0
        if i==0:return 1,a,b,2,1,1,0
        return (s+1)%3,(a+1)%3,b,0 if s==0 else 2,1,1,1+(i-1)%2 if s==1 else 0
    e=table(3,zig)
    # Explicit multi-sweep source whose accepted word has far too many output bits.
    def sweep(s,i,a,b):
        if s==0:
            if i==3:return 1,a,b,0,1,1,0
            return 0,a,b,2,1,1,0 if i==0 else 1
        if s==1:
            if i==0:return 2,a,b,2,1,1,0
            return 1,a,b,0,1,1,0
        if i==3:return 3,a,b,1,1,1,0
        return 2,a,b,2,1,1,0
    E=table(3,sweep)
    # Terminal rejecting source with right-wall visits and repeated entire clause.
    def reject(s,i,a,b):
        d=list(sweep(s,i,a,b))
        if d[0]==3:d[0]=4
        return tuple(d)
    Er=table(3,reject)
    for _ in range(60):
        F=''.join(rng.choice('01') for _ in range(rng.randrange(20,41)))
        z=shorttrace(e,F);rv=records(z)
        cand=[(a,b) for a in range(1,len(F)-1) for b in range(a+1,len(F))
              if rv.get(a) and rv.get(b) and [v for _,v in rv[a]]==[v for _,v in rv[b]]]
        for a,b in rng.sample(cand,min(5,len(cand))):
            G,t,nt=pump(z,F,a,b,rng.randrange(2,9))
            actual=shorttrace(e,G)
            assert [(relevant(x),x[-1]) for x in t]==[(relevant(x),x[-1]) for x in actual]
            controls+=1;nontriv+=bool(nt)
    for source in (E,Er):
        F=cnf([[1,-1]]*4);z=shorttrace(source,F)
        for a,b in ((24,48),(48,72)):
            for k in (2,3,5,8):
                G,t,nt=pump(z,F,a,b,k)
                actual=shorttrace(source,G)
                assert [(relevant(x),x[-1]) for x in t]==[(relevant(x),x[-1]) for x in actual]
                assert V(G,'0') and (t[-1][0]!=3 or not V(G,t[-1][-1]))
                positive+=1;controls+=1
    print(f'R414: {controls} variable-copy complete trace controls, {nontriv} nontrivial ordinal-orbit cases, {positive} positive canonical-style wrong-answer/reject pumps passed.')

if __name__=='__main__':main()
