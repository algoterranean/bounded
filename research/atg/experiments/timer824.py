#!/usr/bin/env python3
"""Physical unit timer rows and original source checkpoints for fixed-k compiler."""
import random, sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"baseline"/"Track_A"))
from checks import table, read_table
rng=random.Random(824)
cases=rows=checkpoints=0
for N in range(2,9):
    F="".join(str(rng.randrange(2)) for _ in range(N-2))
    raw=[0]+[int(x)+1 for x in F]+[3]
    for k in range(2,6):
        q=3
        rules0={(s,i,a,b):(rng.randrange(q+2),rng.randrange(3),rng.randrange(3),
                            rng.randrange(3),rng.randrange(3),rng.randrange(3),rng.randrange(3))
                for s in range(q) for i in range(4) for a in range(3) for b in range(3)}
        E=table(q,lambda s,i,a,b:rules0[s,i,a,b]); _,rs=read_table(E)
        # input, W1,W2,O,I,J
        heads=[0]*6; W=[{} for _ in range(5)]; t=[0]
        def scan(a):return raw[heads[0]] if a==0 else W[a-1].get(heads[a],0)
        def tick(moves=None,writes=None):
            for a,v in (writes or {}).items():
                if v:W[a-1][heads[a]]=v
                else:W[a-1].pop(heads[a],None)
            for a,d in (moves or {}).items():
                heads[a]=max(0,heads[a]+d)
                if a==0:heads[a]=min(N-1,heads[a])
            t[0]+=1
        tick({3:1,4:1})
        for p in range(N):
            assert heads[0]==p and scan(4)==0
            tick({0:1,4:1},{4:1})
        assert scan(4)==0
        tick({0:-1,4:-1})
        for _ in range(N):
            assert scan(4)==1
            tick({0:-1,4:-1})
        assert heads==[0,0,0,1,0,0] and t[0]==2*N+2
        old,new=4,5; L=N; formula=2*N+2
        for phase in range(1,k):
            K=N*L; start=t[0]
            assert heads[old]==heads[new]==heads[0]==0 and scan(old)==0 and not W[new-1]
            tick({new:1})
            for p in range(N):
                assert heads[0]==p and heads[old]==0 and heads[new]==p*L+1
                tick({old:1})
                for _ in range(L):
                    assert scan(old)==1 and scan(new)==0
                    tick({old:1,new:1},{new:1})
                assert scan(old)==0
                tick({old:-1})
                for _ in range(L):
                    assert scan(old)==1
                    tick({old:-1})
                assert scan(old)==0
                tick({0:1})
            tick({old:1})
            for _ in range(L):
                assert scan(old)==1;tick({old:1})
            assert scan(old)==0;tick({old:-1})
            for _ in range(L):
                assert scan(old)==1;tick({old:-1},{old:0})
            assert heads[old]==0 and scan(old)==0;tick()
            assert heads[new]==K+1 and scan(new)==0;tick({new:-1,0:-1})
            for _ in range(K):
                assert scan(new)==1;tick({new:-1,0:-1})
            assert heads[new]==heads[0]==0 and scan(new)==0;tick()
            assert W[new-1]=={i:1 for i in range(1,K+1)} and not W[old-1]
            M=3*K+2*L+3*N+6
            assert t[0]-start==M
            formula+=M; old,new=new,old;L=K
        tick({old:1}); formula+=1
        assert t[0]==formula and heads[:4]==[0,0,0,1] and L==N**k
        assert W[:3]==[{},{},{}]
        state=ref=0;rh=[0,0,0];rt=[{},{}];out=[]
        for h in range(1,L+1):
            assert scan(old)==1
            if state<q:
                d,a,b,di,dj,dk,x=rs[((state*4+scan(0))*3+scan(1))*3+scan(2)]
                moves={0:di-1,1:dj-1,2:dk-1,old:1};writes={1:a,2:b}
                if x:moves[3]=1;writes[3]=x
                tick(moves,writes);state=d
            else:tick({old:1})
            if ref<q:
                d,a,b,di,dj,dk,x=rs[((ref*4+raw[rh[0]])*3+rt[0].get(rh[1],0))*3+rt[1].get(rh[2],0)]
                for z,v in enumerate((a,b)):
                    if v:rt[z][rh[z+1]]=v
                    else:rt[z].pop(rh[z+1],None)
                rh=[max(0,j+m-1) for j,m in zip(rh,(di,dj,dk))]
                rh[0]=min(N-1,rh[0]);ref=d
                if x:out.append(x)
            assert state==ref and heads[:3]==rh and W[:2]==rt
            assert heads[3]==len(out)+1 and W[2]=={i+1:x for i,x in enumerate(out)}
            assert t[0]==formula+h
            checkpoints+=1
        assert scan(old)==0;tick()
        assert t[0]<=18*L and t[0]+34*N*L<=N**(k+12)
        cases+=1;rows+=t[0]
print(f"timer824 PASS: {cases} physical fixtures; {rows:,} real wrapper rows; {checkpoints:,} actual source checkpoints, exact phase times")
