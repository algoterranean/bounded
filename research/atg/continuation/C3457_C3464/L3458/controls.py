"""Arithmetic source roster / exact paid schedule from actual raw CNF grammar."""
from pathlib import Path
from math import factorial
import sys,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full
K=full.Full();N=full.N;q=K.q
rng=random.Random(3458)
def beta_pack(xs):
    b=(max(xs)+1)*factorial(max(1,len(xs)));a=0;m=1
    for j,x in enumerate(xs):
        d=1+(j+1)*b;a+=m*(((x-a)*pow(m,-1,d))%d);m*=d
    return a,b
def beta(pair,j):return pair[0]%(1+(j+1)*pair[1])
def pack_bits(xs):return (1<<len(xs))+sum(int(x)<<j for j,x in enumerate(xs))
def token(raw,t):return 4*raw[3*t]+2*raw[3*t+1]+raw[3*t+2]
def roster(raw,start):
    assert token(raw,start)==0
    t=start+1;offs=[0];names=[];pol=[]
    while token(raw,t)!=1:
        s=token(raw,t);assert s in (2,3)
        p=(s==2);j=t+1;assert token(raw,j)==4
        while token(raw,j)==4:j+=1
        assert token(raw,j)==5
        v=j-t-2;assert v>=0
        names.append(v);pol.append(p);t=j+1;offs.append(t-start-1)
    return t,offs,names,pol
cases=boundaries=litcnt=rows=0
for width in (1,2,5,10,23,50,100,175):
    for count in (0,1,2,7,16,25):
        for replicate in range(4):
            w=tuple(rng.randrange(2)for _ in range(width))
            # Actual globally offset clause token window, with preceding
            # complete clauses in raw stream; arithmetic parsing only
            # source bits, no observed state or candidate flag.
            before=[[(rng.randrange(width),rng.randrange(2))]for _ in range(replicate)]
            C=[(rng.randrange(width),rng.randrange(2))for _ in range(count)]
            raw=N.encode_formula(before+[C]+[[]])
            start=len(N.encode_formula(before))//3
            close,offs,names,pol=roster(raw,start)
            assert list(zip(names,map(int,pol)))==C
            assert offs[0]==0 and offs[-1]==close-start-1
            assert all(offs[j+1]-offs[j]==names[j]+3 for j in range(count))
            bOff=beta_pack(offs);bName=beta_pack(names or [0]);bPol=beta_pack(list(map(int,pol))or [0])
            # Paid affine collection: row 3 after genuine opening;
            # ip 3*(global first literal token)+1.
            R0=3;Ip0=3*(start+1)+1
            rpack=beta_pack([R0+4*beta(bOff,j)for j in range(count+1)])
            ipack=beta_pack([Ip0+3*beta(bOff,j)for j in range(count+1)])
            signs=pack_bits([beta(bPol,j)==1 for j in range(count)])
            assert beta(rpack,count)+3<=R0+4*(close-start+1)+3
            cells={0:2,**{j+1:x for j,x in enumerate(w)},width+1:2}
            M=N.Machine(raw,5,q,K.row)
            M.s=K.ids[('fb',('verify',N.tok('outside',cap=0,seen=0)))];M.h=3*start+1;M.tapes[2]=cells.copy()
            for _ in range(3):M.step()
            hit=cap=False
            for j in range(count+1):
                assert M.t==beta(rpack,j) and M.h==beta(ipack,j)
                assert K.states[M.s]==('fb',('verify',N.tok('inside',hit=int(hit),cap=int(cap),seen=1)))
                assert M.head[2]==0 and M.tapes[2]==cells
                boundaries+=1
                if j==count:break
                v=beta(bName,j);sg=bool((signs>>j)&1);assert (v,int(sg))==C[j]
                for _ in range(beta(rpack,j+1)-beta(rpack,j)):M.step()
                hit |= bool(w[v])==sg;cap |= v+1==width;litcnt+=1
            assert M.h==3*close+1
            for _ in range(3):M.step()
            assert K.states[M.s]==(('fb',('verify',N.tok('outside',cap=int(cap),seen=1))) if hit else ('fb',('carry',)))
            assert M.t==6+4*offs[-1]
            rows+=M.t;cases+=1
print('actual raw-grammar roster affine beta schedules',cases,'boundaries',boundaries,'literals',litcnt,'physical rows',rows)
