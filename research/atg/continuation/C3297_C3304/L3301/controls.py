"""Finite independent literal transcription of actionRaw (not a Lean proof)."""
from itertools import product
Q=66
def base(m): return 10+7*m
def hold(s,w): return s,1,w,1
def act(s,a,w):
    if s==0:return (1,2,w,2)
    if s==1:
        return (1,2,1,2) if a in (1,2) else ((2,1,w,0) if a==3 else hold(Q+1,w))
    if s==2:return hold(3,w) if w==0 else (2,1,w,0)
    if s==3:return (base(0),2,w,1) if a==0 else (3,0,w,1)
    if s==6:return hold(Q+1,w) if w==0 else ((2,1,2,0) if w==1 else (6,1,1,2))
    if s in (7,8):return hold(base(s-5),w) if w==0 else (s,1,w,0)
    if s<10:return hold(Q+1,w)
    m,i=divmod(s-10,7)
    if a not in (1,2):return hold(Q,w) if a==3 and i==0 and m<2 else hold(Q+1,w)
    if i==0:return base(m)+1+(a-1),2,w,1
    if i<3:return base(m)+3+2*(i-1)+(a-1),2,w,1
    tok=2*(i-3)+(a-1)
    if m<2:return (base(2),2,w,1) if tok==0 else hold(Q+1,w)
    if m<4:
        if tok==1:return (base(1),2,w,1) if m==3 else (6,1,w,2)
        if tok==2:return base(2*m),2,w,1
        if tok==3:return base(2*m+1),2,w,1
        return hold(Q+1,w)
    if tok==4:return base(m),2,w,2
    if tok==5:
        if w==0:return hold(Q+1,w)
        return (8 if m>=6 or (m%2==0 and w==2) or (m%2==1 and w==1) else 7),2,w,0
    return hold(Q+1,w)
def simulate(bits, maxsteps=10_000_000):
    n=len(bits);s=h=k=0; tape=[0]*(n+3); steps=trials=0
    while s<Q:
        if steps>=maxsteps:raise RuntimeError((bits,steps,s,h,k))
        a=0 if h==0 else (3 if h==n+1 else 1+bits[h-1])
        if s==base(0) and h==1:trials+=1
        s,im,wr,mv=act(s,a,tape[k]);s%=Q+2;im%=3;wr%=3;mv%=3
        tape[k]=wr;h=max(0,min(n+1,h+im-1));k=max(0,k+mv-1);steps+=1
    return s==Q,steps,trials

def expected(bits):
    if len(bits)%3:return False,False
    toks=[4*a+2*b+c for a,b,c in zip(bits[::3],bits[1::3],bits[2::3])]
    clauses=[];i=0
    while i<len(toks):
        if toks[i]!=0:return False,False
        i+=1;cl=[]
        while i<len(toks) and toks[i]!=1:
            s=toks[i];i+=1;name=0
            if s not in (2,3):return False,False
            while i<len(toks) and toks[i]==4:name+=1;i+=1
            if name==0 or i==len(toks) or toks[i]!=5:return False,False
            i+=1;cl.append((name-1,s==2))
        if i==len(toks):return False,False
        i+=1;clauses.append(cl)
    width=1+max((n for cl in clauses for n,_ in cl),default=-1)
    return True,any(all(any(a[n]==sgn for n,sgn in cl) for cl in clauses) for a in product((False,True), repeat=width))

if __name__=="__main__":
    count=invalid=0
    for n in range(7):
        for bits in product((0,1),repeat=n):
            legal,want=expected(bits);got,t,k=simulate(bits)
            assert got==want,(bits,legal,want,got)
            invalid+=not legal;count+=1
    for m in (1,2):
        bits=(0,0,0,0,0,1)*m
        want=2**len(bits)
        got,t,k=simulate(bits)
        assert not got and k==want and t>=want,(m,got,t,k)
        print(f"empty clauses={m}, raw n={len(bits)}, trials={k}, elapsed={t}, expected floor={want}")
    print(f"finite raw words={count}, malformed={invalid}, all matched ordinary marked-token grammar/SAT prediction")
