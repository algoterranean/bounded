"""Finite checks of prefix completion and exact timed product; not evidence for compact SAT solvers."""
import sys
from pathlib import Path
from random import Random
from itertools import product
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import cnf, parse, V, table, read_table, run
rng=Random(315)
OPEN,CLOSE,POS,NEG,STROKE,END='000','001','010','011','100','101'

def completion(F,t):
    # Complete actual partial token without retaining any later formula material.
    G=F[:3*((t+2)//3)]
    last=G[-3:]
    if last in (POS,NEG): G+=STROKE+END
    elif last==STROKE: G+=END
    elif last==CLOSE: G+=OPEN
    else: assert last in (OPEN,END)
    j=t+4
    G+=POS+STROKE*j+END+CLOSE
    return G

prefix_checks=0
for _ in range(90):
    R=rng.choice((128,256,512,1024,2048,4096)); M=rng.randrange(1,20)
    a=''.join(rng.choice('01') for _ in range(M))
    f=[]; raw=''
    while len(raw)<=R:
        cl=[rng.choice((-1,1))*rng.randrange(1,M+1) for _ in range(rng.randrange(0,5))]
        j=rng.randrange(1,M+1)
        cl.append(j if a[j-1]=='1' else -j)
        f.append(cl);raw=cnf(f)
    for t in range(1,R//64+1):
        G=completion(raw,t); clauses,J=parse(G)
        assert len(G)<=4*t+32<=R and len(G)>=t
        assert G[:t]==raw[:t] and J==t+4
        ext=(a[:J]+'0'*J)[:J-1]+'1'
        assert V(G,ext)
        for h in range(t+1):
            # All possible cells through time t have same scanned symbols.
            assert ('<'+raw+'>')[h]==('<'+G+'>')[h]
        prefix_checks+=1

def lift(e,a,H,majority=False):
    q,r=read_table(e)
    states=[(u,i,b) for i in range(H+1) for b in range(i+1 if majority else 2) for u in range(q)]
    rev={s:k for k,s in enumerate(states)}
    assert states[0]==(0,0,0)
    Q=len(states)
    def T(s,x,y,z):
        u,i,b=states[s]
        v,*acts=r[((4*u+x)*3+y)*3+z]
        if v>=q: return Q+(v-q),*acts
        if i<H:
            B=b+a[i] if majority else b^a[i]
            return rev[v,i+1,B],*acts
        return rev[v,i,b],*acts
    return table(Q,T),states

def trace(e,F,H):
    q,rules=read_table(e); tape=[0]+[int(x)+1 for x in F]+[3]
    A={};B={};s=i=j=k=0;out=[]
    hist=[(s,i,j,k,tuple(sorted(A.items())),tuple(sorted(B.items())),tuple(out))]
    for step in range(1,min(H,(len(F)+2)**2)+1):
        if s<q:
            idx=((s*4+tape[i])*3+A.get(j,0))*3+B.get(k,0)
            s,A[j],B[k],di,dj,dk,x=rules[idx]
            i=min(len(tape)-1,max(0,i+di-1));j=max(0,j+dj-1);k=max(0,k+dk-1)
            if x:out.append(str(x-1))
        hist.append((s,i,j,k,tuple(sorted(A.items())),tuple(sorted(B.items())),tuple(out)))
    return hist
product_checks=live_checks=0
for it in range(80):
    q=rng.randrange(1,5); H=rng.randrange(1,7); a=[rng.randrange(2) for _ in range(H)]
    R={}
    for u,x,y,z in product(range(q),range(4),range(3),range(3)):
        dest=rng.randrange(q if it%2 else q+2)
        R[u,x,y,z]=(dest,*(rng.randrange(3) for _ in range(6)))
    e=table(q,lambda u,x,y,z:R[u,x,y,z])
    for maj in (False,True):
        E,states=lift(e,a,H,maj); Q=len(states)
        for n in (0,1,H//2,H,H+4):
            F=''.join(rng.choice('01') for _ in range(n))
            assert run(E,F)==run(e,F)
            original=trace(e,F,2*H+1); lifted=trace(E,F,2*H+1)
            for t,(g,h) in enumerate(zip(original,lifted)):
                assert g[1:]==h[1:]
                if g[0]<q:
                    b=sum(a[:min(t,H)])
                    assert states[h[0]]==(g[0],min(t,H),b if maj else b%2)
                    live_checks+=1
                else: assert h[0]==Q+g[0]-q
            product_checks+=1
print('Z315 prefix completions',prefix_checks,'native products',product_checks,'live endpoints',live_checks)
