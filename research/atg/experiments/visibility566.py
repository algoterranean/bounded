#!/usr/bin/env python3
"""R566 actual macro-label visibility and simultaneous selected support controls."""
from itertools import product
from random import Random
from portfolio558 import split,rank
from forced520 import cnf,V,table,read_table,pad

def vis_cost(C,N,J,D,labels,exact):
    # C=(truth mask across records, cost); no pattern compression needed in small control.
    P0=((1<<N)-1,);T={P0:(0,())}
    for i,(m,c) in enumerate(C):
        U=dict(T)
        for P,(w,I) in T.items():
            Q=split(P,m);v=w+c,I+(i,)
            if Q not in U or v<U[Q]:U[Q]=v
        T=U
    def good(P):
        if not exact:return rank(J+list(P)+D)==rank(J+list(P))
        return all(len({labels[i] for i in range(N) if a>>i&1})==1 for a in P)
    A=[v for P,v in T.items() if good(P)]
    return min(A) if A else None

def brute_vis(C,N,J,D,labels,exact):
    A=[]
    for bits in range(1<<len(C)):
        I=tuple(i for i in range(len(C)) if bits>>i&1);P=((1<<N)-1,)
        for i in I:P=split(P,C[i][0])
        ok=rank(J+list(P)+D)==rank(J+list(P)) if not exact else all(len({labels[i] for i in range(N) if a>>i&1})==1 for a in P)
        if ok:A.append((sum(C[i][1] for i in I),I))
    return min(A) if A else None

def multi(C,K,targets,anchor):
    # C=(masks by group or None, max-presence by group, raw cost, shared cost).
    t=len(K);T={(0,)* (2*t):(0,())}
    for i,(M,G,w,c) in enumerate(C):
        D={}
        for state,(cost,path) in T.items():
            for bits in range(1<<t):
                if any(bits>>j&1 and M[j] is None for j in range(t)):continue
                z=list(state)
                for j in range(t):
                    if bits>>j&1:z[2*j]|=M[j];z[2*j+1]|=G[j]
                key=tuple(z);v=(cost+(c if bits else 0)+bits.bit_count()*w,path+(bits,))
                if key not in D or v<D[key]:D[key]=v
        T=D
    sols=[(cost+sum(anchor[j] for j in range(t) if not state[2*j+1]),p) for state,(cost,p) in T.items() if all(targets[j](state[2*j]) for j in range(t))]
    return min(sols) if sols else None

def brute_multi(C,K,targets,anchor):
    t=len(K);sol=[]
    for path in product(range(1<<t),repeat=len(C)):
        E=[0]*t;G=[0]*t;cost=0;valid=True
        for bits,(M,A,w,c) in zip(path,C):
            if any(bits>>j&1 and M[j] is None for j in range(t)):valid=False;break
            cost+=(c if bits else 0)+bits.bit_count()*w
            for j in range(t):
                if bits>>j&1:E[j]|=M[j];G[j]|=A[j]
        if valid and all(targets[j](E[j]) for j in range(t)):sol.append((cost+sum(anchor[j] for j in range(t) if not G[j]),path))
    return min(sol) if sol else None

def actual():
    # D560-style genuine common-entry nonuniform branch, no AND output gate.
    A=cnf([[-1]]);B=cnf([[2]]);L=R=480;N=1200;pos=(len(A)+6,len(A)+len(cnf([[3]]))+6);last=pos[-1]+1
    states=[('start0',),('start1',)]+[('scan',p) for p in range(last+1)]+[('branch',0),('branch',1)]
    ids={s:i for i,s in enumerate(states)};q=len(states)
    def row(s,i,a,b):
        z=states[s]
        if z==('start0',):return ids[('start1',)],a,b,1,1,1,1
        if z==('start1',):return ids[('scan',0)],a,b,2,1,1,2
        if z[0]=='branch':return q,a,b,1,1,1,0
        _,p=z
        if i==3:return ids[('branch',int(a==1 and b==1))],a,b,1,1,1,0
        p=min(last,p+1)
        if p==pos[0] and i in (1,2):return ids[('scan',p)],2-i,b,2,1,1,3-i
        if p==pos[1] and i in (1,2):return ids[('scan',p)],a,2-i,2,1,1,3-i
        return ids[('scan',p)],a,b,2,1,1,0
    e=table(q,row);_,rs=read_table(e);outs=[];keys=[];entries=[];descs=[]
    for x,y in product((0,1),repeat=2):
        left=A+cnf([[3 if x else -3],[4 if y else -4]]);G=left+pad(L-len(left))+B+pad(R-len(B))+pad(N-L-R);assert len(G)==N
        raw=[0]+[int(v)+1 for v in G]+[3];s=i=a=b=0;t=0;out='';tail=None
        while s<q and t<(N+2)**2:
            if i==L+R+1 and tail is None:tail=(s,i,t);entries.append(tail)
            d,aa,bb,di,dj,dk,z=rs[((s*4+raw[i])*3+a)*3+b];assert dj==dk==1
            if z:out+=str(z-1)
            i,s,a,b=min(N+1,max(0,i+di-1)),d,aa,bb;t+=1
            if d<q and states[d][0]=='branch':keys.append(states[d][1])
        assert s==q and V(G,out) and out=='01'+str(x)+str(y)
        outs.append(out);descs.append((t-tail[2],s,i))
    assert len(set(entries))==len(set(descs))==1 and keys==[0,0,0,1]
    J=[15]+[sum(1<<i for i,s in enumerate(outs) if s[j]=='1') for j in range(4)];D=[7,8]
    # Original-name clauses constant; fresh singleton actual clause probes jointly observe key.
    C=[(15,len(A)),(15,len(B)),(12,len(cnf([[3]]))),(10,len(cnf([[4]])))]
    assert vis_cost(C[:2],4,J,D,keys,True) is None and vis_cost(C[:2],4,J,D,keys,False) is None
    exact=vis_cost(C,4,J,D,keys,True);quot=vis_cost(C,4,J,D,keys,False)
    assert exact==quot and exact[1]==(2,3)
    # True dependency XOR all four actual output moment rows, odd AND-key label.
    assert rank(J)==3 and rank(J+D)==4 and (15&8).bit_count()%2==1
    return exact[0]

def main():
    rng=Random(566);N=180;gap=0
    for _ in range(N):
        n=rng.randrange(2,8);labels=[rng.randrange(3) for _ in range(n)];D=[sum(1<<i for i,a in enumerate(labels) if a==j) for j in set(labels)]
        J=[(1<<n)-1]+[rng.randrange(1<<n) for _ in range(rng.randrange(0,4))];C=[(rng.randrange(1<<n),rng.randrange(1,10)) for _ in range(rng.randrange(1,7))]
        for exact in (True,False):assert vis_cost(C,n,J,D,labels,exact)==brute_vis(C,n,J,D,labels,exact)
        a=vis_cost(C,n,J,D,labels,True);b=vis_cost(C,n,J,D,labels,False);gap+=b is not None and (a is None or b[0]<a[0])
    T=100
    for _ in range(T):
        K=[rng.randrange(1,4),rng.randrange(1,4)];C=[]
        for _ in range(rng.randrange(1,5)):
            M=[rng.randrange(1<<k) if rng.random()<.8 else None for k in K];G=[rng.randrange(2) for k in K]
            C.append((M,G,rng.randrange(1,5),rng.randrange(0,5)))
        anchor=[rng.randrange(1,5) for _ in K];targets=[lambda e,k=k:e==(1<<k)-1 for k in K]
        assert multi(C,K,targets,anchor)==brute_multi(C,K,targets,anchor)
    w=actual();print(f'R566: {N} exhaustive exact/quotient visibility corpora ({gap} quotient advantages), {T} exact multi-query cost cases; 4 genuine D560-style common-entry histories, convergent descriptor and real degree-defect intermediate key captured by 2 clause probes ({w} bits).')
if __name__=='__main__':main()
