"""Literal shared seed functional dependence resolution proof and menu extraction.
No proof search; explicit proof certificates, actual historical Q validation."""
from pathlib import Path
from itertools import product,combinations
import sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2865_C2872'/'R2865'))
sys.path.insert(0,str(root/'C2873_C2880'/'R2873'))
sys.path.insert(0,str(root/'C2129_C2136'/'G2132'))
import menu as M # prior dependency controls separately counted
# use actual native helper from R2873; it also imports/replays own prior controls
import pigeon as P
Q=P.Q;N=P.N
cl=M.cl;pos=M.pos;neg=M.neg;res=M.res
def bits(i,h):return tuple(bool(i>>j&1) for j in range(h))
def seed_formula(K):
    h=(K-1).bit_length();B=list(range(2*K,2*K+h))
    H=[cl((v+side*K,b) for v,b in c) for side in range(2) for c in P.onehot(K)]
    index={}
    for side in range(2):
        for i in range(K):
            for t,b in enumerate(bits(i,h)):
                index[side,i,t]=len(H);H.append(cl([neg(side*K+i),(B[t],b)]))
    sel={};or_clause=len(H)
    H.append(cl(pos(2*K+h+j) for j in range(2*K)))
    links={}
    for i in range(K):
        for b in (False,True):
            s=2*K+h+2*i+int(b);sel[i,b]=s
            links[i,b,0]=len(H);H.append(cl([neg(s),(i,b)]))
            links[i,b,1]=len(H);H.append(cl([neg(s),(K+i,not b)]))
    return H,B,index,sel,links,or_clause
def explicit_proof(K,H,B,index,sel,links,or_clause):
    h=len(B);P0=[('ax',i,c) for i,c in enumerate(H)]
    def rr(a,b,v):
        if pos(v) not in P0[a][-1]:a,b=b,a
        c=res(P0[a][-1],P0[b][-1],v)
        P0.append(('r',a,b,v,c));return len(P0)-1
    cross={}
    for i in range(K):
        for j in range(K):
            if i==j:continue
            t=next(t for t in range(h) if bits(i,h)[t]!=bits(j,h)[t])
            q=rr(index[0,i,t],index[1,j,t],B[t])
            assert P0[q][-1]==cl([neg(i),neg(K+j)])
            cross[i,j]=q
    E={};rowR=len(P.onehot(K))
    for i in range(K):
        # Left selected index i implies right same index.
        cur=rowR
        for j in range(K):
            if j!=i:cur=rr(cur,cross[i,j],K+j)
        assert P0[cur][-1]==cl([neg(i),pos(K+i)]);E[i,0]=cur
        cur=0
        for j in range(K):
            if j!=i:cur=rr(cur,cross[j,i],j)
        assert P0[cur][-1]==cl([pos(i),neg(K+i)]);E[i,1]=cur
    cur=or_clause
    for i in range(K):
        for b in (False,True):
            side=0 if b else 1
            a=rr(links[i,b,side],E[i,side],i+K*side)
            n=rr(a,links[i,b,1-side],i+K*(1-side))
            assert P0[n][-1]==cl([neg(sel[i,b])])
            cur=rr(cur,n,sel[i,b])
    M.verify(H,P0)
    return P0
def extract(K,H,B,sel,P0):
    menu=[];nR=0
    for u in range(2**len(B)):
        fixed=dict(zip(B,bits(u,len(B))));a=[]
        for i in range(K):
            r=fixed|{s:False for s in sel.values()}
            r[sel[i,False]]=True
            H1,P1=M.restrict(H,P0,r)
            side,_=M.empty_side(H1,P1,K,2)
            a.append(not bool(side))
            nR+=len(P1)
        menu.append(tuple(a))
        if u<K:assert tuple(a)==tuple(j==u for j in range(K))
    return menu,nR
proofsum=rawsum=prsum=rawchecks=qchecks=0
for K in (2,3,4,5,8):
    H,B,index,sel,links,or_clause=seed_formula(K)
    pi=explicit_proof(K,H,B,index,sel,links,or_clause)
    raw=N.encode_formula([sorted(c) for c in H])
    assert not N.raw_verify(raw,[False]*(2*K+len(B)+2*K));rawchecks+=1
    menu,nR=extract(K,H,B,sel,pi)
    F=N.encode_formula([sorted(c) for c in P.onehot(K)])
    G=N.encode_formula([sorted(c) for c in P.onehot(K)]+[[(0,True),(0,False)]])
    valid=[a for a in menu if N.raw_verify(F,a)]
    assert set(valid)=={tuple(j==i for j in range(K)) for i in range(K)}
    rawchecks+=len(menu)
    print('K',K,'seed width',len(B),'U_seed actual raw bits',len(raw),'proof DAG',len(pi),
          'menu size',len(menu),'restricted lines',nR)
    proofsum+=len(pi);rawsum+=len(raw);prsum+=nR
    if K in (2,3):
        E=P.distinguish(F,G);HF,parsed=P.run(E,F);HG,_=P.run(E,G)
        u=Q.mark([1,1]);rF=Q.build(E,F,HF,2)
        assert Q.check_q(E,Q.mark(F),u,Q.mark([0]*K),rF,parsed)
        qchecks+=1
        for a in valid:
            rG=Q.build(E,G,HG,2,a)
            assert Q.check_q(E,Q.mark(G),u,Q.mark([0]*K),rG,parsed)
            assert not Q.check_q(E,Q.mark(F),u,Q.mark(a),rF,parsed)
            qchecks+=2
print('new raw checks',rawchecks,'U_seed bits',rawsum,'proof lines',proofsum,
      'restricted lines',prsum,'actual extracted-menu Q checks',qchecks)
