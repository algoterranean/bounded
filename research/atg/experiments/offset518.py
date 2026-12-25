#!/usr/bin/env python3
"""R518 variable offset convolution and real normalized traces."""
from itertools import product
from random import Random
from lower486 import span,rank
from product502 import phi,orth
from split512 import pad,L,R,N,cnf,V,table,read_table

def out(Lw,Rw,j,M):
    S=[]
    for r in range(j+1):S.append(Lw[r//2] if r%2==0 else Rw[r//2])
    return (''.join(S)+'0'*M)[:M]
def local(Lw,Rw,j,M):
    p=[0,0];z=[];S=[];P=[]
    for r in range(j+1):
        side=r%2;word=(Lw if side==0 else Rw)[r//2];S.append(word);P.append(tuple(p));p[side]+=len(word)
    for q in range(1,M+1):
        v=0
        for r in range(j+1):
            side=r%2
            for a in range(M+1):
                h=q-P[r][side]-a
                val=int(S[r][h-1]) if 1<=h<=len(S[r]) else 0
                v^=val*(a==P[r][1-side])
        z.append(str(v))
    return ''.join(z)
def bits(s):return sum((x=='1')<<j for j,x in enumerate(s))
def proj(x,I):return sum(1<<j for j,k in enumerate(I) if x>>k&1)
def test(A,B,j,M,b,O):
    outputs=[out(a,c,j,M) for a,c in product(A,B)];assert outputs==[local(a,c,j,M) for a,c in product(A,B)]
    rows=[phi(bits(v),M,b) for v in outputs];N0=len(rows);Z=[k for k in range(N0) if k not in O];m=rows[0].bit_length()
    p=sum(1 for s in range(1<<M) if s.bit_count()<=b)
    C=span(sum(1<<i for i,r in enumerate(rows) if r>>q&1) for q in range(p));D=orth(C,N0)
    assert rank([rows[k] for k in O])==len(C).bit_length()-1-len(Z)+rank(proj(w,Z) for w in D)
    # Check local factor product code contains exact global coefficient code.
    def flag(side,words):
        factors=[]
        for r in range(j+1):
            prefix=[sum(len(w[k]) for k in range((r+1-side)//2)) for w in words]
            for a in range(M+1):
                if r%2!=side:
                    factors.append(sum((p0==a)<<i for i,p0 in enumerate(prefix)))
                else:
                    for q in range(1,M+1):
                        factors.append(sum((int(w[r//2][q-p0-a-1]) if 1<=q-p0-a<=len(w[r//2]) else 0)<<i for i,(w,p0) in enumerate(zip(words,prefix))))
        G={(1<<len(words))-1}
        for _ in range(b):G|={x&y for x in G for y in factors}
        return span(G)
    U=flag(0,A);W=flag(1,B)
    outer=span(sum(1<<(r*len(B)+c) for r in range(len(A)) for c in range(len(B)) if x>>r&1 and y>>c&1) for x in U for y in W)
    assert C<=outer
    # A deterministic polynomial coefficient vector; actual truth-rank bound.
    f=[(r&0b101101101).bit_count()%2 for r in rows]
    rankF=rank(sum(f[a*len(B)+d]<<d for d in range(len(B))) for a in range(len(A)))
    assert rankF<=sum(((j+1)*(M+1))**d*M**(d//2) for d in range(b+1))
    return rows

def run(e,G,cut):
    q,rs=read_table(e);raw=[0]+[int(x)+1 for x in G]+[3];s=i=0;vis=[''];output=''
    for _ in range((len(G)+2)**2):
        d,a,b,di,dj,dk,x=rs[((s*4+raw[i])*3)*3];assert a==b==0 and dj==dk==1
        nn=min(len(G)+1,max(0,i+di-1))
        if x:vis[-1]+=str(x-1);output+=str(x-1)
        if d<q and (i<=cut)!=(nn<=cut):vis.append('')
        s,i=d,nn
        if s>=q:break
    assert s==q and V(G,output)
    return tuple(vis),output

def main():
    P=cnf([[1,-1]]);P2=cnf([[2,-2]]);N1=cnf([[-1,1]])
    left=[P,P2];right=[P,N1];q=L+20
    def row(s,i,a,b):
        if i==0:return 0,a,b,2,1,1,0
        if i==3:return q,a,b,1,1,1,0
        emit=2 if s==11 and i==1 else i if s==L+5 else 0
        return min(s+1,q-1),a,b,2,1,1,emit
    e=table(q,row);A=[];B=[];Y={};width=set()
    for a,u in enumerate(left):
        for d,v in enumerate(right):
            F=u+v;width.add(len(F));G=u+pad(L-len(u))+v+pad(R-len(v))+P+pad(N-L-R-len(P))
            vis,y=run(e,G,L);assert V(F,y) and len(vis)==2
            if d==0:A.append((vis[0],))
            else:assert A[a]==(vis[0],)
            if a==0:B.append((vis[1],))
            else:assert B[d]==(vis[1],)
            Y[a,d]=(y+'00')[:2]
    assert len(width)==2 and A==[('',),('1',)] and B==[('0',),('1',)]
    assert all(Y[a,d]==local(A[a],B[d],1,2) for a,d in Y)
    assert all(any(len({Y[a,d][q] for d in range(2)})>1 for a in range(2)) and any(len({Y[a,d][q] for a in range(2)})>1 for d in range(2)) for q in range(2))
    test(A,B,1,2,1,[0,1,2]);test(A,B,1,2,2,[0,1,2,3])
    rng=Random(518);Ntest=200
    for _ in range(Ntest):
        j=rng.randrange(0,5);M=rng.randrange(1,6);b=rng.randrange(0,3)
        def side(n):
            r=[rng.randrange(0,3) for _ in range(n)]
            while sum(r)>M:r[r.index(max(r))]-=1
            return tuple(''.join(str(rng.randrange(2)) for _ in range(k)) for k in r)
        A=[side(j//2+1) for _ in range(rng.randrange(1,4))];B=[side((j+1)//2) for _ in range(rng.randrange(1,4))]
        O=[k for k in range(len(A)*len(B)) if rng.random()<.7];test(A,B,j,M,b,O)
    print(f'R518: 4 real serialized D512 normalized variable-length native runs, 2 raw widths, common cut, no absolute coordinate side ownership; {Ntest} exact offset/partial erasure tests.')
if __name__=='__main__':main()
