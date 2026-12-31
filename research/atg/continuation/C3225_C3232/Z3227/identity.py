"""Literal old IPS packet ↔ unrestricted F2 PIT circuits.
Small deterministic-seeded native fixture tests only: archived getirr
is a random search; the asymptotic deterministic construction uses Shoup.
Formal identities below use exact polynomial coefficient supports."""
from pathlib import Path
import sys,itertools,random
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C3217_C3224/Z3219'))
from prefix import N,code,parser,packet,check_setup,rejection,evalg,val,dec
rng=random.Random(3227)

def node(g,op,a=0,b=0):
    g.append((op,a,b));return len(g)-1

def copy(g,old,inputs):
    r=[]
    for op,a,b in old:
        if op==2:r.append(inputs[a])
        elif op in (0,1):r.append(node(g,op))
        else:r.append(node(g,op,r[a],r[b]))
    return r[-1]

def forward(D,n):
    F=[[(0,True)],[(0,False)]]+[[(j,True)]for j in range(1,n)]
    G=list(D);d=len(G)-1
    one=node(G,1);z0=node(G,2,n);z1=node(G,2,n+1)
    z=node(G,3,z0,z1);s=node(G,3,one,d);node(G,4,z,s)
    return F,G

def reverse(F,G,n):
    H=[];X=[node(H,2,j)for j in range(n)]
    t=node(H,2,n);zero=node(H,0);one=node(H,1)
    Z=[]
    for c in F:
        z=one
        for j,b in c:
            u=node(H,3,X[j],one)if b else X[j]
            z=node(H,4,z,u)
        Z.append(z)
    for x in X:Z.append(node(H,3,node(H,4,x,x),x))
    d0=copy(H,G,X+[zero]*len(Z))
    d1=node(H,3,copy(H,G,X+Z),one)
    node(H,3,d0,node(H,4,t,d1))
    return H

def symbolic(g,n):
    zero=(0,)*n;r=[]
    for op,a,b in g:
        if op==0:v=set()
        elif op==1:v={zero}
        elif op==2:v={tuple(int(i==a)for i in range(n))}
        elif op==3:v=r[a]^r[b]
        else:
            v=set()
            for m in r[a]:
                for k in r[b]:
                    j=tuple(x+y for x,y in zip(m,k));v.symmetric_difference_update({j})
        r.append(v)
    return r[-1]

def main():
    checks=mutations=polys=zeroes=0
    for n in (1,2,3):
        Ds=[[(0,0,0)],[(1,0,0)],[(2,0,0)],[(2,0,0),(4,0,0),(3,0,1)],
            [(2,0,0),(3,0,0)],[(2,n-1,0),(4,0,0),(4,1,1)]]
        for D in Ds:
            F,G=forward(D,n);raw,q,m=packet(F,G,n)
            assert check_setup(F,raw,q,n)==(G,val(dec(q)[1]),m)
            assert all(not N.raw_verify(raw,w)for w in itertools.product((0,1),repeat=n))
            H=reverse(F,G,n);assert parser(code(H),n+1)==H
            d=symbolic(D,n);h=symbolic(H,n+1)
            assert h=={a+(1,)for a in d}
            polys+=1;zeroes+=not d
            f=val(dec(q)[1])
            for _ in range(32):
                a=[rng.getrandbits(m)for _ in range(n)]
                point=tuple((x>>j)&1 for x in a for j in range(m))
                v=evalg(D,a,f)
                assert rejection(F,G,f,m,n,point)==(v!=0)
                t=rng.getrandbits(m)
                from prefix import E
                assert evalg(H,a+[t],f)==E['mul'](t,v,f)
                checks+=1
            assert check_setup(F,raw,q[:-1],n) is None;mutations+=1
    print('exact formal PIT↔IPS polynomial reductions',polys,'zero circuits',zeroes,'field evaluations',checks,'raw marker rejects',mutations)
if __name__=='__main__': main()
