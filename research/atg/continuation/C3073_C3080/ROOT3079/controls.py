"""Real native adaptive Val source with polynomial-size, non-finite-menu descriptor."""
from pathlib import Path
from itertools import product
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def val2(x):
    assert x>0
    return (x&-x).bit_length()-1

def build(w,loss,tag):
    assert 0<=loss<=w and w>0
    k=len(tag);clauses=[[(i,bool(bit))] for i,bit in enumerate(tag)]
    gates=[];nv=k+2*w
    def gate(a,b,f):
        nonlocal nv
        c=nv;nv+=1;gates.append((a,b,c,f))
        for x,y in product((0,1),repeat=2):clauses.append([(a,not x),(b,not y),(c,bool(f(x,y)))])
        return c
    xor=lambda a,b:a^b
    AND=lambda a,b:a&b
    OR=lambda a,b:a|b
    carry=nv;nv+=1;clauses.append([(carry,False)])
    for i in range(w):
        a=k+i;b=k+w+i
        z=gate(a,b,xor);out=gate(z,carry,xor);clauses.append([(out,False)])
        carry=gate(gate(a,b,AND),gate(z,carry,AND),OR)
    for i in range(w-loss):clauses.append([(k+w+i,False)])
    raw=N.encode_formula(clauses)
    def assign(x,y):
        assert 0<=x<1<<w and 0<=y<1<<w
        W=list(tag)+[(x>>i)&1 for i in range(w)]+[(y>>i)&1 for i in range(w)]+[0]
        for a,b,c,f in gates:
            assert c==len(W);W.append(f(W[a],W[b]))
        return W
    return raw,assign

def desc(m,z):
    M=m+2
    a=2+(sum(z.trace)+z.t+z.q)%(M-1)
    odd=list(range(1,M+1,2));b=odd[(len(z.trace)+sum(z.clock)+int(z.yes))%len(odd)]
    if b==a:b=1
    U=1+(sum((i+1)*bit for i,bit in enumerate(z.trace))+z.q)% (M*M)
    V=1+(len(z.clock)+sum(z.assignment)+z.n+int(z.yes))%(M*M)
    return U,V,a,b

def source(m,z):
    M=m+2;U,V,a,b=desc(m,z);s=2*M.bit_length()+1;t=m+1
    assert 1<=a<=M and 1<=b<=M and a!=b and 1<=U<=M*M and 1<=V<=M*M and 2**s>M*M
    c=min(val2(U)+s*val2(a),val2(V)+s*val2(b))
    retained=t*(c+m-1);loss=t//2;w=retained+loss
    # Literal descriptor guard before all variable-length word and gate data.
    k=(M*M).bit_length();tag=[1]
    for v in (U,V,a,b):tag.extend((v>>i)&1 for i in range(k))
    F,assign=build(w,loss,tag)
    X=abs(U*a**s-V*b**s)
    x=pow(X,t,1<<w);e=(-x)%(1<<w)
    W=assign(x,e);good=assign(0,0)
    return F,W,good,(U,V,a,b,s,c,retained,loss,X,e)

def make_code(q,sign):
    dest=q if sign else q+1
    return N.serialize([N.Row(dest,(0,)*5+(1,)*6)]*(N.SCAN_D*q),q,5)

def packet(E,p,F,m,w,sign):
    q,tab=p;machine=N.Machine(F,5,q,lambda s,a,v:tab[N.scan_index(s,a,v)])
    rows=[Q.snap(machine)];machine.step();rows.append(Q.snap(machine))
    return Q.build(E,F,rows,m,w if sign else None)

first=N.encode_formula([[(0,True)]])
checks=0; qchecks=0; cross=0; hits=[]; nonzero_error=[]; cases=0; maxraw=0; seen=[]
for m in range(1,6):
    rows=[]
    for q,sign in ((1,True),(2,False),(3,True)):
        E=make_code(q,sign);p=N.parse(E,5)
        z1=packet(E,p,first,m,[1],sign)
        assert Q.check_q(E,Q.mark(first),Q.mark([1]*m),Q.mark([0]),z1,p);qchecks+=1
        F,W,good,data=source(m,z1);U,V,a,b,s,c,R,L,X,e=data
        maxraw=max(maxraw,len(F));cases+=1
        ok=N.raw_verify(F,W);checks+=1
        expected=(X==0 or (m+1)*val2(X)>=R)
        assert ok==expected
        assert N.raw_verify(F,good);checks+=1
        bad=W[:];bad[-1]^=1;assert not N.raw_verify(F,bad);checks+=1
        if ok:
            hits.append((m,q))
            if e:nonzero_error.append((m,q))
        # Exact one-step native response to each genuine actual raw second challenge.
        z2=packet(E,p,F,m,good,sign)
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*m),Q.mark(W),z2,p)==(sign or not ok);qchecks+=1
        rows.append((F,W,data,ok));seen.append((m,q,data[:4],c))
    for i,j in product(range(len(rows)),repeat=2):
        F,W,data,ok=rows[i];other=rows[j]
        expected=(data[:4]==other[2][:4] and other[3])
        assert N.raw_verify(F,other[1])==expected;cross+=1
        assert not N.raw_verify(first,other[1]);assert not N.raw_verify(F,[0]);cross+=2
assert len({x[2] for x in seen})>8
print('actual Q checks',qchecks,'Val checks',checks,'cross-tag/round checks',cross,'adaptive descriptors',len({x[2] for x in seen}), 'max raw bits',maxraw,'successes',hits,'nonzero error successes',nonzero_error)
print('genuine descriptor examples',seen)

# Diverse abstract integer choices, including both bases divisible by p=2.
# Not an empirical proof of Yu's theorem; check exact common-content removal.
common=0; unequal=0; equal=0; cancel=0
for U,V,a,b,s in product(range(1,6),range(1,6),range(1,7),range(1,7),range(1,5)):
    if a==b:continue
    X=abs(U*a**s-V*b**s)
    if not X:
        assert 2**s<=max(U,V);cancel+=1;continue
    x=val2(U)+s*val2(a);y=val2(V)+s*val2(b);c=min(x,y)
    assert val2(X)>=c
    if x!=y:assert val2(X)==c;unequal+=1
    else:
        U0=U>>(val2(U));V0=V>>(val2(V));a0=a>>(val2(a));b0=b>>(val2(b))
        assert val2(X)==c+val2(abs(U0*a0**s-V0*b0**s));equal+=1
    common+=1
print('exact content removal checks',common,'unequal',unequal,'equal',equal,'exact cancellation height cases',cancel)
