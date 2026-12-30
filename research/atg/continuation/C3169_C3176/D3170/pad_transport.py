"""Exact block-direct-sum padding with one-mode-saturated matrix-unit core,
and constructive factor projection by pivot killing over F2/GF4."""
from itertools import product
from dataclasses import dataclass

def unpack(w,d):
    L=sum(d);assert len(w)%L==0
    return [tuple(tuple(w[i*L+sum(d[:j]):i*L+sum(d[:j+1])]) for j in range(3)) for i in range(len(w)//L)]
def pack(terms):return tuple(x for term in terms for v in term for x in v)
def nz(T,d):return [(i,j,h,v) for p,v in enumerate(T) if v for i,rem in [divmod(p,d[1]*d[2])] for j,h in [divmod(rem,d[2])]]
def check(T,d,terms,mul):
    out={}
    for t in terms:
        assert tuple(map(len,t))==tuple(d)
        s=[[(i,v)for i,v in enumerate(a)if v]for a in t]
        for (i,a),(j,b),(h,c) in product(*s):
            q=(i*d[1]+j)*d[2]+h
            out[q]=out.get(q,0)^mul(mul(a,b),c)
    return all(T[q]==v for q,v in out.items()) and sum(v!=0 for v in out.values())==sum(T)

def unit(n,i):return tuple(int(t==i)for t in range(n))
def eq_core(n,c):
    if n<c:
        p=c-n+1;d=(p,p,1);q=p;axis=0
        terms=[(unit(p,i),unit(p,i),(1,))for i in range(p)]
    elif c<n:
        g=n-c;r=g+1;q=r+g;d=(r,r,q);axis=2
        pairs=[(i,i)for i in range(r)]+[(0,i)for i in range(1,g+1)]
        terms=[(unit(r,i),unit(r,j),unit(q,h))for h,(i,j) in enumerate(pairs)]
    else:return (0,0,0),[],None
    assert len(terms)==q==d[axis]
    return d,terms,axis
def diag_core(p):
    return (p,p,p),[(unit(p,i),)*3 for i in range(p)],2
@dataclass
class Sum:
    d:tuple
    T:bytes
    terms:list
    axis:int
    q:int
    old:tuple
    core:tuple
def pad(T,d,terms,s,core,axis):
    D=tuple(x+y for x,y in zip(d,s));A=bytearray(D[0]*D[1]*D[2])
    for i,j,h,v in nz(T,d):A[(i*D[1]+j)*D[2]+h]=v
    for t in core:
        for i,j,h in product(*([i for i,v in enumerate(f)if v]for f in t)):
            p=((d[0]+i)*D[1]+d[1]+j)*D[2]+d[2]+h
            A[p]^=1
    out=[tuple(v+(0,)*s[j] for j,v in enumerate(t)) for t in terms]
    out.extend(tuple((0,)*d[j]+v for j,v in enumerate(t))for t in core)
    return Sum(D,bytes(A),out,axis,len(core),tuple(d),tuple(s))

def reverse(P,terms,mul,inv):
    """Find independent core marginals and pivot-correct old components,
    drop exactly q original terms, project remaining to old axes."""
    axis=P.axis;d=P.old;s=P.core
    piv={};selected=set()
    for i,t in enumerate(terms):
        a=list(t[axis][d[axis]:]);b=list(t[axis][:d[axis]])
        for j,(v,w) in sorted(piv.items()):
            if a[j]:
                z=a[j];a=[x^mul(z,y)for x,y in zip(a,v)];b=[x^mul(z,y)for x,y in zip(b,w)]
        j=next((j for j,v in enumerate(a)if v),None)
        if j is None:continue
        f=inv(a[j]);piv[j]=([mul(x,f)for x in a],[mul(x,f)for x in b]);selected.add(i)
        if len(piv)==P.q:break
    assert len(piv)==P.q==s[axis]
    output=[];mix=0
    for i,t in enumerate(terms):
        a=list(t[axis][d[axis]:]);b=list(t[axis][:d[axis]])
        for j,(v,w) in sorted(piv.items()):
            if a[j]:
                z=a[j];a=[x^mul(z,y)for x,y in zip(a,v)];b=[x^mul(z,y)for x,y in zip(b,w)]
        assert not any(a)
        if i in selected:
            assert not any(b)
            continue
        mix+=int(tuple(b)!=t[axis][:d[axis]])
        output.append(tuple(tuple(b)if j==axis else v[:d[j]] for j,v in enumerate(t)))
    assert len(output)==len(terms)-P.q
    return output,mix

def rank(rows):
    piv={}
    for a in rows:
        while a:
            j=a.bit_length()-1
            if j in piv:a^=piv[j]
            else:piv[j]=a;break
    return len(piv)
def flat_ranks(T,d):
    a,b,c=d;X=[0]*a;Y=[0]*b;Z=[0]*c
    for i,j,h,v in nz(T,d):
        assert v==1;X[i]|=1<<(j*c+h);Y[j]|=1<<(i*c+h);Z[h]|=1<<(i*b+j)
    return tuple(rank(M)for M in (X,Y,Z))
