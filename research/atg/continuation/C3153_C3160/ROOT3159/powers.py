"""Actual SAT/rank-coordinate compatible tensor powers and fixed-factor restrictions.
S is the literal ROOT3151 multiplication tensor of F4 in basis (1,alpha).
"""
from itertools import product
from functools import reduce
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3145_C3152/G3148'))
import ns3148 as NS

M=(1,0,0,1,0,1,1,1)
W3=((0,1,0,1,1,0),(1,1,1,1,0,1),(1,0,1,0,1,1))
W4=((1,2,3,1,1,2),(1,3,2,1,1,3))
def mul4(a,b):
    x=(a&1)*(b&1)^((a>>1)*(b>>1))
    y=(a&1)*(b>>1)^((a>>1)*(b&1))^((a>>1)*(b>>1))
    return x^(y<<1)
def xor(xs):return reduce(int.__xor__,xs,0)
def bits(i,r):return [(i>>(r-1-j))&1 for j in range(r)]
def digits(i,r,base):return [(i//base**(r-1-j))%base for j in range(r)]
def idx(ds,b):return reduce(lambda a,x:a*b+x,ds,0)
def diag(d):return tuple(int(i==j==h)for i,j,h in product(range(d),repeat=3))
def block(x,y):
    a=round(len(x)**(1/3));b=round(len(y)**(1/3));n=a+b
    assert a**3==len(x) and b**3==len(y)
    return tuple(x[(i*a+j)*a+h] if max(i,j,h)<a else
        y[((i-a)*b+j-a)*b+h-a] if min(i,j,h)>=a else 0
        for i,j,h in product(range(n),repeat=3))
def kro(x,y,mul):
    return tuple(mul(a,b) for a in x for b in y)
def tensor_power(T,b,r):
    d=b**r;ds=[digits(i,r,b) for i in range(d)]
    return tuple(reduce(lambda x,t:x&T[(t[0]*b+t[1])*b+t[2]],
               zip(ds[i],ds[j],ds[h]),1)for i,j,h in product(range(d),repeat=3))
def rank_word_power(W,b,r,mul):
    parts=[(z[:b],z[b:2*b],z[2*b:]) for z in W];out=[]
    for k in product(parts,repeat=r):
        out.append(sum((reduce(lambda a,v:kro(a,v,mul),(x[j] for x in k),(1,))for j in range(3)),()))
    return tuple(out)
def matvec(M,v):return tuple(xor(a&b for a,b in zip(row,v))for row in M)
def matmul(A,B):
    return tuple(tuple(xor(x&y for x,y in zip(a,b))for b in zip(*B))for a in A)
def inv(A):
    n=len(A);M=[list(row)+[int(i==j)for j in range(n)]for i,row in enumerate(A)]
    for i in range(n):
        p=next(j for j in range(i,n)if M[j][i]);M[i],M[p]=M[p],M[i]
        for j in range(n):
            if j!=i and M[j][i]:M[j]=[a^b for a,b in zip(M[j],M[i])]
    assert all(row[:n]==[int(i==j)for j in range(n)]for i,row in enumerate(M))
    return tuple(tuple(r[n:])for r in M)
def crt(r):
    """Evaluation at alpha on first variable, alpha/alpha+1 choices elsewhere."""
    d=2**r;columns=[]
    for i in range(d):
        ex=bits(i,r);col=[]
        for q in product((2,3),repeat=r-1):
            a=reduce(mul4,(root if e else 1 for root,e in zip((2,)+q,ex)),1)
            col.extend((a&1,a>>1))
        columns.append(tuple(col))
    E=tuple(zip(*columns));Einv=inv(E)
    eye=tuple(tuple(int(i==j)for j in range(d))for i in range(d))
    assert matmul(E,Einv)==matmul(Einv,E)==eye
    return E,Einv

def original_binary(r):
    d=2**r;E,Einv=crt(r);w=[]
    for p in range(d//2):
        for z in W3:
            u=(0,)*(2*p)+z[:2]+(0,)*(d-2*p-2)
            v=(0,)*(2*p)+z[2:4]+(0,)*(d-2*p-2)
            c=(0,)*(2*p)+z[4:]+(0,)*(d-2*p-2)
            w.append(matvec(tuple(zip(*E)),u)+matvec(tuple(zip(*E)),v)+matvec(Einv,c))
    return tuple(w)

def cp(T,n,W,mul):
    accum={}
    for z in W:
        assert len(z)==3*n
        for i,a in enumerate(z[:n]):
            if not a:continue
            for j,b in enumerate(z[n:2*n]):
                if not b:continue
                for h,c in enumerate(z[2*n:]):
                    if not c:continue
                    p=(i*n+j)*n+h
                    accum[p]=accum.get(p,0)^mul(mul(a,b),c)
    return all(accum.get(p,0)==v for p,v in enumerate(T))
def pack4(W):return bytes([b for z in W for a in z for b in (a&1,a>>1)]+[1])

def embed(z,n,positions):
    d=len(positions);assert len(z)==3*d
    out=[0]*(3*n)
    for mode,i in product(range(3),range(d)):out[mode*n+positions[i]]=z[mode*d+i]
    return tuple(out)
def diagwords(n,positions):
    return tuple(tuple(int(i==x)for i in range(n))*3 for x in positions)
def blocks_power(r):
    n=4**r;grp={}
    for i in range(n):
        ds=digits(i,r,4);key=tuple(x if x<2 else 2 for x in ds)
        grp.setdefault(key,[]).append(i)
    scalar=[];core=[]
    for key,pos in grp.items():
        j=key.count(2)
        if not j:scalar+=pos
        else:
            assert len(pos)==2**j
            core.extend(embed(z,n,pos)for z in original_binary(j))
    return scalar,tuple(core)
def specialize(Po,mapping):
    q=set()
    for mon in Po:
        vals=[mapping[x]for x in mon]
        if 0 in vals:continue
        NS.toggle(q,tuple(sorted(x[0]for x in vals if isinstance(x,tuple))))
    return q
def restrict_eq(T,n,k,positions,core,full=True):
    """Exactly specialize original variables; literal old diagonal equations or zero."""
    d=len(positions);u=k-len(core);assert 0<u<d
    pos={x:i for i,x in enumerate(positions)}
    subs={}
    for l,mode,i in product(range(k),range(3),range(n)):
        z=(l*3*n+mode*n+i)
        subs[z]=((l*3*d+mode*d+pos[i],)if i in pos else 0)if l<u else core[l-u][mode*n+i]
    _,old=NS.eqpoly(diag(d),(d,)*3,u);count=0
    # All rows for modest size; large paid dense input uses exact structured
    # constants check via full CP on core and samples literal row specialization.
    if full:
        _,eq=NS.eqpoly(T,(n,)*3,k)
        coords=product(range(n),repeat=3)
        for q,(i,j,h) in enumerate(coords):
            expected=set(old[(pos[i]*d+pos[j])*d+pos[h]])if all(x in pos for x in (i,j,h))else set()
            assert specialize(eq[q],subs)==expected
            count+=1
        for q in range(k*3*n):
            x=subs[q];expected=set(old[d**3+x[0]])if isinstance(x,tuple)else set()
            assert specialize(eq[n**3+q],subs)==expected;count+=1
    else:
        tt=tuple(v^(int(i==j==h and i in pos))for v,(i,j,h)in zip(T,product(range(n),repeat=3)))
        assert cp(tt,n,core,int.__and__)
        for i,j,h in [(positions[0],positions[0],positions[0]),(positions[-1],positions[0],positions[-1]),
                       (0,0,n-1),(n-1,n-1,n-1),(n-1,positions[1],positions[0])]:
            yy=tuple((l*3*n+i,l*3*n+n+j,l*3*n+2*n+h)for l in range(k))
            pp=yy+(((),)if T[(i*n+j)*n+h]else ())
            expected=set(old[(pos[i]*d+pos[j])*d+pos[h]])if all(x in pos for x in (i,j,h))else set()
            assert specialize(pp,subs)==expected;count+=1
        for q in range(k*3*n):
            x=subs[q];expected=set(old[d**3+x[0]])if isinstance(x,tuple)else set()
            assert specialize(((q,q),(q,)),subs)==expected;count+=1
    return u,count

def main():
    cpc=0;prodchecks=0;maxbits=0
    for r in range(1,5):
        d=2**r;T=tensor_power(M,2,r);E,Einv=crt(r)
        for i,j in product(range(d),repeat=2):
            # multiply input basis elements componentwise in CRT algebra; invert.
            p=[]
            for l in range(d//2):
                a=E[2*l][i]+2*E[2*l+1][i];b=E[2*l][j]+2*E[2*l+1][j]
                v=mul4(a,b);p.extend((v&1,v>>1))
            assert matvec(Einv,p)==T[(i*d+j)*d:(i*d+j+1)*d];prodchecks+=1
        core=original_binary(r);ext=rank_word_power(W4,2,r,mul4)
        assert len(core)==3*d//2 and cp(T,d,core,int.__and__)
        assert len(ext)==d and cp(T,d,ext,mul4)
        # Literal direct sum: threshold exactly GF4 rank.
        n=2*d;k=n;Td=block(diag(d),T)
        v4=diagwords(n,range(d))+tuple(embed(z,n,range(d,n))for z in ext)
        assert cp(Td,n,v4,mul4)
        C=tuple(embed(z,n,range(d,n))for z in core)
        u,checks=restrict_eq(Td,n,k,tuple(range(d)),C,r<=3)
        cpc+=checks;maxbits=max(maxbits,len(pack4(v4)))
        print('amplified r',r,'core dimension',d,'F2 core rank',len(core),'GF4',len(ext),'dense bits',len(Td),'GF4 witness bits',len(pack4(v4)),'variable diagonal slots',u,'literal residuals checked',checks)
    # Pure Kronecker power B of D2⊕S with no external diagonal padding.
    B=block(diag(2),M)
    B4=diagwords(4,range(2))+tuple(embed(z,4,(2,3))for z in W4)
    for r in range(1,4):
        n=4**r;T=tensor_power(B,4,r);d=2**r;pos,core=blocks_power(r)
        assert len(pos)==d and len(core)==3*(n-d)//2
        m=rank_word_power(B4,4,r,mul4)
        assert len(m)==n and cp(T,n,m,mul4)
        assert cp(T,n,diagwords(n,pos)+core,int.__and__)
        k=len(core)+d//2
        v=m+((0,)*(3*n),)*(k-n)
        assert cp(T,n,v,mul4)
        u,checks=restrict_eq(T,n,k,tuple(pos),core,r<=2)
        cpc+=checks;maxbits=max(maxbits,len(pack4(v)))
        print('pure power r',r,'side',n,'F2 rank',d+len(core),'GF4 rank',n,'threshold',k,'gap',d//2,'dense bits',len(T),'paid GF4 word',len(pack4(v)),'variable diagonal slots',u,'literal residuals checked',checks)
    print('exact CRT basis multiplications',prodchecks,'literal rank/Boolean specializations',cpc,'max paid GF4 bits',maxbits)

if __name__=='__main__':main()
