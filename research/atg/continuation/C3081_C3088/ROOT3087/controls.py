"""Native Val compiler for binary-exponent fixed-prime normalized monomials."""
from pathlib import Path
from itertools import product
base=Path(__file__).resolve().parents[2]
prev=(base/'C3073_C3080/ROOT3079/controls.py').read_text()
exec(compile(prev.split('def desc(')[0],'guarded_modular_adder','exec'),globals())
exec(compile(prev.split('def make_code(')[1].split('first=N.encode_formula')[0].join(('def make_code(','')),'native_packets','exec'),globals())
PRIMES=(2,3,5)

def descriptor(m,z):
    M=m+2;weight=sum((i+1)*b for i,b in enumerate(z.trace));a=sum(z.trace);c=sum(z.clock)
    U=1+(weight+z.q)%(M*M);V=1+(len(z.trace)+len(z.clock)+c+int(z.yes))%(M*M)
    D=1<<(M-2);H=1<<M
    ev=(D+weight%D,2*D+(a+z.q)%D,(a+weight)%H)
    fv=(D+(c+z.t+z.q)%D,(c+len(z.trace))%D,(c+len(z.clock)+z.q)%H)
    assert all(0<=v<H for v in ev+fv)
    if m>=3:assert ev[1]-fv[1]> 2*M.bit_length() or 3**(ev[1]-fv[1])>M*M
    return U,V,ev,fv

def content(U,V,ev,fv):return min(val2(U)+ev[0],val2(V)+fv[0])

def normalized_mod(U,V,ev,fv,Q):
    c=content(U,V,ev,fv);mod=1<<Q
    def term(W,es):
        v=val2(W);d=v+es[0]-c
        assert d>=0
        if d>=Q:return 0
        z=(W>>v)*pow(2,d,mod)%mod
        for p,e in zip(PRIMES[1:],es[1:]):z=z*pow(p,e,mod)%mod
        return z
    return (term(U,ev)-term(V,fv))%mod

def source(m,z):
    M=m+2;U,V,ev,fv=descriptor(m,z);t=m+1
    retained=t*(m-1)**2;loss=t//2;Qbits=retained+loss
    k=max(M,(M*M).bit_length());tag=[1]
    for v in (U,V,*ev,*fv):tag.extend((v>>i)&1 for i in range(k))
    F,assign=build(Qbits,loss,tag)
    y=normalized_mod(U,V,ev,fv,Qbits)
    x=pow(y,t,1<<Qbits);e=(-x)%(1<<Qbits)
    # Tiny fixtures only: fully expanded arithmetic is an independent oracle.
    def mono(es):
        a=1
        for p,s in zip(PRIMES,es):a*=p**s
        return a
    X=U*mono(ev)-V*mono(fv);c=content(U,V,ev,fv)
    assert X%(1<<c)==0 and (X//(1<<c))%(1<<Qbits)==y
    return F,assign(x,e),assign(0,0),(U,V,ev,fv,c,retained,loss,X//(1<<c),e)
first=N.encode_formula([[(0,True)]])
checks=qchecks=cross=0;hits=[];nonzero=[];maxraw=0;seen=[]
for m in range(1,5):
    rows=[]
    for q,sign in ((1,True),(2,False),(3,True)):
        E=make_code(q,sign);p=N.parse(E,5)
        z1=packet(E,p,first,m,[1],sign)
        assert Q.check_q(E,Q.mark(first),Q.mark([1]*m),Q.mark([0]),z1,p);qchecks+=1
        F,W,good,data=source(m,z1);U,V,ev,fv,c,R,L,Y,e=data
        maxraw=max(maxraw,len(F));ok=N.raw_verify(F,W);checks+=1
        assert ok==(Y==0 or (m+1)*val2(abs(Y))>=R)
        assert N.raw_verify(F,good);checks+=1
        bad=W[:];bad[-1]^=1;assert not N.raw_verify(F,bad);checks+=1
        if ok:
            hits.append((m,q))
            if e:nonzero.append((m,q))
        z2=packet(E,p,F,m,good,sign)
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*m),Q.mark(W),z2,p)==(sign or not ok);qchecks+=1
        rows.append((F,W,data,ok));seen.append((m,q,data[:5]))
    for i,j in product(range(len(rows)),repeat=2):
        F,W,data,ok=rows[i];other=rows[j]
        assert N.raw_verify(F,other[1])==(data[:4]==other[2][:4] and other[3]);cross+=1
        assert not N.raw_verify(first,other[1]);assert not N.raw_verify(F,[0]);cross+=2
print('native Q',qchecks,'Val',checks,'cross-tag/round',cross,'descriptor count',len({x[2][:4] for x in seen}),'max raw bits',maxraw,'hits',hits,'nonzero errors',nonzero)
print('actual adaptive vectors and removed 2-adic content',seen)
# A binary exponent with 4097 bits: exact normalization by shared p-content,
# no astronomically large integer or tensor ever constructed.  Independent
# modular calculation retains the p-free product and removes common p^c.
J=1<<4096;Qbits=4096
U,V=12,20;ev=(J+8,J+11,J+3);fv=(J+5,J+2,J+7)
c=content(U,V,ev,fv);assert c==J+7
Y=normalized_mod(U,V,ev,fv,Qbits);mod=1<<Qbits
expected=(3*pow(2,3,mod)*pow(3,J+11,mod)*pow(5,J+3,mod)-5*pow(3,J+2,mod)*pow(5,J+7,mod))%mod
assert Y==expected
print('compressed exact residue with exponent bit length',J.bit_length(),'removed-content bit length',c.bit_length(),'modulus bits',Qbits,'normalized residue bits',Y.bit_length())
