"""Actual self-identifying arbitrary core and short-selector fallback,
plus compressed fixed-prime-support residual on same raw SAT wrapper."""
from pathlib import Path
from itertools import product
base=Path(__file__).resolve().parents[2]
old=(base/'C3081_C3088/A3086/controls.py').read_text()
exec(compile(old[:old.index('def descriptor(')],'core3086','exec'),globals())
exec(compile(old[old.index('def code('):old.index('cores=')],'packet3086','exec'),globals())
P=(2,3,5)
def descriptor(m,z):
    M=m+2
    U=1+(sum(z.trace)+z.q)%M**2
    V=1+(sum(z.clock)+len(z.assignment)+z.n)%M**2
    a=(sum(z.trace)%2**M,2**(M-1)+z.q%2**(M-2),sum(z.clock)%2**M)
    b=(len(z.trace)%2**M,z.q%2**(M-2),sum(z.assignment)%2**M)
    return 2+(z.q%2),U,V,a,b
def header(C):return [1]*len(C)+[0]+list(C)
def normalized_mod(D,p,w):
    _,U,V,a,b=D
    ta=vp(U,p)+a[P.index(p)];tb=vp(V,p)+b[P.index(p)]
    c=min(ta,tb);mod=p**w
    def term(u,k,e):
        r=vp(u,p);rprime=r+k[P.index(p)]-c
        out=(u//p**r)*pow(p,rprime,mod)%mod
        for l,n in zip(P,k):
            if l!=p:out=out*pow(l,n,mod)%mod
        return out
    return (u:=term(U,a,ta))-term(V,b,tb) # signed residue representative
def block(m,D,C):
    p,U,V,a,b=D;M=m+2;t=m+1
    q=t*(m-1)**2;loss=max(1,t//2);w=q+loss;k=(p-1).bit_length()
    # Full raw core key prefix, length self-delimited, then descriptor.
    tag=header(C)+[p==3]+bits(U,(M*M).bit_length())+bits(V,(M*M).bit_length())
    tag += [s for e in a+b for s in bits(e,M)]
    clauses=[[(i,bool(v))] for i,v in enumerate(tag)];nv=len(tag)
    def alloc(n):
        nonlocal nv
        r=list(range(nv,nv+n));nv+=n;return r
    xx=[alloc(k) for _ in range(w)];yy=[alloc(k) for _ in range(w)];cc=alloc(w+1)
    clauses.append([(cc[0],False)])
    for i in range(w):
        if i<q:clauses.extend([[(v,False)] for v in yy[i]])
        fields=xx[i]+yy[i]+[cc[i],cc[i+1]]
        for x,y,ci,co in product(range(2**k),range(2**k),range(2),range(2)):
            if not(x<p and y<p and x+y+ci==p*co):
                clauses.append([(v,not bool(z)) for v,z in zip(fields,bits(x,k)+bits(y,k)+[ci,co])])
    def assign(x,y):
        aa,bb=digits(x,p,w),digits(y,p,w);O=tag+[0]*(nv-len(tag));carry=0
        for i,(x,y) in enumerate(zip(aa,bb)):
            for v,z in zip(xx[i],bits(x,k)):O[v]=z
            for v,z in zip(yy[i],bits(y,k)):O[v]=z
            O[cc[i]]=carry;carry=(x+y+carry)//p
        O[cc[-1]]=carry
        return O
    Y=normalized_mod(D,p,w);mod=p**w
    full=U*__import__('math').prod(l**e for l,e in zip(P,a))-V*__import__('math').prod(l**e for l,e in zip(P,b))
    if full:
        c=min(vp(U,p)+a[P.index(p)],vp(V,p)+b[P.index(p)])
        assert Y%mod==(full//p**c)%mod
    X=pow(Y,t,mod);E=(-X)%mod
    B=N.encode_formula(clauses)
    return B,assign(0,0),assign(X,E),E%p**q==0
def core(m,force):
    # arbitrary legal core: force last bit, evaluator never sets it.
    # force=False gives true menu hits; force=True remains SAT, no menu hits.
    k=(m+2).bit_length();n=k+2
    clauses=[[(n-1,force)],[(0,True),(1,False)]]
    return N.encode_formula(clauses),n
def selector(m,i,n):return bits(i,(m+2).bit_length())+[0]*(n-(m+2).bit_length())
def fallback(m,B,G,i,n):return G+selector(m,i,n)
first=N.encode_formula([[(0,True)]])
menu_checks=val=qs=cross=0;good_lengths=set();no_menu_lengths=set();maxraw=0;ds=set()
for m in range(1,3):
    for q,sgn in ((1,True),(2,False),(3,True)):
        E=code(q,sgn);p=N.parse(E,5);z=packet(E,p,first,m,[1],sgn)
        assert Q.check_q(E,Q.mark(first),Q.mark([1]*m),Q.mark([0]),z,p);qs+=1
        D=descriptor(m,z);ds.add(D)
        forced=q!=1
        C,n=core(m,forced);B,G,W,ok=block(m,D,C);F=graft(B,C);maxraw=max(maxraw,len(F))
        # all candidates from short selector, no actual history enumeration
        bank=[fallback(m,B,G,i,n) for i in range(2**(m+2).bit_length())]
        flags=[N.raw_verify(F,a) for a in bank];menu_checks+=len(flags)
        assert any(flags)==(not forced)
        (good_lengths if any(flags) else no_menu_lengths).add((m,q))
        coreWitness=[1]*n;coreWitness[-1]=int(forced)
        assert N.raw_verify(F,G+coreWitness);val+=1
        assert N.raw_verify(F,W+coreWitness)==ok;val+=1
        # Actual full-history switch; if fallback, chosen selector depends on trace.
        if sgn:
            i=(sum(z.trace)+sum(z.clock)+len(z.assignment))%len(bank)
            submitted=fallback(m,B,G,i,n)
        else:submitted=W+coreWitness
        hit=N.raw_verify(F,submitted);val+=1
        if sgn:assert submitted in bank
        z2=packet(E,p,F,m,G+coreWitness,sgn)
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*m),Q.mark(submitted),z2,p)==(sgn or not hit);qs+=1
        # Same descriptor, distinct equal-length key and distinct longer key;
        # even genuine zero-residue core witness fails literal header.
        for C2 in (core(m,not forced)[0],N.encode_formula(decode(C)+[[(0,True),(0,False)]])):
            B2,G2,W2,ok2=block(m,D,C2);F2=graft(B2,C2)
            assert not N.raw_verify(F2,G+coreWitness);cross+=1
            assert not N.raw_verify(F,G2+coreWitness);cross+=1
print('actual selector evaluations',menu_checks,'native Q',qs,'raw Val controls',val,
      'cross-key rejects',cross,'adaptive descriptors',len(ds),'max raw bits',maxraw,
      'menu hits',sorted(good_lengths),'SAT/no menu',sorted(no_menu_lengths))
# Huge semantic powers, no astronomical expansion.
m=4096;D=(2,3,5,(2**4096+7,2**4095,8),(2**4096,9,12))
r=normalized_mod(D,2,256)%2**256
assert 0<=r<2**256
print('binary descriptor bits',max(x.bit_length() for x in D[3]+D[4]),'exact modular precision',256)
