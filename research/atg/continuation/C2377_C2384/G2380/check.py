from pathlib import Path
import sys,itertools
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
P=Q.P
def oldrows(b,t,d):
    v=[1]
    for _ in range(d):v.append(min(t,b*v[-1]))
    return v
def hot(v,t):return [int(i==x) for x in v for i in range(t+1)]
def pack(v,t):return Q.mark(hot(v,t))
def valid(b,t,v):return len(v)>1 and v[0]==1 and v[-1]==t and all(y==min(t,b*x) for x,y in zip(v,v[1:]))
def inflate(b,t,v,c,z):
    d=len(v)-1;s=v.index(t);p=1 if s==0 else b*v[s-1]
    L=s+1;base=b*p;a=v[:s]+[p]
    assert t<=p<=b*t and base>=b*t
    out=[]
    for i in range(c*(d+1)+1):
        k,r=divmod(i,L)
        out.append(min(z,base**k*a[r]) if k<c else z)
    assert valid(b,z,out)
    return out
def binary(v,w):return [int((x>>i)&1) for x in v for i in range(w)]
def decode(bits,w,B):
    assert len(bits)%w==0
    vals=[]
    for j in range(0,len(bits),w):
        val=sum(bits[j+i]<<i for i in range(w))
        if val>B:return None
        vals.append(val)
    return vals
cases=rec=sample=bits=0
for b,t,d in itertools.product(range(2,9),range(1,20),range(1,8)):
    v=oldrows(b,t,d)
    if not valid(b,t,v):continue
    w=t.bit_length();assert decode(binary(v,w),w,t)==v
    assert list(Q.unmark(pack(v,t)))==hot(v,t)
    assert len(pack(v,t))==(d+1)*(t+1)+1
    assert P.check_clock(b-2,t,d,pack(v,t))
    assert pack(v,t)==P.pack_clock(b-2,t,d)
    rec+=1
    for c in range(1,4):
        for z in {1,t,max(1,(b*t)**c),min((b*t)**c,t+3),b*t}:
            if z>(b*t)**c:continue
            u=inflate(b,t,v,c,z);cases+=1
            if z<=128:
                w=z.bit_length();assert decode(binary(u,w),w,z)==u
                assert list(Q.unmark(pack(u,z)))==hot(u,z);bits+=len(pack(u,z))
                assert P.check_clock(b-2,z,len(u)-1,pack(u,z))
            for h in (1,2,3):
                uu=inflate(b,t,v,c*h,z)
                assert valid(b**h,z,uu[::h]);sample+=1
                if z<=128:assert P.check_clock((b**h)-2,z,len(uu[::h])-1,pack(uu[::h],z))
for w in range(1,15):
    assert decode(binary([2**w-1],w),w,2**w-2) is None
print('rectangular binary/onehot initial certificates',rec,'inflated certificates',cases,'subsampling',sample,'actual marked clock bits',bits)
# Real complete historical packet on signed unit input; retain exact existing
# chronology and assignment, replace only capped clock and global degree.
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
import portfolio as Port
from dataclasses import replace
F=Port.enc((((0,1),),))
E,ep,u=Port.compile_portfolio(((1,),))
z,w,_=Port.run_portfolio(E,ep,u,((1,),),F)
cert=Q.decode(E,F,u,z,ep);assert cert is not None
b=cert.n+2;t=cert.t;v=oldrows(b,t,cert.d)
assert pack(v,t)==cert.clock
new=inflate(b,t,v,2,t);dnew=len(new)-1
cert2=replace(cert,d=dnew,clock=pack(new,t))
unew=Q.mark((1,)*dnew);znew=Q.packet(cert2)
assert Q.qcheck(E,unew,F,Q.mark((1,)),znew,ep)
assert cert.trace==cert2.trace and cert.assignment==cert2.assignment
print('actual unchanged full Q chronology old/new packet bits',len(z),len(znew),'degree',cert.d,dnew)
