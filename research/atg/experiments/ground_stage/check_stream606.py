#!/usr/bin/env python3
"""R606 finite controls: exact formed elementary declarations + packed native reference.
The large formed Wshort library is syntactically checked; full nested guard/proof
execution on arbitrary input remains a mathematical obligation, not standard tests.
"""
import json,sys
from pathlib import Path
from functools import lru_cache
HERE=Path(__file__).resolve().parent
from formation604 import formation
sys.path.insert(0,str(HERE.parents[1]/'baseline'/'Track_A'))
from checks import table,parse,V,W,cnf,pair,run,read_table
LIB=json.loads((HERE/'stream606_library.json').read_text());BASIS=formation(LIB)
DEFS={d['name']:d for d in LIB['symbols']}
@lru_cache(None)
def ev(name,*args):
    if name=='0':return 0
    if name=='S':return args[0]+1
    if name=='add':return args[0]+args[1]
    if name=='mul':return args[0]*args[1]
    if name=='msp':return args[0]>>args[1]
    if name=='len':return args[0].bit_length()
    if name=='smash':return 1<<(args[0].bit_length()*args[1].bit_length())
    d=DEFS[name]
    def expr(t,env):
        if 'var' in t:return env[t['var']]
        if 'const' in t:return ev(t['const'])
        return ev(t['fun'],*(expr(a,env) for a in t['args']))
    if d['kind']=='term':return expr(d['body'],dict(zip(d['params'],args)))
    *xs,y=args;z=ev(d['g'],*xs);assert z<=ev(d['bound'],*xs,0)
    parent=0
    for bit in (int(v) for v in bin(y)[2:] if y):
        n=parent*2+bit;z=ev(d['h1' if bit else 'h0'],*xs,parent,z);assert z<=ev(d['bound'],*xs,n);parent=n
    return z

def mark(w):return (1<<len(w))+sum(int(v)<<i for i,v in enumerate(w))
def unmark(x):return None if x==0 else ''.join(str(x>>i&1) for i in range(x.bit_length()-1))
def prefix(x):
    j=0;r=max(0,x.bit_length()-1)
    while j<r and x>>j&1:j+=1
    return j
def low(x,k):return x&((1<<k)-1)
def sl(x,o,k):return low(x>>o,k)
def be(x,o,k):return int(''.join(str(x>>j&1) for j in range(o,o+k)) or '0',2)
def cnfcheck(raw,n,ans,al):
    ph=sg=idx=mx=cl=cons=0;co=ok=1
    while cons+2<n:
        t=be(raw,cons,3);cons+=3
        if ph==0 and t==0:ph=1;cl=0
        elif ph==1 and t==1:ph=0;co&=cl
        elif ph==1 and t in (2,3):ph=2;sg=int(t==2);idx=0
        elif ph==2 and t==4:ph=3;idx=1
        elif ph==3 and t==4:idx+=1
        elif ph==3 and t==5:ph=1;mx=max(mx,idx);cl|=int(idx<=al and (ans>>(idx-1)&1)==sg);idx=0
        else:ok=0
    return bool(ok and co and ph==0 and mx==al and cons==n)
def packed(e,y):
    A=(e+y+255).bit_length();b=2*A+4;C=(y.bit_length()+2)**2;Lsnap=5*b+5*C+4
    assert Lsnap<=(A*A+1)**2 and Lsnap<=16*(A*A+1)
    n=prefix(y);r=max(0,y.bit_length()-1);pair_ok=y>0 and n<r and 2*n+1<=r
    n=n if pair_ok else 0;T0=(n+2)**2;assert T0<=A*A and T0<=C
    F=sl(y,n+1,n);al=max(0,r-(2*n+1));aa=sl(y,2*n+1,al);good=pair_ok and cnfcheck(F,n,aa,al)
    raw=unmark(e);qe=prefix(e);q=qe if qe>0 and qe<max(0,e.bit_length()-1) else 1;w=(q+1).bit_length()
    valid=e>0 and qe>0 and qe<e.bit_length()-1 and e.bit_length()-1==q+1+36*q*(w+12)
    def rowoff(j):return q+1+j*(w+12)
    def dest(j):return be(e,rowoff(j),w)
    def act(j,k):return be(e,rowoff(j)+w+2*k,2)
    if valid:valid=all(dest(j)<=q+1 and all(act(j,k)<=2 for k in range(6)) for j in range(36*q))
    assert valid==bool(raw is not None and read_table(raw))
    def write(s,o,k,v):return low(s,o)+(low(v,k)<<o)+((s>>(o+k))<<(o+k))
    AO=lambda j:5*b+2*j;BO=lambda j:AO(C+1)+2*j;OO=lambda j:BO(C+1)+j
    s=0 if valid else q+1;first_halt=0 if not valid else None
    for t in range(T0):
        st,i,j,k,ell=[sl(s,d*b,b) for d in range(5)]
        assert s.bit_length()<=Lsnap
        if st>=q:continue
        assert i<=n+1 and max(j,k,ell)<=t and t<C
        scan=0 if i==0 else 3 if i==n+1 else 1+(F>>(i-1)&1)
        a,bb=sl(s,AO(j),2),sl(s,BO(k),2);x=((st*4+scan)*3+a)*3+bb
        ar=[act(x,k0) for k0 in range(6)]
        assert a<3 and bb<3 and all(z<3 for z in ar)
        s=write(s,AO(j),2,ar[0]);s=write(s,BO(k),2,ar[1]);
        if ar[5]:s=write(s,OO(ell),1,ar[5]-1)
        vals=(dest(x),min(n+1,max(0,i+ar[2]-1)),max(0,j+ar[3]-1),max(0,k+ar[4]-1),ell+int(ar[5]!=0))
        for d,v in enumerate(vals):s=write(s,d*b,b,v)
        if vals[0]>=q and first_halt is None:first_halt=t+1
    st,i,j,k,ell=[sl(s,d*b,b) for d in range(5)];out=sl(s,OO(0),ell);assert sl(s,OO(ell),C-ell)==0
    succ=valid and st==q and cnfcheck(F,n,out,ell)
    return good and not succ,st==q and valid,''.join(str(out>>j&1) for j in range(ell)),first_halt if first_halt is not None else T0

def main():
    for x in range(20):
        assert ev('Not606',x)==(x==0) and ev('Pred606',x)==max(0,x-1)
        for y in range(12):assert ev('LE606',x,y)==(x<=y) and ev('Eq606',x,y)==(x==y)
    for n in range(8):
        assert ev('PowRec606',n,256,256)==2**n
        assert ev('LowRec606',173,n,256,256,256)==low(173,n)
    for v in range(1,32):assert ev('Prefix606',v)==prefix(v)
    # Existing baseline one-row emit controls, 4/5 terminal chains, and true work-origin walk.
    def chain(q,act=0):return table(q,lambda s,i,a,b:(s+1,a,b,1,1,1,act))
    def walk(s,i,a,b):
        if s==0:return 1,0,0,2,2,0,0
        if s==1:return 2,1,2,2,1,1,0
        return (3 if (i,a,b)==(1,1,2) else 4),0,0,1,1,1,2
    E=[chain(1,1),chain(1,2),chain(4),chain(5),table(3,walk),'','0','1110']
    Fs=[('',''),(cnf([[1]]),'1'),(cnf([[-1]]),'0'),(cnf([[1]]),'0'),(cnf([[]]),'')]
    count=0
    for e in E:
        for F,a in Fs:
            y=pair(F,a);ans,ok,out,t=packed(mark(e),mark(y))
            assert ans==W(e,y)
            if read_table(e):assert (ok,out,t)==run(e,F)
            count+=1
    for e in E:
        for y in [0,mark('1110'),mark('111')]:assert not packed(mark(e),y)[0]
    print('R606 exact elementary formed recursion checks; packed reference matched',count,'baseline actual native W/run cases plus 24 malformed pairs; large formed guards/proof equivalence not machine checked')
if __name__=='__main__':main()
