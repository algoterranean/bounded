"""Symbolic affine work-chart compilation against actual native feature traces."""
import feature536 as f
from collections import defaultdict
from itertools import product
from functools import lru_cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
L,R,N=f.L,f.R,f.N;W=4
# True original source writes each tag's value one time at a fresh A cell,
# then walks left over those old values at the right wall. All rows preserve
# read trits except explicit tag writes. B remains genuine blank at origin.
def rule(s,i,a,b):
    z,aa,bb,di,dj,dk,x=f.row(s,i,a,b);st=f.states[s]
    if st[0]=='scan' and st[1]+1 in f.positions and i in (1,2):
        aa=1+(2-i);dj=2
    if i==3:dj=0
    return z,aa,bb,di,dj,dk,x
e=table(f.q,rule);q,rows=read_table(e)
def region(i):
    if 0<=i<=len(f.A):return ('raw',i)
    if i<=L:return ('known-left',)
    if i<=L+len(f.B):return ('raw',i)
    if i<=L+R:return ('known-right',)
    return ('tail',)
def blank():return sum(1<<(3*i) for i in range(2*W))
def field(vec,p):return (vec>>(3*p))&7
def trit(vec,p):return field(vec,p).bit_length()-1
def write(vec,p,val):return (vec&~(7<<(3*p)))|(1<<(3*p+val))
def step(conf,scan):
    s,i,j,k,X=conf;assert j<W and k<W
    d,a,b,di,dj,dk,x=rows[((s*4+scan)*3+trit(X,j))*3+trit(X,W+k)]
    return (d,min(N+1,max(0,i+di-1)),max(0,j+dj-1),max(0,k+dk-1),write(write(X,j,a),W+k,b)),('' if not x else str(x-1))
def basis(vs):
    B={}
    for x in vs:
        while x:
            k=x.bit_length()-1
            if k in B:x^=B[k]
            else:B[k]=x;break
    return tuple(B[k] for k in sorted(B,reverse=True))
def span(B,x):
    for v in B:
        if x.bit_length()==v.bit_length():x^=v
    return x==0
def hull(vs):
    a=next(iter(vs));return a,basis(x^a for x in vs)
def includes(A,Z):
    a,B=A;b,C=Z
    return span(B,a^b) and all(span(B,v) for v in C)
def member(A,x):return span(A[1],A[0]^x)
def project(x,j,k):return field(x,j)|(field(x,W+k)<<3)
@lru_cache(None)
def interpolate(data):
    # Return six affine coefficient masks over [six inputs, constant].
    opts=[]
    for z in range(6):
        mask=next((p for p in range(128) if all((((p&(u|64)).bit_count()&1)==((v>>z)&1)) for u,v in data)),None)
        if mask is None:return None
        opts.append(mask)
    return tuple(opts)
def evaluate(M,u):return sum(((mask&(u|64)).bit_count()&1)<<j for j,mask in enumerate(M))
def affine_row(A,s,scan,j,k,rs=rows):
    a,B=A
    U=(project(a,j,k),basis(project(b,j,k) for b in B))
    common=set();data=[]
    for p,r in product(range(3),repeat=2):
        u=(1<<p)|(1<<(3+r))
        if not member(U,u):continue
        d,x,y,di,dj,dk,emit=rs[((s*4+scan)*3+p)*3+r]
        common.add((d,di,dj,dk,emit));data.append((u,(1<<x)|(1<<(3+y))))
    if len(common)!=1:return 'control',None,None,False
    M=interpolate(tuple(data))
    if M is None:return 'write',None,None,False
    def apply(x):
        z=evaluate(M,project(x,j,k))
        return (x&~((7<<(3*j))|(7<<(3*(W+k)))))|((z&7)<<(3*j))|((z>>3)<<(3*(W+k)))
    d=apply(a);new=d,basis(apply(a^b)^d for b in B)
    return 'ok',next(iter(common)),new,len(set(v for _,v in data))>1
def native(G):
    raw=[0]+[int(b)+1 for b in G]+[3];X=(0,0,0,0,blank())
    full=[X];events=[];t=0;start=0;st=X;out='';S=''
    while t<(N+2)**2:
        X,emit=step(X,raw[X[1]]);t+=1;full.append(X);out+=emit;S+=emit
        if X[0]>=q or region(X[1])!=region(st[1]):
            events.append((start,t,st,X,S));start=t;st=X;S=''
        if X[0]>=q:break
    assert X[0]==q and V(G,out)
    return out,events,full
cases=[];points=defaultdict(set)
for x in product((0,1),repeat=f.h):
    left=f.A+cnf([[f.a[i] if x[i] else -f.a[i]] for i in (0,2)])
    right=f.B+cnf([[f.a[1] if x[1] else -f.a[1]]])
    for shared in (False,True):
        rr=right+''.join(f.gate(j,shared) for j in range(f.J))
        G=left+f.pad(L-len(left))+rr+f.pad(R-len(rr))+f.pad(N-L-R)
        out,events,full=native(G);cases.append((G,x,out,events,full))
        for j,ev in enumerate(events):points[j].add(ev[2][-1])
        assert out=='01'+f.beta(x)
atlas={j:hull(vs) for j,vs in points.items()};assert max(len(Z[1]) for Z in atlas.values())==3
def certify(case,atlas):
    G,x,out,events,full=case;raw=[0]+[int(b)+1 for b in G]+[3]
    ell=0;capture='';variable_rows=0
    for j,(st,en,conf,X,S) in enumerate(events):
        if not member(atlas[j],conf[-1]):return 'outside',j,variable_rows
        A=atlas[j];s,i,p,r,tape=conf;actual=''
        reg=region(i);known={i:raw[i]} if reg[0]=='raw' else {u:b for u,b in enumerate(raw) if region(u)==reg}
        for t in range(st,en):
            assert i in known and member(A,full[t][-1])
            ok,control,B,var=affine_row(A,s,known[i],p,r)
            if ok!='ok':return ok,j,variable_rows
            d,di,dj,dk,emit=control
            assert (s,i,p,r)==full[t][:4]
            s,i,p,r=d,min(N+1,max(0,i+di-1)),max(0,p+dj-1),max(0,r+dk-1)
            assert (s,i,p,r)==full[t+1][:4] and member(B,full[t+1][-1])
            if emit:actual+=str(emit-1)
            A=B;variable_rows+=var
        if s<q and not includes(atlas[j+1],A):return 'inclusion',j,variable_rows
        assert actual==S
        ell,copy=f.compile_compare(S,ell,f.m,f.beta(x));capture+=copy
    assert s==q and ell==f.m+f.v and capture+f.beta(x)==out and V(f.F,capture)
    return 'success',len(events),variable_rows
total=0;vary=0
for case in cases:
    ok,count,var=certify(case,atlas);assert ok=='success',(ok,count,var)
    total+=len(case[-1])-1;vary+=var
assert vary>0
# Remove a genuine distinct vector in one actual ordinal chart (a real
# membership escape, independently of whether a prior inclusion also fails).
j=next(j for j,Z in atlas.items() if len(Z[1])==3)
actual=cases[0][3][j][2][-1]
badpoint=next(v for v in points[j] if v!=actual)
bad=(badpoint,())
assert not member(bad,actual)
# Two genuine native row counter-controls, not selected source successes:
# control differs with A trit, or constant control and AND-trit write.
def different(s,i,a,b):return 1,a,b,1,1,1,a%2
def nonlinear(s,i,a,b):return 1,int(a==b==1),b,1,1,1,0
_,diffrows=read_table(table(1,different));_,nonrows=read_table(table(1,nonlinear))
base=blank();prodchart=hull({write(write(base,0,a),W,b) for a,b in product((0,1),repeat=2)})
assert affine_row(prodchart,0,0,0,0,diffrows)[0]=='control'
assert affine_row(prodchart,0,0,0,0,nonrows)[0]=='write'
data=[]
for a,b in product((0,1),repeat=2):
    d,x,y,di,dj,dk,emit=nonrows[((0*4+0)*3+a)*3+b]
    data.append(((1<<a)|(1<<(3+b))|64,(1<<x)|(1<<(3+y))))
from functools import reduce
from operator import xor
assert reduce(xor,(u for u,v in data))==0 and reduce(xor,(v for u,v in data))!=0
print('symbolic affine atlas:',len(cases),'actual feature histories',total,'old rows, max rank 3,',vary,'variable-write rows certified without point enumeration; outside/control/nonaffine dependence checked')
