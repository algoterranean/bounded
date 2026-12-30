from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import Q,N,P,enc,compile_portfolio,run_portfolio

# DAG node = literal segment, run symbol, concatenation or power; exponents binary.
def lit(xs):return ('lit',tuple(xs))
def run(b,n):assert n>=0;return ('run',b,n)
def cat(*xs):return ('cat',xs)
def power(x,n):assert n>=0;return ('pow',x,n)
def one(n,i):assert 0<=i<n;return cat(run(0,i),lit((1,)),run(0,n-i-1))
def sparse(c,T):
    xs=[];pos=0
    for i,b in sorted(c):
        assert pos<=i<=T and b in (1,2)
        xs.extend((run(0,2*(i-pos)),lit(N.bits(b,2))));pos=i+1
    xs.append(run(0,2*(T+1-pos)));return cat(*xs)
def row(q,n,T,r):
    t,s,h,H,C=r
    return cat(run(0,q+2),one(n+2,h),one(T+1,H[0]),run(0,4*(T+1)),
               sparse(C[0],T),run(0,8*(T+1)))
def grammar(q,n,d,T,rows):
    assert rows and rows[-1][0]==len(rows)-1<=T
    b=N.width(q);stride=q+2+n+2+15*(T+1)
    LT=(q+2)*b+(T+1)*stride+1;LC=(d+1)*(T+1)+1
    R=cat(*(row(q,n,T,x) for x in rows),power(row(q,n,T,rows[-1]),T+1-len(rows)))
    trace=cat(lit(tuple(x for a in range(q+2) for x in N.bits(a,b))),R,lit((1,)))
    v=1;cl=[]
    for k in range(d+1):
        cl.append(one(T+1,v));v=min(T,(n+2)*v)
    clock=cat(*cl,lit((1,)))
    def frame(x,l):return cat(run(1,l),lit((0,)),x)
    ts=tuple(Q.intbits(T))
    return cat(frame(lit(ts),len(ts)),frame(lit((0,)),1),frame(trace,LT),
               frame(clock,LC),frame(lit((1,)),1),lit((1,)))
def size(x):
    t=x[0]
    if t=='lit':return len(x[1])
    if t=='run':return x[2]
    if t=='pow':return size(x[1])*x[2]
    return sum(map(size,x[1]))
def expand(x):
    t=x[0]
    if t=='lit':return bytearray(x[1])
    if t=='run':return bytearray([x[1]])*x[2]
    if t=='pow':return expand(x[1])*x[2]
    return bytearray().join(expand(z) for z in x[1])
def masked(z,E,u,F):
    c=Q.decode(E,F,u,z);assert c and not c.yes
    q,T,n=c.q,c.t,c.n;out=bytearray(c.trace)
    header=(q+2)*N.width(q);stride=q+2+n+2+15*(T+1)
    for i in range(T+1):
        pos=header+i*stride
        out[pos:pos+q+2]=bytearray(q+2)
        p=pos+q+2+n+2+(T+1)
        out[p:p+4*(T+1)]=bytearray(4*(T+1))
        p=pos+q+2+n+2+5*(T+1)+2*(T+1)
        out[p:p+8*(T+1)]=bytearray(8*(T+1))
    r=(Q.intbits(T),bytearray([0]),out,c.clock,c.assignment)
    out=bytearray()
    for w in r:out.extend(Q.frame(w))
    return Q.mark(out)

I=(1,0,0,1); A=((1,1,0,1),(1,0,1,1))
def mul(x,y,m):
    a,b,c,d=x;e,f,g,h=y
    return ((a*e+b*g)%m,(a*f+b*h)%m,(c*e+d*g)%m,(c*f+d*h)%m)
def prodword(xs,m):
    a=I
    for b in xs:a=mul(a,A[b],m)
    return a
def evalgram(x,m):
    count=0
    def mm(a,b):
        nonlocal count
        count+=1;return mul(a,b,m)
    def pw(x,n):
        a=I
        while n:
            if n&1:a=mm(a,x)
            n//=2
            if n:x=mm(x,x)
        return a
    def go(x):
        t=x[0]
        if t=='lit':
            a=I
            for b in x[1]:a=mm(a,A[b])
            return a
        if t=='run':return pw(A[x[1]],x[2])
        if t=='pow':return pw(go(x[1]),x[2])
        a=I
        for z in x[1]:a=mm(a,go(z))
        return a
    v=go(x);return v,count

# Actual native constant public projection after marker index1; independent
# private binary counter on tape j=1 or2. Never reads actual input.
def compile_counter(m,j):
    assert m>0 and j in (1,2)
    q=m+5;back=m+3;inc=m+4;rows=[]
    for s in range(q):
      for a in range(4):
       for w in product(range(3),repeat=5):
        wr=list(w);mv=[1]*5;im=1
        if s==0:dst=1;wr[0]=2;im=2
        elif s==1:dst=2;mv[j]=2
        elif 2<=s<=m+1:dst=s+1;wr[j]=1;mv[j]=2
        elif s==m+2:dst=back;mv[j]=0
        elif s==back:
            if w[j]:dst=back;mv[j]=0
            else:dst=inc;mv[j]=2
        else:
            if w[j]==1:dst=back;wr[j]=2;mv[j]=0
            elif w[j]==2:dst=inc;wr[j]=1;mv[j]=2
            else:dst=q+1
        rows.append(N.Row(dst,tuple(wr)+(im,)+tuple(mv)))
    rows=tuple(rows);E=N.serialize(rows,q,5);ep=N.parse(E,5)
    assert ep==(q,rows)
    return E,ep,Q.mark((1,)*(4*m+4))
def run_native(E,ep,u,F):
    q,rs=ep;raw=Q.unmark(F)
    M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    hist=[P.snap(M)]
    while M.s<q:M.step();hist.append(P.snap(M))
    assert M.s==q+1
    z=Q.packet(P.build(E,raw,hist,len(Q.unmark(u)),None))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    return hist,z
F=enc((((0,0),(0,1)),));n=len(Q.unmark(F))
records=bits=checks=ops=expanded=0
for m in (1,2,3,4):
    ws=[];obs=[];actual_witness=None
    for j in (1,2):
        E,ep,u=compile_counter(m,j);hist,z=run_native(E,ep,u,F)
        T=len(hist)-1;d=len(Q.unmark(u));q=ep[0]
        assert T==4*2**m+m+1
        g=grammar(q,n,d,T,hist[:2]);proj=masked(z,E,u,F)
        assert size(g)==len(proj)==len(z) and expand(g)==proj
        ws.append((z,proj))
        for mod in (4,8,9):
            assert mul(A[0],A[1],mod)!=mul(A[1],A[0],mod)
            v,c=evalgram(g,mod);assert v==prodword(proj,mod)
            obs.append(v);checks+=1;ops+=c;expanded+=len(proj)
        # Actual late W has observed full public projection; forecast computed same
        # witness without reading later private rows; tautology accepts either bit.
        actual_witness=Q.mark((obs[-1][0]%2,))
        assert Q.val(F,actual_witness) and not Q.qcheck(E,u,F,actual_witness,z,ep)
        records+=1;bits+=len(z)
    assert ws[0][0]!=ws[1][0] and ws[0][1]==ws[1][1] and obs[:3]==obs[3:]
print('actual NO projected histories',records,'Q bits',bits,'noncommutative evaluations',checks,'grammar multiplies',ops,'direct word bits',expanded,flush=True)
# Separately compiled earlier YES calibration, not general self-reconstructor.
w=tuple(Q.unmark(actual_witness));E,ep,u=compile_portfolio([w])
z,w2,t=run_portfolio(E,ep,u,[w],F)
assert w2==w and Q.qcheck(E,u,F,bytearray(),z,ep) and Q.qcheck(E,u,F,actual_witness,z,ep)
print('actual repair YES Q bits',len(z),flush=True)
# Synthetic large length resource calibration, no physical claim; no expansion.
q,n,d=12,30,50;T=2**50;rows=[(0,0,0,(0,)*5,((),)*5),(1,1,1,(0,)*5,(((0,2),),(),(),(),()))]
g=grammar(q,n,d,T,rows);v,c=evalgram(g,2**5)
assert size(g)>2**100 and c<30000
print('synthetic huge projection length log2 floor',size(g).bit_length()-1,'matrix multiplies',c,'mod32 result',v,flush=True)
