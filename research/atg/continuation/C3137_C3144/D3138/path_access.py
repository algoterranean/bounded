"""Protected actual router state/head run descriptor + exact source fields."""
import indexed_wide as I
from bisect import bisect_right
class Router:
    def __init__(self, pairs):
        # Each run [a,b) has state/head affine in local tick; singleton
        # fallback means no compressibility hypothesis is smuggled in.
        self.runs=[]; self.starts=[]; self.n=len(pairs)
        i=0
        while i<len(pairs):
            x,y=pairs[i]
            u,v=(pairs[i+1][0]-x,pairs[i+1][1]-y) if i+1<len(pairs) else (0,0)
            j=i+1
            while j<len(pairs) and pairs[j]==(x+u*(j-i),y+v*(j-i)):j+=1
            self.starts.append(i);self.runs.append((x,y,u,v));i=j
    def at(self,t):
        assert 0<=t<self.n
        i=bisect_right(self.starts,t)-1
        x,y,u,v=self.runs[i];s=t-self.starts[i]
        return x+u*s,y+v*s
    @property
    def elapsed(self):return self.n-1

class Raw(I.Wide):
    def __init__(self,m,body,claims,tables):
        super().__init__(m,body,claims);self.tables=tables
        assert len(tables)==claims.k
    def suffixbit(self,A,i):
        g=I.find_last(0,self.D.k-1,lambda g:self.suffix_raw(g)<=i)
        z=self.m+g;c=self.D.claim(g);p=i-self.suffix_raw(g)-len(A.P.H[c]);r=6*z+30
        if 0<=p<4*r:
            row,w=divmod(p,r);t,b=divmod(w,3)
            if t==6+z:
                # Actual supplied table, NOT representative admitted sign.
                return I.tok(3-self.tables[g][row],b)
        return super().suffixbit(A,i)
    def bit(self,A,j):
        assert 0<=j<=self.n()
        return 1 if j==self.n() else self.rawsym(A,j+1)-1

def tracebit(A,idx,handoff,q,bw,D,R,j):
    n=D.n();P=D.elapsed();T=P+R.elapsed;header=(q+2)*bw;rl=q+2+n+2+15*(T+1)
    assert 0<=j<=header+(T+1)*rl
    if j==header+(T+1)*rl:return 1
    if j<header+(P+1)*rl:
        return I.tracebit(A,idx,handoff,q,bw,D,T,j)
    t,col=divmod(j-header,rl);s,oh=R.at(t-P)
    if col<q+2:return int(col==s)
    col-=q+2
    if col<n+2:return int(col==n+1)
    col-=n+2
    if col<5*(T+1):
        i,a=divmod(col,T+1);return int(a==(oh,D.m+D.D.k+2,0,0,0)[i])
    col-=5*(T+1);i,p=divmod(col,2*(T+1));cell,b=divmod(p,2)
    v=1+D.keybit(cell-1) if i==0 and 1<=cell<=D.keyLen else 2 if i==1 and 1<=cell<=D.m+D.D.k+1 else 0
    return (v>>(1-b))&1

def clockbit(D,R,d,j):
    T=D.elapsed()+R.elapsed
    assert 0<=j<=(d+1)*(T+1)
    if j==(d+1)*(T+1):return 1
    i,c=divmod(j,T+1);v=1
    for _ in range(i):v=min(T,(D.n()+2)*v)
    return int(c==v)

def source_path(A,idx,handoff,q,bw,D,R,d):
    # Genuine adaptive observation of a raw table sign, chooses trace query
    # address; then actual observed result selects a clock address.
    pos=D.base+D.rb[-1]+len(A.P.H[D.D.claim(0)])+3*(6+D.m)
    b=D.bit(A,pos+2)  # sign token differs in low bit; explicit accounting
    T=D.elapsed()+R.elapsed;rl=q+2+D.n()+2+15*(T+1)
    j=(q+2)*bw+(D.elapsed()+min(R.elapsed,1+b))*rl+R.at(min(R.elapsed,1+b))[0]
    u=tracebit(A,idx,handoff,q,bw,D,R,j)
    ci=(T+1)*d+(T if u else max(0,T-1))
    return (b,j,u,ci,clockbit(D,R,d,ci))
