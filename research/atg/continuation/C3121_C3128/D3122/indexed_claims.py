"""R3113 recognized proof-bearing chain: periodic claim descriptor and
paid prefix sums, exact bounded-jump snapshot, no raw materialization.
"""
from functools import lru_cache
class Desc:
    # positive run length, nonempty period of claims 0/1/2(NONE).
    def __init__(self,segments):
        self.seg=tuple((n,tuple(p)) for n,p in segments)
        assert all(n>0 and p and all(c in (0,1,2) for c in p) for n,p in self.seg)
        self.k=sum(n for n,p in self.seg)
    @lru_cache(maxsize=4096)
    def claim(self,i):
        assert 0<=i<self.k
        for n,p in self.seg:
            if i<n:return p[i%len(p)]
            i-=n
        raise AssertionError
    @lru_cache(maxsize=4096)
    def sums(self,i):
        assert 0<=i<=self.k
        C=V=offset=0
        for n,p in self.seg:
            t=min(i,n);per=len(p)
            for a,c in enumerate(p):
                if c==2 or a>=t:continue
                m=1+(t-1-a)//per
                C+=m;V+=m*(offset+2+a)+per*m*(m-1)//2
            offset+=n;i-=t
            if not i:break
        return C,V
    @lru_cache(maxsize=4096)
    def raw(self,i=None):
        if i is None:i=self.k
        C,V=self.sums(i)
        return 27+12*i*i+189*i+3*V+6*C
    @lru_cache(maxsize=4096)
    def gate(self,i):
        C,V=self.sums(i)
        return 36+17*i*i+233*i+4*V+8*C
    @lru_cache(maxsize=4096)
    def elapsed(self):return self.gate(self.k)+63+self.k

def find_last(lo,hi,pred):
    while lo<hi:
        m=(lo+hi+1)//2
        if pred(m):lo=m
        else:hi=m-1
    return lo

def rawsym(A,b,D,head):
    if head==0:return 0
    if head>D.raw():return 3
    i=head-1
    if i<27:return A.C.CORE[b][i]+1
    g=find_last(0,D.k-1,lambda k:D.raw(k)<=i)
    z=g+2;c=D.claim(g);p=i-D.raw(g)
    if p<len(A.H[c]):return A.H[c][p]+1
    p-=len(A.H[c])
    rowlen=6*z+30
    if p<4*rowlen:
        row,within=divmod(p,rowlen);token,j=divmod(within,3)
        if token<5:v=(0,2+row//2,4,5,2+row%2)[token]
        elif token<5+z:v=4
        elif token==5+z:v=5
        elif token==6+z:v=3-(c if c!=2 else 0)
        elif token<8+2*z:v=4
        elif token==8+2*z:v=5
        elif token==9+2*z:v=1
        else:raise AssertionError((token,z))
    else:
        assert c!=2
        token,j=divmod(p-4*rowlen,3)
        if token==0:v=0
        elif token==1:v=3-c
        elif token<z+3:v=4
        elif token==z+3:v=5
        elif token==z+4:v=1
        else:raise AssertionError((token,z))
    return 1+((v>>(2-j))&1)

def snapshot(A,idx,handoff,b,D,t):
    assert 0<=t<=D.elapsed()
    K=(1,)+A.C.CORE[b]
    if t<36:
        now=0;s=A.START;raw=0;oh=0;ch=0;out=0;cnt=0
    else:
        g=find_last(0,D.k,lambda g:D.gate(g)<=t)
        now=D.gate(g);know=A.INITIAL if g==0 else (A.UNKNOWN if D.claim(g-1)==A.NONE else D.claim(g-1))
        s=A.header(b,know);raw=D.raw(g)+1
        oh=ch=1;out=0;cnt=g+3
    jumps=ordinary=0
    while now<t:
        rem=t-now;op=s[0]
        if op=='run' and s[-1]==0:
            kind=s[-2];lim=cnt-1 if kind=='prev' else cnt
            j=min(rem//3,max(0,lim-ch+1))
            if j:
                raw+=3*j;ch+=j;now+=3*j;jumps+=1;continue
        if op=='rew' and 1<=ch<=cnt:
            j=min(rem,ch);ch-=j;now+=j;jumps+=1;continue
        if op in ('inc','clear') and 1<=ch<=cnt:
            j=min(rem,cnt-ch+1);ch+=j;now+=j;jumps+=1;continue
        a=rawsym(A,b,D,raw)
        o=K[oh-1]+1 if 1<=oh<=out else 0
        c=2 if 1<=ch<=cnt else 0
        tstate,(rm,ow,om,cw,cm)=A.step(s,a,o,c)
        assert tstate[0]!='badleft'
        if ow is not None and ow:
            assert oh==out+1 and ow==K[oh-1]+1
            out+=1
        if cw==2 and c==0:
            assert ch==cnt+1;cnt+=1
        raw=max(0,min(D.raw()+1,raw+rm-1))
        oh=max(0,oh+om-1);ch=max(0,ch+cm-1)
        now+=1;ordinary+=1;s=tstate
    assert ordinary<=350 and jumps<=50,(ordinary,jumps)
    state=handoff if s==A.HANDOFF else idx[s]
    return state,raw,oh,ch,out,cnt,ordinary,jumps

def trace_cell(A,idx,handoff,q,bwidth,b,D,T,j):
    n=D.raw();header=(q+2)*bwidth;rl=q+2+n+2+15*(T+1)
    if j<header:
        x,a=divmod(j,bwidth);return (x>>(bwidth-1-a))&1
    t,col=divmod(j-header,rl);assert t<=D.elapsed()
    s,h,oh,ch,out,cnt,_,_=snapshot(A,idx,handoff,b,D,t)
    if col<q+2:return int(col==s)
    col-=q+2
    if col<n+2:return int(col==h)
    col-=n+2
    headspan=5*(T+1)
    if col<headspan:
        tape,jj=divmod(col,T+1)
        return int(jj==(oh,ch,0,0,0)[tape])
    col-=headspan
    tape,pos=divmod(col,2*(T+1));cell,bit=divmod(pos,2)
    K=(1,)+A.C.CORE[b]
    v=(K[cell-1]+1 if tape==0 and 1<=cell<=out else
       2 if tape==1 and 1<=cell<=cnt else 0)
    return (v>>(1-bit))&1
