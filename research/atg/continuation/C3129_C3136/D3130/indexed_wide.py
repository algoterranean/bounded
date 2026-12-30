"""Exact descriptor-indexed R3121 wide-alias prelude. No expanded raw/tape."""
from functools import lru_cache
from bisect import bisect_right
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3121_C3128/D3122'))
from indexed_claims import Desc,find_last

def tok(v,j):return (v>>(2-j))&1
class Wide:
    def __init__(self,m,body,claims):
        assert m>=2
        self.m=m;self.body=tuple(tuple(c) for c in body);self.D=claims;self.c=len(body)
        assert all(0<=x<m for c in body for x,p in c)
        self.rb=[0];self.tb=[0];self.lrb=[];self.ltb=[]
        for clause in self.body:
            r=[0];t=[0]
            for x,p in clause:
                r.append(r[-1]+3*(x+3)) # sign + (x+1) strokes + stop
                t.append(t[-1]+4*(x+1)+7)
            self.lrb.append(r);self.ltb.append(t)
            self.rb.append(self.rb[-1]+6+r[-1]);self.tb.append(self.tb[-1]+7+t[-1])
        self.decl=6*m+18
        self.declT=8*m+25
        self.base=self.decl+24*(self.c+1)
        self.bodyT=self.declT+24*(self.c+1)
        self.coreT=self.bodyT+self.tb[-1]+1
        self.keyLen=1+self.decl+self.rb[-1]
    @lru_cache(maxsize=4096)
    def suffix_raw(self,i):
        C,V=self.D.sums(i);V+=(self.m-2)*C
        return 24*self.m*i+12*i*(i-1)+153*i+3*V+6*C
    @lru_cache(maxsize=4096)
    def suffix_time(self,i):
        C,V=self.D.sums(i);V+=(self.m-2)*C
        return 34*self.m*i+17*i*(i-1)+182*i+4*V+8*C
    def n(self):return self.base+self.rb[-1]+self.suffix_raw(self.D.k)
    def elapsed(self):return self.coreT+self.suffix_time(self.D.k)+self.m+self.D.k+self.keyLen+6
    def declbit(self,i):
        t,j=divmod(i,3);m=self.m
        if t==0:v=0
        elif t==1:v=2
        elif t<m+2:v=4
        elif t==m+2:v=5
        elif t==m+3:v=3
        elif t<2*m+4:v=4
        elif t==2*m+4:v=5
        elif t==2*m+5:v=1
        else:raise AssertionError
        return tok(v,j)
    def bodybit(self,i):
        c=bisect_right(self.rb,i)-1;r=i-self.rb[c]
        if r<3:return tok(0,r)
        r-=3;pr=self.lrb[c]
        if r>=pr[-1]:return tok(1,r-pr[-1])
        l=bisect_right(pr,r)-1;x,p=self.body[c][l]
        t,j=divmod(r-pr[l],3)
        v=(2 if p else 3) if t==0 else (4 if t<=x+1 else 5)
        return tok(v,j)
    def keybit(self,i):
        if i==0:return 1
        i-=1
        return self.declbit(i) if i<self.decl else self.bodybit(i-self.decl)
    def suffixbit(self,A,i):
        g=find_last(0,self.D.k-1,lambda g:self.suffix_raw(g)<=i)
        z=self.m+g;c=self.D.claim(g);p=i-self.suffix_raw(g)
        if p<len(A.P.H[c]):return A.P.H[c][p]
        p-=len(A.P.H[c]);rowlen=6*z+30
        if p<4*rowlen:
            row,within=divmod(p,rowlen);t,j=divmod(within,3)
            if t<5:v=(0,2+row//2,4,5,2+row%2)[t]
            elif t<5+z:v=4
            elif t==5+z:v=5
            elif t==6+z:v=3-(c if c!=2 else 0)
            elif t<8+2*z:v=4
            elif t==8+2*z:v=5
            elif t==9+2*z:v=1
            else:raise AssertionError
        else:
            assert c!=2
            t,j=divmod(p-4*rowlen,3)
            if t==0:v=0
            elif t==1:v=3-c
            elif t<z+3:v=4
            elif t==z+3:v=5
            elif t==z+4:v=1
            else:raise AssertionError
        return tok(v,j)
    def rawsym(self,A,h):
        if h==0:return 0
        if h>self.n():return 3
        i=h-1
        if i<self.decl:return 1+self.declbit(i)
        if i<self.base:
            g,j=divmod(i-self.decl,24)
            return 1+A.P.H[int(g==self.c)][j]
        i-=self.base
        if i<self.rb[-1]:return 1+self.bodybit(i)
        return 1+self.suffixbit(A,i-self.rb[-1])

def snapshot(A,idx,handoff,D,t):
    m=D.m;assert 0<=t<=D.elapsed()
    nrun=m
    if t<D.declT:
        s=A.START;now=raw=oh=ch=kh=out=cnt=tc=0
    elif t<D.bodyT:
        j=min(D.c,(t-D.declT)//24)
        s=('g_count',());now=D.declT+24*j
        raw=D.decl+24*j+1;out=1+D.decl;oh=out+1;ch=1;cnt=m+1
        tc=j;kh=j+1
    elif t<D.coreT:
        if t==D.coreT-1:
            c=D.c;p=0
        else:
            c=bisect_right(D.tb,t-D.bodyT)-1;p=t-D.bodyT-D.tb[c]
        now=D.bodyT+D.tb[c];raw=D.base+D.rb[c]+1
        out=1+D.decl+D.rb[c];oh=out+1;ch=1;cnt=m+1
        tc=D.c-c;kh=tc;s=('g_body',)
        if c<D.c and p>=4:
            l=bisect_right(D.ltb[c],p-4)-1
            now+=4+D.ltb[c][l]
            raw+=3+D.lrb[c][l];out+=3+D.lrb[c][l];oh=out+1
            s=('g_lit',())
            if l<len(D.body[c]):nrun=D.body[c][l][0]+1
    else:
        g=find_last(0,D.D.k,lambda i:D.coreT+D.suffix_time(i)<=t)
        now=D.coreT+D.suffix_time(g)
        know=A.P.UNKNOWN if g==0 or D.D.claim(g-1)==2 else D.D.claim(g-1)
        s=A.P.header(0,know);raw=D.base+D.rb[-1]+D.suffix_raw(g)+1
        out=D.keyLen;oh=out+1;ch=1;cnt=m+g+1;tc=kh=0
    ordinary=jumps=0
    while now<t:
        rem=t-now;op=s[0]
        if op=='g_run' and s[-1]==0:
            mode,done,num,i=s[1:]
            limit=m if mode in ('new','prev') else nrun
            a=min(rem//3,max(0,limit-ch+1))
            if a:
                raw+=3*a;oh+=3*a;out+=3*a;ch+=a
                if mode=='new':cnt+=a
                s=('g_run',mode,done,min(2,num+a),0)
                now+=3*a;jumps+=1;continue
        if op=='run' and s[-1]==0:
            limit=cnt-1 if s[-2]=='prev' else cnt
            a=min(rem//3,max(0,limit-ch+1))
            if a:raw+=3*a;ch+=a;now+=3*a;jumps+=1;continue
        if op in ('g_rew','rew') and 1<=ch<=cnt:
            a=min(rem,ch);ch-=a;now+=a;jumps+=1;continue
        if op in ('inc','clear') and 1<=ch<=cnt:
            a=min(rem,cnt-ch+1);ch+=a;now+=a;jumps+=1;continue
        if op=='back' and 1<=oh<=out:
            a=min(rem,oh);oh-=a;now+=a;jumps+=1;continue
        a=D.rawsym(A,raw)
        o=1+D.keybit(oh-1) if 1<=oh<=out else 0
        cv=2 if 1<=ch<=cnt else 0;kv=2 if 1<=kh<=tc else 0
        ns,(rm,ow,om,cw,cm,kw,km)=A.step(s,a,o,cv,kv)
        assert ns[0]!='g_erase'
        if ow is not None and ow:
            assert oh==out+1 and ow==D.keybit(oh-1)+1;out+=1
        if cw==2 and cv==0:
            assert ch==cnt+1;cnt+=1
        if kw==2 and kv==0:
            assert kh==tc+1;tc+=1
        if kw==0 and kv==2:
            assert kh==tc;tc-=1
        raw=max(0,min(D.n()+1,raw+rm-1));oh=max(0,oh+om-1)
        ch=max(0,ch+cm-1);kh=max(0,kh+km-1);now+=1;s=ns;ordinary+=1
    assert ordinary<=350 and jumps<=50,(ordinary,jumps)
    return handoff if s==A.HANDOFF else idx[s],raw,oh,ch,kh,out,cnt,tc,ordinary,jumps

def tracebit(A,idx,handoff,q,bw,D,T,j):
    n=D.n();header=(q+2)*bw;rl=q+2+n+2+15*(T+1)
    if j<header:
        x,a=divmod(j,bw);return (x>>(bw-1-a))&1
    t,col=divmod(j-header,rl);assert t<=D.elapsed()
    s,h,oh,ch,kh,out,cnt,tc,_,_=snapshot(A,idx,handoff,D,t)
    if col<q+2:return int(col==s)
    col-=q+2
    if col<n+2:return int(col==h)
    col-=n+2
    if col<5*(T+1):
        i,a=divmod(col,T+1);return int(a==(oh,ch,kh,0,0)[i])
    col-=5*(T+1);i,p=divmod(col,2*(T+1));cell,bit=divmod(p,2)
    v=1+D.keybit(cell-1) if i==0 and 1<=cell<=out else 2 if ((i==1 and 1<=cell<=cnt) or (i==2 and 1<=cell<=tc)) else 0
    return (v>>(1-bit))&1
