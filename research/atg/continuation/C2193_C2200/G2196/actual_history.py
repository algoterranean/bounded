"""Actual historical Native/Q history matrices, not host truth oracle.
Labels are obtained from literal accepted final tape1 snapshot."""
from pathlib import Path
import sys,itertools
from fractions import Fraction
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
SCANS=tuple(itertools.product(range(4),itertools.product(range(3),repeat=5)))

def compile_counter(n,i,long):
    # States 0..n initialize marker, counter zeros and label bits.
    # long: write right sentinel, rewind to left, then increment until
    # binary overflow. short: terminate after init. All actual work
    # addresses read/written by literal finite transition table.
    seal=n+1;rew=n+2;inc=n+3;q=n+4
    rows=[]
    for s in range(q):
      for a,w in SCANS:
        wr=list(w);mv=[1]*5
        if s==0:
          wr[0]=wr[1]=2;mv[0]=mv[1]=2;dst=1
        elif 1<=s<=n:
          wr[0]=0;wr[1]=(i>>(s-1))&1;mv[0]=mv[1]=2;dst=s+1
        elif s==seal:
          wr[0]=wr[1]=2
          mv[0]=0
          dst=rew if long else q
        elif s==rew:
          if w[0]==2:mv[0]=2;dst=inc
          else:mv[0]=0;dst=rew
        elif s==inc:
          if w[0]==0:wr[0]=1;mv[0]=0;dst=rew
          elif w[0]==1:wr[0]=0;mv[0]=2;dst=inc
          else:dst=q
        rows.append(N.Row(dst,tuple(wr)+(1,)+tuple(mv)))
    E=N.serialize(rows,q,5)
    return E,q

def run_record(n,i,long):
    E,q=compile_counter(n,i,long);parsed=N.parse(E,5);assert parsed is not None
    M=N.Machine((),5,q,lambda s,a,w:parsed[1][N.scan_index(s,a,w)])
    hist=[Q.snap(M)]
    # degree fixed from n, not measured elapsed. For n>=1,
    # 2(n+1)*2^n +2n+4 <= 2^(2n+5).
    d=2*n+5 if long else n+4
    while M.s<q:
        M.step();hist.append(Q.snap(M))
        assert M.t<=1<<d
    assert M.s==q
    assert M.t>=1<<n if long else M.t==n+2
    r=Q.build(E,(),hist,d,())
    assert Q.check_q(E,Q.mark(()),Q.mark((1,)*d),Q.mark(()),r,parsed)
    return E,r

def read_label(E,r):
    # Exact final tape1 trits from original paid rectangular trace.
    # No use of source i or host initialization in observer.
    T,q=r.t,r.q
    stride=q+2+r.n+2+15*(T+1)
    start=(q+2)*N.width(q)+T*stride
    hstart=start+q+2+r.n+2
    cstart=hstart+5*(T+1)+2*(T+1)
    tape=[Q.val(r.trace[cstart+2*j:cstart+2*j+2]) for j in range(T+1)]
    assert tape[0]==2
    stop=next(j for j in range(1,len(tape)) if tape[j]==2)
    assert all(t in (0,1) for t in tape[1:stop])
    assert all(t==0 for t in tape[stop+1:])
    return stop-1,sum(t<<(j-1) for j,t in enumerate(tape[1:stop],1))

def obs(z,zp,block):
    n,i=read_label(*z);m,j=read_label(*zp);assert n==m
    N0=1<<n;L=n+4
    if i//block!=j//block:return Fraction(0)
    x=L*((i%block)-(j%block))-1
    return Fraction(1<<x) if x>=0 else Fraction(1,1<<(-x))
def rank(A):
    A=[list(r) for r in A];i=0
    for j in range(len(A[0])):
        p=next((k for k in range(i,len(A)) if A[k][j]),None)
        if p is None:continue
        A[i],A[p]=A[p],A[i];r=A[i][j];A[i]=[x/r for x in A[i]]
        for k in range(i+1,len(A)):
            r=A[k][j]
            if r:A[k]=[u-r*v for u,v in zip(A[k],A[i])]
        i+=1
    return i
def nearest_gap(a,t):
    x=a-t
    k=x.numerator//x.denominator
    return min(abs(x-k),abs(x-k-1))
def check_matrix(records,B):
    n,_=read_label(*records[0]);N0=len(records);L=n+4
    A=[[obs(x,y,B) for y in records] for x in records]
    assert all(nearest_gap(A[i][j],Fraction(int(i==j),2))<=Fraction(1,16*N0)
        for i in range(N0) for j in range(N0))
    h=L*(B-1)
    assert max(abs(x) for r in A for x in r)<=1<<h
    r=rank(A);assert r==(N0+B-1)//B
    # Exact stronger primary source inequality, not approximate logs.
    assert 4**N0 <= ((1<<h)*(16*N0))**r
    max_word=max(max(x.numerator.bit_length(),x.denominator.bit_length()) for r0 in A for x in r0)
    return r,h,max_word

if __name__=='__main__':
    for n in range(1,5):
      N0=1<<n
      long=[run_record(n,i,True) for i in range(N0)]
      short=[run_record(n,i,False) for i in range(N0)]
      assert [read_label(*z) for z in long]==[(n,i) for i in range(N0)]
      assert [read_label(*z) for z in short]==[(n,i) for i in range(N0)]
      lres=check_matrix(long,N0)
      # Short source: within a block of n labels, dyadic word length
      # O(n²) even though rank is exponential in n asymptotically.
      B=min(n,N0)
      sres=check_matrix(short,B)
      print('n',n,'N',N0,'literal code bits',len(long[0][0]),'long elapsed',long[0][1].t,
            'short elapsed',short[0][1].t,'long tracebits',sum(z[1].trace.__len__() for z in long),
            'short tracebits',sum(z[1].trace.__len__() for z in short),
            'rank,height,max explicit num/den bits long',lres,'short block',B,sres,flush=True)
