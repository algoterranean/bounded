#!/usr/bin/env python3
"""R422 virtual padded-target and delayed-verification controls, not a substitute D."""
from pathlib import Path
from random import Random
from math import isqrt
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,V,table,read_table,run
from barrier390 import tag_family

def simulate(e,X,G,P):
    assert G.startswith(X)
    n=len(X);m=len(G);suffix=G[n:]
    q,rows=read_table(e);J=min(P*(m+2),(m+2)**2)
    s=x=physical=0;A=B=0;captured='';right=0
    for t in range(1,J+1):
        assert physical==min(x,n+1)
        if x==0:i=0
        elif x<=n:i=int(X[physical-1])+1
        elif x==m+1:i=3;right+=1
        else:i=int(suffix[x-n-1])+1
        ns,aa,bb,di,dj,dk,emit=rows[((s*4+i)*3+A)*3+B]
        assert dj==dk==1
        xnew=min(m+1,max(0,x+di-1))
        pnew=min(xnew,n+1)
        assert abs(pnew-physical)<=1
        x,physical,s,A,B=xnew,pnew,ns,aa,bb
        if emit:captured+=str(emit-1)
        if s>=q:return s==q,captured,t,right
    return False,captured,J,right

def verify(X,captured):
    # independent unary lookup semantics on actual parser output
    try:clauses,m=__import__('checks').parse(X)
    except ValueError:return False
    exact=False
    for clause in clauses:
        ok=False
        for l in clause:
            j=abs(l)
            if j>len(captured):return False
            exact|=(j==len(captured))
            ok|=((captured[j-1]=='1')==(l>0))
        if not ok:return False
    return exact and m>0

def test(e,X,words):
    q,_=read_table(e);P=9*q
    trial=[];actual=[];right=0
    for G in words:
        ok,out,t,r=simulate(e,X,G,P); right+=r
        aok,aout,at=run(e,G)
        # For genuine halts the actual trace agrees. If truncated at profile
        # cutoff, later native acceptance is impossible by finite profiles.
        if at<=min(P*(len(G)+2),(len(G)+2)**2):
            assert (ok,out,t)==(aok,aout,at)
        assert (ok and verify(X,out))==(aok and V(G,aout))
        trial.append(ok and verify(X,out))
        actual.append(aok and V(G,aout))
    assert any(trial)==any(actual)
    return right,trial

def main():
    rng=Random(422)
    forms=[cnf([[1]]),cnf([[-1]]),cnf([[1,-1],[2]])]
    controls=wall=0
    for _ in range(120):
        q=rng.randrange(1,6)
        rows={(s,i,a,b):(rng.randrange(q+2),rng.randrange(3),rng.randrange(3),
                    rng.randrange(3),1,1,rng.randrange(3))
              for s in range(q) for i in range(4) for a in range(3) for b in range(3)}
        e=table(q,lambda s,i,a,b:rows[s,i,a,b])
        for X in forms:
            G=list(tag_family(X,3,len(X)+90))
            r,_=test(e,X,G);wall+=r;controls+=len(G)
    # Read actual virtual right wall, remember distinguishing tag bit.
    X=forms[0];G=list(tag_family(X,2,len(X)+84))
    j=next(i+1 for i,(a,b) in enumerate(zip(*G)) if a!=b)
    target=int(G[1][j-1]);N=len(G[0]);q=2*(N+2)
    def rows(s,i,a,b):
        pos,flag=divmod(s,2)
        if i==3:return q,a,b,1,1,1,2 if flag else 1
        nextpos=min(pos+1,N+1)
        if pos==j and i in (1,2):flag=int(i-1==target)
        return 2*nextpos+flag,a,b,2,1,1,0
    e=table(q,rows)
    r,result=test(e,X,G)
    assert result==[False,True] and r==2
    wall+=r;controls+=2
    for _ in range(1000):
        P=rng.randrange(1,10**4);N=rng.randrange(1,10**8);k=rng.randrange(1,100);C=rng.randrange(1,100)
        J=min(P*(N+2),(N+2)**2)
        T=max(1,4*C*(k+1),isqrt(4*C*(k+1)*(J+2))+1)
        n=T+rng.randrange(100)
        assert C*(k+1)*(J+n+2)<=(n+2)**2
    print(f'R422: {controls} exact virtual-tag trials, {wall} virtual right-wall scans, first-invalid/later-verifying trial and 1000 threshold checks passed.')
if __name__=='__main__':main()
