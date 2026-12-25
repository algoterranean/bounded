#!/usr/bin/env python3
"""Physical 36-row native counter/horizon control, B=1 with finite label fixtures."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,run
N=16
def compile(labels):
    J=len(labels)-1
    digits=[int(x)+1 for x in bin(N)[2:][::-1]]
    start=('start',)
    states=[start]
    def verdict(n):
        j=n.bit_length()-3
        return 'YES' if n and n&(n-1)==0 and 1<=j<=J and labels[j] else 'NO'
    def step(S,i,a,b):
        p,*v=S
        def A(t,wa=a,di=1,da=1):
            if isinstance(t,str): return(t,wa,b,di,da,1,0)
            return(t,wa,b,di,da,1,0)
        if p=='start':return A(('pre',0),di=2)
        if p=='pre':
            l=v[0]
            if i==3:return A(verdict(l))
            if i!=1:return A('NO')
            if l+1<N:return A(('pre',l+1),di=2)
            return A(('init',0),di=2,da=2)
        if p=='init':
            k=v[0]
            if k+1<len(digits):return A(('init',k+1),wa=digits[k],da=2)
            return A(('rewinit',),wa=digits[k],da=0)
        if p=='rewinit':
            return A(('scan',),da=2) if a==0 else A(S,da=0)
        if p=='scan':
            if i==3:return A(('test',0))
            if i!=1:return A('NO')
            if a==2:return A(('carry',),wa=1,da=2)
            return A(('rew',),wa=2,da=0)
        if p=='carry':
            if a==2:return A(S,wa=1,da=2)
            return A(('rew',),wa=2,da=0)
        if p=='rew':
            return A(('scan',),di=2,da=2) if a==0 else A(S,da=0)
        if p=='test':
            z=v[0]
            if a==1 and z<J+2:return A(('test',z+1),da=2)
            if a==2 and 3<=z<=J+2:return A(('end',labels[z-2]),da=2)
            return A('NO')
        if p=='end':return A('YES' if a==0 and v[0] else 'NO')
        raise AssertionError(S)
    # generate every syntactically reachable live controller row
    index={start:0}
    for S in states:
        for i in range(4):
            for a in range(3):
                for b in range(3):
                    t=step(S,i,a,b)[0]
                    if not isinstance(t,str) and t not in index:
                        index[t]=len(states);states.append(t)
    q=len(states)
    def tr(s,i,a,b):
        t,*row=step(states[s],i,a,b)
        return ((q+(t=='NO')) if isinstance(t,str) else index[t],*row)
    E=table(q,tr);assert read_table(E)[0]==q
    return E,verdict,q
num=0;worst=0
for J in range(3,8):
    labels=[False]+[bool((j*13+J)%3) for j in range(1,J+1)]
    E,verdict,q=compile(labels)
    H=2**(J+2)
    for n in range(H+1):
        for F in (['0'*n] if not n else ['0'*n,'0'*(n-1)+'1']):
            ok,out,t=run(E,F)
            assert ok==(verdict(n)=='YES' and '1' not in F),(J,n,F[-3:],t)
            assert not out and t<=(n+2)**2,(J,n,t)
            if n<N and '1' not in F: assert t==n+2
            assert t<=50*(n+1)
            worst=max(worst,t);num+=1
print('PASS',num,'actual native terminal runs; max elapsed',worst)
