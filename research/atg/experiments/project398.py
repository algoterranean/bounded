#!/usr/bin/env python3
"""Synchronous virtual trace/real lead controls on actual serialized old rows."""
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,read_table,table,V

def symbol(F,x):
    if x==0:return 0
    if x==len(F)+1:return 3
    return int(F[x-1])+1

def start():
    return (0,0,0,0,{}, {}, '')

def step(q,rows,F,c,scan=None):
    s,x,j,k,A,B,out=c
    if s>=q:return c
    scan=symbol(F,x) if scan is None else scan
    d,a,b,di,dj,dk,emit=rows[((s*4+scan)*3+A.get(j,0))*3+B.get(k,0)]
    a0=A.copy();b0=B.copy();a0[j]=a;b0[k]=b
    return (d,min(len(F)+1,max(0,x+di-1)),max(0,j+dj-1),max(0,k+dk-1),
            a0,b0,out+('' if emit==0 else str(emit-1)))

def oldtrace(e,F,limit=None):
    q,rows=read_table(e); out=[start()]
    for _ in range((len(F)+2)**2 if limit is None else limit):
        out.append(step(q,rows,F,out[-1]))
    return out

def wrapper(e,F,B):
    # Abstract certified D94a live labels, not a serialized wrapper table.
    assert F not in B
    q,rows=read_table(e); c=start(); physical=0; mode='trie';records=[(c,physical,mode)]
    for _ in range((len(F)+2)**2):
        if mode=='halt':
            records.append((c,physical,mode));continue
        if mode=='trie' and physical>0:
            if physical==len(F)+1 or not any(b.startswith(F[:physical]) for b in B):
                mode='lag'
        if mode=='lag' and c[0]<q and c[1]==physical:
            mode='direct'
        if mode=='trie':
            if c[0]<q:
                assert c[1]<=physical
                if c[1]<physical and c[1]>0:
                    assert any(b.startswith(F[:physical-1]) for b in B) or physical==1
                c=step(q,rows,F,c)
            physical+=1
        else:
            if c[0]>=q: # release held
                mode='halt'
            else:
                was=mode
                c=step(q,rows,F,c)
                if was=='direct':physical=c[1]
                if c[0]>=q:mode='halt'
        records.append((c,physical,mode))
    return records

def expected_physical(e,F,B,trace):
    q,_=read_table(e); n=len(F); Q=(n+2)**2
    D=next((j for j in range(1,n+1) if not any(b.startswith(F[:j]) for b in B)),n+1)
    tau=next((t for t,c in enumerate(trace) if c[0]>=q),None)
    J=next((t for t in range(D,Q+1) if trace[t][0]<q and trace[t][1]==D),None)
    release=max(tau,D+1) if tau is not None else None
    out=[]
    for t in range(Q+1):
        u=min(t,release) if release is not None else t
        if u<=D:physical=u
        elif J is not None and u>J:physical=trace[u][1]
        else:physical=D
        out.append(physical)
    return out,D,tau,J

def main():
    rng=Random(398)
    controls=held=lag=conflicts=0
    forms=['',cnf([[1]]),cnf([[-1]]),cnf([[1,-1]]),cnf([[2],[1,-1]])]
    B=[cnf([[1],[1]]),cnf([[-1],[-1]]),cnf([[1,-1],[1,-1]])]
    for _ in range(100):
        q=rng.randrange(1,6)
        rows={(s,i,a,b):(rng.randrange(q+2),rng.randrange(3),rng.randrange(3),
                                 rng.randrange(3),rng.randrange(3),rng.randrange(3),rng.randrange(3))
              for s in range(q) for i in range(4) for a in range(3) for b in range(3)}
        e=table(q,lambda s,i,a,b:rows[s,i,a,b])
        for F in forms:
            t=oldtrace(e,F); rec=wrapper(e,F,B)
            # Virtual old tuple in live/held labels, frozen after release.
            assert [c for c,_,_ in rec]==t
            physical,D,tau,J=expected_physical(e,F,B,t)
            assert physical==[x for _,x,_ in rec]
            held+=tau is not None and tau<=D
            lag+=J is None or J>D
            controls+=1
            # Actual common pre-right-sentinel prefix, including work and output.
            clauses,m=__import__('checks').parse(F)
            a=next((''.join('1' if i>>j&1 else '0' for j in range(m))
                    for i in range(1<<m) if V(F,''.join('1' if i>>j&1 else '0' for j in range(m)))),None)
            if a is None:continue
            p=t[len(F)+1][-1]
            if a.startswith(p):continue
            j=next((j+1 for j in range(min(len(a),len(p))) if a[j]!=p[j]),len(a)+1)
            bit=a[j-1] if j<=len(a) else ('0' if p[j-1]=='1' else '1')
            z=a if j<=len(a) else a+bit
            ext=F+cnf([[j if bit=='1' else -j]])+cnf([[1,-1]])
            if len(z)<__import__('checks').parse(ext)[1]:z+='0'
            assert V(ext,z)
            u=oldtrace(e,ext,limit=len(F)+1)
            assert u==t[:len(F)+2]
            assert u[-1][-1][j-1]!=z[j-1]
            conflicts+=1
    print(f'R398: {controls} synchronized traces ({held} held halts, {lag} lag/no-join), {conflicts} exact native prefix conflicts passed.')
if __name__=='__main__':main()
