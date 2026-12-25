#!/usr/bin/env python3
"""Endpoint audit: replay the exact existing R582 control source on a trivial miss.
No new source fixture. The import and source extraction only expose R582's
already serialized table, whose original actual() computes and checks 64 runs.
"""
import inspect
import graph582
from graph582 import cnf,V,read_table

def main():
    code=inspect.getsource(graph582.actual)
    old='return rec[next(iter(G))][1],rec[next(iter(Z))][1]'
    assert code.count(old)==1
    # Same table and all original native checks; expose e as an extra output.
    scope=dict(vars(graph582));exec(code.replace(old,'return e,rec'),scope)
    e,rec=scope['actual']();q,rs=read_table(e)
    F=cnf([[-1]]);w='0';assert V(F,w) and len(F)==15
    raw=[0]+[int(c)+1 for c in F]+[3];s=i=p=r=0;t=0;W=[0]*7;W2=[0];out='';Q=(len(F)+2)**2;trace=[]
    while s<q and t<Q:
        d,a,b,di,dj,dk,z=rs[((s*4+raw[i])*3+W[p])*3+W2[r]]
        before=(s,i,p,r,t,W[:],W2[:],out)
        W[p]=a;W2[r]=b;s=d;i=min(len(F)+1,max(0,i+di-1));p=max(0,p+dj-1);r=max(0,r+dk-1);t+=1
        if z:out+=str(z-1)
        trace.append((before,(s,i,p,r,t,W[:],W2[:],out)))
    assert trace[0][1][-1]=='0' and trace[1][1][-1]=='01'
    assert not V(F,out);assert len(out)>=2
    assert s>=q or t==Q
    print(f'R590: unchanged R582 table ({q} live states), actual 64 successful source records verified; one-name positive miss F length{len(F)}, Q={Q}, actual {t} rows, output {out!r}, actual acceptance={s==q}, W witness={w!r}. Overlong from row2 independent of future. No new source fixture.')
if __name__=='__main__':main()
