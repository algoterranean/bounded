"""Reconstructed physical modular feedback controls; not replayed after reset."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"C1201"))
from native_wrapper1130 import Row, Machine, bits, width, encode_formula, raw_verify

def hot(n,i):
    assert 0<=i<n
    return bytes(i)+b'\x01'+bytes(n-i-1)
def physical_row(m,q,n,T):
    return (hot(q+2,m.s)+hot(n+2,m.h)
           +b''.join(hot(T+1,h) for h in m.head)
           +b''.join(bytes(bits(t.get(i,0),2)) for t in m.tapes for i in range(T+1)))
def test(mod,T,yes,target,work):
    q=T*mod**3
    def raw(t,c,r,x):return (((t*mod+c)*mod+r)*mod+x)
    start=raw(0,0,7%mod,0)
    def perm(z):return start if z==0 else 0 if z==start else z
    def encode(t,c,r,x):return perm(raw(t,c,r,x))
    def decode(s):
        v=perm(s);v,x=divmod(v,mod);v,r=divmod(v,mod);t,c=divmod(v,mod)
        return t,c,r,x
    stat=sum(i.bit_count() for i in range(q+2))+1
    correction=T-(mod+1)
    assert correction>work+2
    def nextrow(s,a,w):
        t,c,r,x=decode(s)
        wr=list(w);mv=[1]*5
        if t<work:wr[2]=1+t%2
        if t==work:wr[2]=0
        if yes and t in (work+1,work+2):
            wr[0]=1 if t==work+1 else 2;mv[0]=2
        if t>=correction:
            if t==correction:
                assert w[3]==0
                x=(target-stat-r-(T-t)*(7+c))%mod
            wr[3]=1 if t-correction<x else 0
        cn=(c+sum(int(k!=0)-int(l!=0) for k,l in zip(wr,w)))%mod
        rn=(r+7+cn)%mod
        dest=(q if yes else q+1) if t+1==T else encode(t+1,cn,rn,x)
        return Row(dest,tuple(wr)+(1,)+tuple(mv))
    F=encode_formula([[(0,False)]])
    m=Machine(F,5,q,nextrow)
    rows=[physical_row(m,q,len(F),T)]
    while m.s<q:
        m.step()
        rows.append(physical_row(m,q,len(F),T))
        count=sum(v!=0 for tape in m.tapes for v in tape.values())
        assert sum(rows[-1])==7+count
        if m.s<q:
            t,c,r,x=decode(m.s)
            assert t==len(rows)-1 and c==count%mod and r==sum(map(sum,rows))%mod
    assert m.t==T and m.s==(q if yes else q+1)
    assert sum(map(sum,rows))+stat>=0
    assert (sum(map(sum,rows))+stat)%mod==target
    assert not any(m.tapes[3].values())
    if yes:assert raw_verify(F,[0])
    return len(rows)
checks=0; runs=0
for p in range(2,6):
  for target in range(p):
    for yes in (False,True):
      for work in (1,3):
        checks+=test(p,p+9,yes,target,work);runs+=1
print(f"{runs} actual native modular corrections, {checks} genuine packed row/accumulator checks")
