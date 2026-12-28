"""Exact finite two-work-tape native prefix compiler.
Input alphabet L=0, bits 1/2, R=3; work trits 0,1,2;
write2,inputmove,workmove2,output; moves 0/1/2 = left/stay/right.
The two terminals distinguish the branch (not SAT outcomes).
"""
from dataclasses import dataclass
from itertools import product
from functools import lru_cache
import random

@dataclass(frozen=True)
class Row:
    dest:int
    actions:tuple

def bits(x,k):return tuple((x>>j)&1 for j in reversed(range(k)))
def width(q):return (q+1).bit_length()
def serialize(rows,q):
    assert len(rows)==q*36
    return (1,)*q+(0,)+tuple(z for r in rows for z in
        bits(r.dest,width(q))+sum((bits(a,2) for a in r.actions),()))+(1,)

def parse(E):
    assert E[-1]==1
    q=E.index(0); W=width(q); R=W+12
    assert len(E)==q+2+q*36*R
    def val(bs):
        v=0
        for b in bs:v=2*v+b
        return v
    rows=[]
    for i in range(q*36):
        row=E[q+1+i*R:q+1+(i+1)*R]
        dest=val(row[:W])
        act=tuple(val(row[W+2*j:W+2*j+2]) for j in range(6))
        assert dest<=q+1 and all(a<3 for a in act)
        rows.append(Row(dest,act))
    return q,tuple(rows)

@lru_cache(None)
def compile_prefix(N):
    ell=max(1,N.bit_length())
    ds=[(N>>i)&1 for i in range(ell)]
    labels=[('load',i) for i in range(ell+2)]
    labels+=['initrew','scan','borrow','okrew','overflowrew']
    for b in ('S','L'):
        labels += [('wipe',b,i) for i in range(ell+2)]
        labels += [('back',b,i) for i in range(ell+1)]
        labels += [('inputrew',b)]
    q=len(labels)
    ids={l:i for i,l in enumerate(labels)}
    ids['S']=q;ids['L']=q+1
    def transition(label,a,u,v):
        def go(dst,im=1,wm=1,x=u):
            return Row(ids[dst],(x,v,im,wm,1,0))
        if isinstance(label,tuple) and label[0]=='load':
            j=label[1]
            if j==0:return go(('load',1),wm=2,x=2)
            if j==ell+1:return go('initrew',wm=0,x=2)
            return go(('load',j+1),wm=2,x=ds[j-1])
        if label=='initrew':return go('scan',im=2,wm=2) if u==2 else go('initrew',wm=0)
        if label=='scan':
            if a==3:return go(('wipe','S',0),wm=0)
            if u==0:return go('borrow',wm=2,x=1)
            if u==1:return go('okrew',wm=0,x=0)
            return go('overflowrew',wm=0)
        if label=='borrow':
            if u==0:return go('borrow',wm=2,x=1)
            if u==1:return go('okrew',wm=0,x=0)
            return go('overflowrew',wm=0)
        if label=='okrew':return go('scan',im=2,wm=2) if u==2 else go('okrew',wm=0)
        if label=='overflowrew':return go(('wipe','L',0)) if u==2 else go('overflowrew',wm=0)
        if isinstance(label,tuple) and label[0]=='wipe':
            _,b,j=label
            if j==ell+1:return go(('back',b,0),x=0)
            return go(('wipe',b,j+1),wm=2,x=0)
        if isinstance(label,tuple) and label[0]=='back':
            _,b,j=label
            return go(('inputrew',b) if j==ell else ('back',b,j+1),wm=0)
        if isinstance(label,tuple) and label[0]=='inputrew':
            b=label[1]
            return go(b) if a==0 else go(label,im=0)
        raise AssertionError(label)
    rows=tuple(transition(l,a,u,v) for l in labels for a,u,v in product(range(4),range(3),range(3)))
    E=serialize(rows,q)
    assert parse(E)==(q,rows)
    assert q<=6*ell+16
    assert len(E)==q+2+q*36*(width(q)+12)
    return q,rows,E

def run(F,q,rows,limit):
    st=0;ih=0;h=[0,0];W=[{},{}];out=[];t=0
    while st<q and t<limit:
        a=0 if ih==0 else (F[ih-1]+1 if ih<=len(F) else 3)
        u,v=(W[i].get(h[i],0) for i in range(2))
        row=rows[(4*st+a)*9+3*u+v]
        x,y,im,am,bm,o=row.actions
        W[0][h[0]]=x;W[1][h[1]]=y
        move=lambda k,j:max(0,k+j-1)
        h=[move(h[0],am),move(h[1],bm)]
        ih=min(len(F)+1,move(ih,im))
        if o:out.append(o-1)
        st=row.dest;t+=1
    return st,ih,h,W,out,t

def test(N,n):
    q,rows,E=compile_prefix(N)
    ell=max(1,N.bit_length())
    stepmax=(2*ell+5)*(min(n,N)+1)+10*ell+20
    s,ih,h,W,out,t=run(tuple(i&1 for i in range(n)),q,rows,stepmax)
    assert s==q+(n>N)
    assert ih==0 and h==[0,0] and not out
    assert all(v==0 for tape in W for v in tape.values())
    assert t<=stepmax
    return t,len(E)

if __name__=='__main__':
    checks=0
    # Exhaustive thresholds/input lengths on small cases.
    for N in range(0,90):
        for n in range(0,N+6):
            test(N,n);checks+=1
    # Native high-value cutoff with compact literal bit representation.
    r=random.Random(1186)
    for ell in (8,16,32,64,128,256,512):
        N=(1<<(ell-1))+r.getrandbits(ell-1)
        for n in (0,1,2,8,64,129):
            test(N,n);checks+=1
    for N in (127,128,255,256,511,1023,1024,4095):
        for n in (N-1,N,N+1,N+20):
            test(N,n);checks+=1
    print(f'{checks:,} exact serialized native prefix runs passed')
