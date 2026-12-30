"""Pinned native two-work-tape raw CNF width-three chain transducer.
All transitions literal finite rows; unary fresh-name tape; stream input and output.
For each original literal a_j emit (not z_(j-1) OR a_j OR z_j), final unit not z_last.
"""
from pathlib import Path
import sys,itertools,random
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'C2001_C2008/D2002'))
from pipeline import N,YES,NO,compile_source,source_run

def tok(t):return tuple((t>>i)&1 for i in (2,1,0))
def emit(bits,nxt):return nxt if not bits else ('emit',tuple(bits),nxt)
def read(mode,args=()):return ('read',mode,args,0,0)
def rewind(nxt):return ('rew0',nxt)
def inc(nxt):return ('inc0',nxt)
def name(sign,prev,nxt):return emit(tok(2 if sign else 3),('name_start',prev,nxt))
def start_literal(first,sign):
    nxt=emit(tok(2 if sign else 3),read('copyname'))
    if not first:nxt=name(0,True,nxt)
    return emit(tok(0),nxt)
def close_last():return emit(tok(0),name(0,True,emit(tok(1),read('outer'))))
def chain_step(st,a,w):
    tag,*v=st;wr=list(w);mv=[1,1];im=1
    def ret(d,im=1,o=0,write0=None,move0=1):
        if write0 is not None:wr[0]=write0
        mv[0]=move0
        return d,tuple(wr)+(im,*mv,o)
    if tag=='start':return ret(read('max'),im=2,write0=2,move0=2)
    if tag=='emit':
        B,nxt=v;return ret(emit(B[1:],nxt),o=1+B[0])
    if tag=='rew0':
        return ret(v[0],move0=2) if w[0]==2 else ret(st,move0=0)
    if tag=='inc0':
        if w[0]==1:return ret(st,move0=2)
        if w[0]==0:return ret(rewind(v[0]),write0=1)
        return ret(NO)
    if tag=='irew':
        return ret(read('outer'),im=2) if a==0 else ret(st,im=0)
    if tag=='name_start':
        prev,nxt=v
        return ret(('name_scan',nxt),move0=2 if prev else 1)
    if tag=='name_scan':
        nxt=v[0]
        if w[0]==1:return ret(emit(tok(4),('name_advance',nxt)))
        if w[0]==0:return ret(emit(tok(5),rewind(nxt)))
        return ret(NO)
    if tag=='name_advance':return ret(('name_scan',v[0]),move0=2)
    if tag=='read':
        mode,args,k,s=v
        if a==3:
            if k:return ret(NO)
            if mode=='max':return ret(inc(('irew',)))
            return ret(YES if mode=='outer' else NO)
        if a not in (1,2):return ret(NO)
        z=2*s+(a-1);k+=1
        if k<3:return ret(('read',mode,args,k,z),im=2)
        if mode=='max':
            if z==4:return ret(read('max'),im=2,write0=1,move0=2)
            if z==5:return ret(rewind(read('max')),im=2)
            return ret(read('max'),im=2)
        if mode=='outer':return ret(read('lit',(True,)),im=2) if z==0 else ret(NO)
        if mode=='lit':
            first=args[0]
            if z==1:return ret(emit(tok(0)+tok(1),read('outer')) if first else close_last(),im=2)
            if z in (2,3):return ret(start_literal(first,z==2),im=2)
            return ret(NO)
        if mode=='copyname':
            if z==4:return ret(emit(tok(4),read('copyname')),im=2)
            if z==5:
                nxt=name(1,False,emit(tok(1),inc(read('lit',(False,)))))
                return ret(emit(tok(5),nxt),im=2)
            return ret(NO)
    raise AssertionError(st)

def rawparse(F):
    assert len(F)%3==0
    ts=[4*F[i]+2*F[i+1]+F[i+2] for i in range(0,len(F),3)];i=0;Cs=[]
    while i<len(ts):
        assert ts[i]==0;i+=1;c=[]
        while ts[i]!=1:
            z=ts[i];assert z in (2,3);i+=1;st=i
            while ts[i]==4:i+=1
            assert i>st and ts[i]==5;c.append((i-st-1,int(z==2)));i+=1
        i+=1;Cs.append(tuple(c))
    return tuple(Cs)
def width(C):return 1+max((v for c in C for v,b in c),default=-1)
def expected(C):
    n=width(C);z=n;D=[]
    for c in C:
        if not c:D.append(());continue
        last=None
        for l in c:
            D.append((() if last is None else ((last,0),))+(l,(z,1)))
            last=z;z+=1
        D.append(((last,0),))
    return tuple(D)
def lift(C,w):
    z=list(w)
    for c in C:
        fail=True
        for v,b in c:
            fail=fail and w[v]!=b;z.append(int(fail))
    return tuple(z)

def main():
    P,q,rows=compile_source(('start',),chain_step);print('source states',q,'serialized bits',len(P),flush=True)
    r=random.Random(2010);cases=fw=bw=origbits=outbits=steps=0;maxs=0
    for _ in range(125):
        n=r.randrange(0,6);C=[]
        for _ in range(r.randrange(0,8)):
            C.append(tuple((r.randrange(n),r.randrange(2)) for j in range(r.randrange(0,6))) if n else ())
        F=N.encode_formula(C);K,h=source_run(P,F);D=expected(C)
        assert rawparse(K)==D and K==N.encode_formula(D)
        assert all(len(c)<=3 for c in D)
        n0=width(C);n1=width(D)
        for w in itertools.product((0,1),repeat=n0):
            z=lift(C,w);assert len(z)==n1
            assert N.raw_verify(F,w)==N.raw_verify(K,z);fw+=1
        if n1<=12:
            for z in itertools.product((0,1),repeat=n1):
                if N.raw_verify(K,z):assert N.raw_verify(F,z[:n0]);bw+=1
        assert len(h)-1<=100*(len(F)+2)**2
        cases+=1;origbits+=len(F);outbits+=len(K);steps+=len(h)-1;maxs=max(maxs,len(h)-1)
    print('native raw cases',cases,'original bits',origbits,'output bits',outbits,'actual physical steps',steps,'max steps',maxs,'forward Val equivalences',fw,'backward satisfying projections',bw)
if __name__=='__main__':main()
