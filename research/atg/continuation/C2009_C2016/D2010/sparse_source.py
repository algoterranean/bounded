"""Actual native 3CNF/read-three normalizer with dense occurrence copies and cycles.
Two unary work tapes, repeated raw input scans, no external transformation at runtime."""
from chain_source import *
def E(B,nxt):return nxt if not B else ('emit',tuple(B),nxt)
def R(mode,args=()):return ('read',mode,args,0,0)
def rewind(t,nxt):return ('rew',t,nxt)
def inc(t,nxt):return ('inc',t,nxt)
def clear(t,nxt):return rewind(t,('clear',t,nxt))
def name(t,sign,prev,nxt):return E(tok(2 if sign else 3),('name_start',t,prev,nxt))
def lit(first,sign):
    nxt=name(0,sign,False,R('skipname'))
    if not first:nxt=name(1,0,True,nxt)
    return E(tok(0),nxt)
def next_i():return inc(0,clear(1,('start_i',)))
def equality():return E(tok(0),name(0,0,False,name(1,1,False,E(tok(1),next_i()))))
def sparse_step(st,a,w):
    tag,*v=st;wr=list(w);mv=[1,1]
    def ret(d,im=1,o=0,write=None,move=None):
        if write:
            for j,x in write:wr[j]=x
        if move:
            for j,x in move:mv[j]=x
        return d,tuple(wr)+(im,*mv,o)
    if tag=='start':return ret(R('count'),im=2,write=((0,2),(1,2)),move=((0,2),(1,2)))
    if tag=='emit':
        B,nxt=v;return ret(E(B[1:],nxt),o=1+B[0])
    if tag=='rew':
        t,nxt=v;return ret(nxt,move=((t,2),)) if w[t]==2 else ret(st,move=((t,0),))
    if tag=='inc':
        t,nxt=v
        if w[t]==1:return ret(st,move=((t,2),))
        if w[t]==0:return ret(rewind(t,nxt),write=((t,1),))
        return ret(NO)
    if tag=='clear':
        t,nxt=v
        if w[t]==1:return ret(st,write=((t,0),),move=((t,2),))
        if w[t]==0:return ret(rewind(t,nxt))
        return ret(NO)
    if tag=='name_start':
        t,prev,nxt=v;return ret(('name_scan',t,nxt),move=((t,2 if prev else 1),))
    if tag=='name_scan':
        t,nxt=v
        if w[t]==1:return ret(E(tok(4),('name_advance',t,nxt)))
        if w[t]==0:return ret(E(tok(5),rewind(t,nxt)))
        return ret(NO)
    if tag=='name_advance':
        t,nxt=v;return ret(('name_scan',t,nxt),move=((t,2),))
    if tag=='irew':return ret(v[0],im=2) if a==0 else ret(st,im=0)
    if tag=='count_done': # tape1 at end of counted L; tape0 empty first cell
        return ret(rewind(1,('irew',R('outer'))),write=((0,1),(1,1)))
    if tag=='first_done':return ret(clear(0,clear(1,('reset_i',))))
    if tag=='reset_i':return ret(('irew',R('find_i')),write=((0,1),))
    if tag=='start_i':return ret(R('find_i'),im=2) if a==0 else ret(NO)
    if tag=='check_i':
        if w[0]==0:return ret(rewind(0,R('store_name')))
        if w[0]==1:return ret(R('find_i'))
        return ret(NO)
    if tag=='reverse_start':return ret(('reverse',0,0),im=0)
    if tag=='reverse':
        k,s=v
        if a==0:
            return ret(rewind(1,equality())) if k==0 else ret(NO)
        if a not in (1,2):return ret(NO)
        z=s+((a-1)<<k);k+=1
        if k<3:return ret(('reverse',k,z),im=0)
        if z in(2,3):return ret(('reverse',0,0),im=0,write=((1,1),),move=((1,2),))
        return ret(('reverse',0,0),im=0)
    if tag=='read':
        mode,args,k,s=v
        if a==3:
            if k:return ret(NO)
            if mode=='count':return ret(('count_done',))
            if mode=='outer':return ret(('first_done',))
            if mode=='find_i':return ret(YES)
            if mode=='search':return ret(NO if args[0] else ('irew',R('search',(True,))))
            return ret(NO)
        if a not in (1,2):return ret(NO)
        z=2*s+(a-1);k+=1
        if k<3:return ret(('read',mode,args,k,z),im=2)
        if mode=='count':
            if z in (2,3):return ret(R('count'),im=2,write=((1,1),),move=((1,2),))
            return ret(R('count'),im=2)
        if mode=='outer':return ret(R('lit',(True,)),im=2) if z==0 else ret(NO)
        if mode=='lit':
            first=args[0]
            if z==1:
                nxt=E(tok(0)+tok(1),R('outer')) if first else E(tok(0),name(1,0,True,E(tok(1),R('outer'))))
                return ret(nxt,im=2)
            if z in (2,3):return ret(lit(first,z==2),im=2)
            return ret(NO)
        if mode=='skipname':
            if z==4:return ret(R('skipname'),im=2)
            if z==5:
                nxt=name(1,1,False,E(tok(1),inc(0,inc(1,R('lit',(False,))))))
                return ret(nxt,im=2)
            return ret(NO)
        if mode=='find_i':
            if z in (2,3):return ret(('check_i',),im=2,move=((0,2),))
            return ret(R('find_i'),im=2)
        if mode=='store_name':
            if z==4:return ret(R('store_name'),im=2,write=((1,1),),move=((1,2),))
            if z==5:return ret(rewind(1,R('search',(False,))),im=2)
            return ret(NO)
        if mode=='search':
            if z in (2,3):return ret(R('match',(args[0],False)),im=2)
            return ret(R('search',args),im=2)
        if mode=='match':
            wrap,over=args
            if z==4:
                if over or w[1]==0:return ret(R('match',(wrap,True)),im=2)
                if w[1]==1:return ret(R('match',args),im=2,move=((1,2),))
                return ret(NO)
            if z==5:
                if not over and w[1]==0:return ret(clear(1,('reverse_start',)),im=2)
                return ret(rewind(1,R('search',(wrap,))),im=2)
            return ret(NO)
    raise AssertionError(st)

def spec(C):
    L=sum(map(len,C));D=[];names=[];i=0
    for c in C:
        if not c:D.append(());continue
        prev=None
        for v,b in c:
            D.append((() if prev is None else ((prev,0),))+((i,b),(L+i,1)))
            names.append(v);prev=L+i;i+=1
        D.append(((prev,0),))
    for i,v in enumerate(names):
        j=next((j for j in range(i+1,L) if names[j]==v),None)
        if j is None:j=names.index(v)
        D.append(((i,0),(j,1)))
    return tuple(D),names

def forward(C,w):
    copies=[];aux=[]
    for c in C:
        fail=True
        for v,b in c:copies.append(w[v]);fail=fail and w[v]!=b;aux.append(int(fail))
    return tuple(copies+aux)
def backward(C,z):
    _,names=spec(C);w=[0]*width(C)
    for i,v in enumerate(names):w[v]=z[i]
    return tuple(w)

def native(P,F):
    q,rows=N.parse(P,2);M=N.Machine(F,2,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    bound=600*(len(F)+2)**2;M.run(bound);assert M.s==q
    return tuple(M.out),M.t
if __name__=='__main__':
    P,q,rows=compile_source(('start',),sparse_step);print('sparse source states',q,'serialized bits',len(P),flush=True)
    r=random.Random(2011);cases=fw=bw=ib=ob=steps=0;maxs=0
    for _ in range(45):
        n=r.randrange(0,5);C=[]
        for _ in range(r.randrange(0,6)):
            C.append(tuple((r.randrange(n),r.randrange(2)) for j in range(r.randrange(0,5))) if n else ())
        F=N.encode_formula(C);K,t=native(P,F);D,names=spec(C)
        assert rawparse(K)==D and K==N.encode_formula(D)
        from collections import Counter
        assert all(len(c)<=3 for c in D) and max(Counter(v for c in D for v,b in c).values(),default=0)<=3
        n0=width(C);n1=width(D);assert n1==2*len(names)
        for w in itertools.product((0,1),repeat=n0):
            z=forward(C,w);assert len(z)==n1
            assert N.raw_verify(F,w)==N.raw_verify(K,z);fw+=1
        if n1<=12:
            for z in itertools.product((0,1),repeat=n1):
                if N.raw_verify(K,z):assert N.raw_verify(F,backward(C,z));bw+=1
        cases+=1;ib+=len(F);ob+=len(K);steps+=t;maxs=max(maxs,t)
    print('native sparse cases',cases,'input bits',ib,'output bits',ob,'actual source steps',steps,'max steps',maxs,'forward Val checks',fw,'backward satisfying transports',bw)
