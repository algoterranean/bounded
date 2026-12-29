"""Exact standard FP raw/challenge/assignment maps synchronized to the
physical safe selector. No maps called by native execution."""
from safe_wrapper import *
import itertools,random
def parse_raw(F):
    F=tuple(F)
    if len(F)%3 or any(b not in (0,1) for b in F):return None
    ts=[4*F[i]+2*F[i+1]+F[i+2] for i in range(0,len(F),3)]
    out=[];i=0
    while i<len(ts):
        if ts[i]!=0:return None
        i+=1;c=[]
        while i<len(ts) and ts[i]!=1:
            if ts[i] not in (2,3):return None
            b=int(ts[i]==2);i+=1;j=i
            while i<len(ts) and ts[i]==4:i+=1
            if j==i or i>=len(ts) or ts[i]!=5:return None
            c.append((i-j-1,b));i+=1
        if i>=len(ts):return None
        i+=1;out.append(tuple(c))
    return tuple(out)
def data(F,policy='even'):
    F=tuple(F);C=parse_raw(F)
    if C is None:return F,False,[],0,False
    K,names=spec(C);width=1+max((j for c in C for j,b in c),default=-1)
    ok=policy=='all' or len(F)%2==0
    changed=K!=F and ok
    return K if changed else F,changed,names,width,ok
def candidate(F):
    C=parse_raw(F);return tuple(F) if C is None else spec(C)[0]
def receipt(F,y,policy='even'):
    return parse_raw(F) is not None and tuple(y)==candidate(F) and (policy=='all' or len(F)%2==0)
def challenge(F,w,policy='even'):
    K,changed,names,width,ok=data(F,policy)
    if not changed:return bytearray(w)
    a=Q.unmark(w)
    if a is None or not N.raw_verify(F,a):return bytearray()
    return Q.mark(tuple(a[j] for j in names))
def assignment(F,a,policy='even'):
    K,changed,names,width,ok=data(F,policy)
    if not changed:return bytearray(a)
    v=Q.unmark(a);assert v is not None and N.raw_verify(K,v)
    w=[0]*width
    for i,b in zip(names,v):w[i]=b
    return Q.mark(w)
def val(F,w):
    v=Q.unmark(w);return v is not None and N.raw_verify(F,v)
if __name__=='__main__':
    rng=random.Random(2180)
    pool=[(),((),),(((0,1),),),(((1,1),),),(((2,1),),),(((0,0),(0,1)),)]
    for _ in range(150):
        pool.append(tuple(tuple((rng.randrange(4),rng.randrange(2)) for _ in range(rng.randrange(5))) for _ in range(rng.randrange(5))))
    legal=sorted(set(N.encode_formula(C) for C in pool))
    malformed=[(0,),(0,0,0),(1,1,1),(0,0,0,0,1,0,1,0,1)]
    total=reflect=lift=changed=refused=identity=0
    for policy in ('even','all'):
      for F in legal+malformed:
        C=parse_raw(F);K,ch,names,width,ok=data(F,policy);k=candidate(F)
        assert candidate(k)==k
        assert ch==(k!=F and receipt(F,k,policy))
        assert data(K,policy)[0]==K
        total+=1;changed+=ch
        refused+=k!=F and not ok;identity+=not ch
        samples=[bytearray(),Q.mark((0,)*max(0,width-1)),Q.mark((1,)*(width+1))]
        samples.extend(Q.mark(a) for a in itertools.product((0,1),repeat=width))
        for w in samples:
            w2=challenge(F,w,policy)
            assert val(F,w)==val(K,w2)
            if not ch:assert w2==w
            reflect+=1
        widthK=1+max((j for c in (parse_raw(K) or ()) for j,b in c),default=-1)
        for a in itertools.product((0,1),repeat=widthK):
            a=Q.mark(a)
            if val(K,a):
                v=assignment(F,a,policy);assert val(F,v)
                if not ch:assert v==a
                lift+=1
    print('actual raw parser/synchronized maps',total,'changed',changed,'receipt refused changed',refused,'identity',identity,'validity reflections',reflect,'assignment lifts',lift)
