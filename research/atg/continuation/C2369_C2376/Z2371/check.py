from catalog import *
from itertools import product
# Prefix density exact; unused tail never matters.
for L in range(3,9):
    for p,t in [(neg(),('N',None)),(pos(0),('Y',0)),(pos(1),('Y',1))]:
        cnt=sum(decode(s)==t for s in product((0,1),repeat=L))
        assert cnt==2**(L-len(p))
print('exact distinct prefix-slot controls',18)
F1=enc([[(0,1)]])
F0=enc([[(0,0)]])
Fn=enc([[]])
# old fixed generators and witness routines on concrete X.
def key(F):return lambda X:tuple(Q.unmark(F))
g=[key(F1),key(F1),key(Fn),key(F0)]
h=[lambda X:(1-X[0],),lambda X:(X[0],)]
X=(1,0,1,0,1,1);L=len(X);prefixes=(pos(0),pos(1),neg(),pos(0))
bits=0;complete=0;codes=[]
for tailbit in (0,1):
    a=sum((slot(p,L,(tailbit,)*(L-len(p))) for p in prefixes),())
    E=compile_catalog(X,a,L,g,h);codes.append(E[0])
    actual=[]
    for F,w,i in ((F1,(1,),1),(Fn,None,2),(F0,(0,),3)):
        z,got,stop,T=run(E,F,full=True)
        assert (got,stop)==(w,i)
        bits+=len(z);complete+=1;actual.append((stop,T))
    print('actual random reserved catalog terminals',tailbit,actual)
assert codes[0]!=codes[1]
# Slot reads own sign: raw is SAT exactly when negative prescribed.
# This defeats the naive bit-label strategy for a newly generated key only.
for bit in (0,1):
    a=slot(neg() if bit==0 else pos(0),L,(0,)*(L-(1 if bit==0 else 2)))
    F=F1 if bit==0 else Fn
    E=compile_catalog(X,a,L,[key(F)],[lambda X:(1,)])
    z,w,stop,T=run(E,F)
    if bit==0:
        assert not Q.qcheck(E[0],E[2],F,Q.mark((1,)),z,E[1])
    else:assert not Q.val(F,Q.mark((1,))) and w is None
    bits+=len(z);complete+=1
print('genuine historical Q',complete,'bits',bits,'one actual self-sign negative rejects valid challenge')

# Genuine random new-key escape: F(a) has one forcing unit clause per bit.
def force(a):return enc([[(i,b)] for i,b in enumerate(a)])
vs=list(product((0,1),repeat=4));raws=[tuple(Q.unmark(force(a))) for a in vs]
assert len(set(raws))==16
for a in vs:
    F=force(a)
    for w in vs:assert Q.val(F,Q.mark(w))==(a==w)
g=[key(force(vs[0])),key(force(vs[-1]))]
assert sum(tuple(Q.unmark(force(a))) in [f(X) for f in g] for a in vs)==2
a=(0,1,0,1);F=force(a);C=compile_catalog(X,a,2,g,[])
z,w,stop,T=run(C,F)
assert w is None and stop==2 and Q.val(F,Q.mark(a))
assert not Q.qcheck(C[0],C[2],F,Q.mark(a),z,C[1])
print('fresh forcing raw',len(vs),'injective; actual Val',len(vs)**2,'two old-key collisions; actual new-key rejected Q',len(z),'steps',T)
