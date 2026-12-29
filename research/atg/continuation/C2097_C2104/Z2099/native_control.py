from solve import *
from itertools import product
import importlib.util
base=here.parents[1]
sys.path.insert(0,str(base/'C2009_C2016/D2010'))
import sparse_source as S
N=S.N
P,q,R=S.compile_source(('start',),S.sparse_step)
def raw(C):return tuple(tuple((abs(x)-1,int(x>0)) for x in c) for c in C)
def signed(C):return [tuple((v+1) if b else -(v+1) for v,b in c) for c in C]
# Genuine raw no-source-metadata solver on physically emitted D2010 target.
forbidden=[0,1,3,6,8,10,13,15]
fixtures=[
 [(1,2),(-1,2),(-1,-2),(1,-2)],
 [(1,2),(-1,2),(3,-2),(-3,2)],
 [(1,2,3),(-1,-2,3),(1,-2,-3),(-1,2,-3)],
 # 4 coordinates, 8 clauses, high repeated occurrence width.
 [tuple((j+1)*(1 if not(z>>j&1) else -1) for j in range(4)) for z in forbidden]
]
fixtures.append([tuple((4*g+j+1)*(1 if not(z>>j&1) else -1) for j in range(4)) for g in range(3) for z in forbidden])
for j,C in enumerate(fixtures):
    F=N.encode_formula(raw(C));K,t=S.native(P,F)
    K=tuple(K);D=S.rawparse(K)
    assert D==S.spec(raw(C))[0]
    n=S.width(D);z,w,st=solve(signed(D),n,cap=16,k0=6)
    truth=any(N.raw_verify(F,w0) for w0 in product((0,1),repeat=S.width(raw(C))))
    assert z==('yes' if truth else 'no')
    if z=='yes':
        assert N.raw_verify(K,w)
        old=S.backward(raw(C),w)
        assert N.raw_verify(F,old)
    print('actual D2010 raw case',j,'original width',S.width(raw(C)),'emitted width',n,'physical steps',t,'raw bits',len(K),'status',z,'preprocessing stats',st,flush=True)
