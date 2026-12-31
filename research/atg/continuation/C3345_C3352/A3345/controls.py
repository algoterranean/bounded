from rect import *
from random import Random
from types import SimpleNamespace
from pathlib import Path
import sys
print('fixed wrapper grammar',S,'closed physical static rows',static_closure())
class Tiny:
    q0=1;START=('s',)
    def encode_core(self,z):assert z==self.START;return 0
    def decode_core(self,i):return self.START if i==0 else None
    def step(self,z,a,w,v):return YES,(w,v,1,1,1,0)
t=Rect(Tiny(),SimpleNamespace(core_count=lambda q:2))
E=t.wire();p=N.parse(E,2);assert p and p[0]==t.q
for i,r in enumerate(p[1]):
    assert r==t.row_number(i)
assert tuple(t.bit(i)for i in range(t.length))==E
print('full literal rectangular synthetic-core bytes',len(E),'all rows',len(p[1]),'all bits',t.length)
# Real source controls imported only after the exact query grammar module is ready.
sys.path.insert(0,str(R/'C3345_C3352/D3348'))
import indexed_kernel as I
# Four actual old source codes. Row table depends on source IDs and genuine scans.
rnd=Random(3345); checks=bits=0
for q in (1,2,4):
    rows=tuple(N.Row(rnd.randrange(q+2),tuple(rnd.randrange(3)for _ in range(11)))for _ in range(972*q))
    E=N.serialize(rows,q,5)
    K=I.IndexedKernel(E)
    if not hasattr(K,'START'):K.START=I.START
    T=Rect(K,I)
    assert T.bit(0)==1 and T.bit(T.q)==0 and T.bit(T.length-1)==1
    for s in list(range(S))+[rnd.randrange(S,T.q)for _ in range(200)]:
        for a,w,v in ((0,0,0),(3,2,2),(rnd.randrange(4),rnd.randrange(3),rnd.randrange(3))):
            r=T.row(s,a,(w,v))
            assert T.decode_literal(s,a,(w,v))==r and r.dest<=T.q+1
            checks+=1;bits+=T.b+12
    print('actual old q',q,'rectangular target q',T.q,'marked literal length',T.length)
print('actual random-access literal row codec checks',checks,'paid row bits',bits)
# Execute actual physical native transitions decoded exclusively from the
# rectangular literal code bit function, caching each decoded row once.
from functools import lru_cache
def constant(sign):
    return N.serialize([N.Row(1 if sign else 2,tuple(w)+(1,)*6)
            for a,w in product(range(4),product(range(3),repeat=5))],1,5)
def residue(mod,yes_res):
    rs=[]
    for s,a,w in product(range(mod),range(4),product(range(3),repeat=5)):
        r=(N.Row(mod if s==yes_res else mod+1,tuple(w)+(1,)*6) if a==3 else
           N.Row((s+int(a in(1,2)))%mod,tuple(w)+(2,)+(1,)*5))
        rs.append(r)
    return N.serialize(rs,mod,5)
def run(E,F,want,valid):
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
    row=lru_cache(None)(T.decode_literal)
    M=N.Machine(F,2,T.q,row);calls=0
    while M.s<T.q and M.t<1000000:
        if T.decode(M.s)==('call_start',):
            calls+=1
            n=M.head[1];assert M.head[0]==0 and not any(M.tapes[0].values())
            child=[];i=n+1
            while M.tapes[1].get(i,0)!=2:child.append(M.tapes[1].get(i,0));i+=1
            expect=F+tuple(b for j,a in enumerate(want[:calls-1]) for b in N.encode_formula([[(j,bool(a))]]))+N.encode_formula([[(calls-1,False)]])
            assert tuple(child)==expect
        M.step()
    assert M.s==T.q and tuple(M.out)==tuple(want) and N.raw_verify(F,tuple(M.out))==valid
    print('actual rectangular code executed via decoded paid row bits',K.q0,T.q,T.length,'elapsed',M.t,'calls',calls,'witness',M.out,'Val',valid,'distinct decoded rows',row.cache_info().misses)
run(constant(True),N.encode_formula([[(0,False)]]),[0],True)
run(constant(False),N.encode_formula([[(0,True)]]),[1],True)
F=N.encode_formula([[(0,True),(1,True)],[(0,False),(1,True)]])
run(residue(4,(len(F)+15)%4),F,[0,1],True)
