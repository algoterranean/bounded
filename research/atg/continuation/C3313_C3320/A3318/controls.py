from core import *
from lazy import Reduction
from seed import target_refutation
# Native exact small full proof ancestry against materialized literal rank CNF.
for t in [(1,0,0,1),(0,1,1,0)]:
 R=Reduction(t,(2,2,1),1,0b11);O=Dense(t,(2,2,1),1)
 p=target_refutation(tuple(R.raw)+(1,),R);T,e,I,S=ancestry(O,p)
 assert not T.get(e)
 print('actual complete target proof ancestry',len(I),len(S),'total original rows',O.q,flush=True)
# Real minimally UNSAT source with three clause occurrences.
cs=[[(0,1),(1,1)],[(0,0)],[(1,0)]]
raw=U.N.encode_formula(cs);F=U.S.Raw.parse_raw(tuple(raw)+(1,));n,Dag=U.dag(raw);R=U.ST.compile_system(Dag.eqs);O=Dense(R.T,R.dim,R.k)
own=owners(F,R,Dag);print('actual source clause owner cell/row',[(c,O.unit(c))for _,_,c in own],flush=True)
for idx in range(len(F)):
 x=next(x for x in itertools.product((0,1),repeat=n)if all(any(x[abs(l)-1]==(l>0)for l in C)==(i!=idx)for i,C in enumerate(F)))
 terms,bad=altered(F,Dag,R,own,x);assert bad==[own[idx][2]]
 V=Values(O,terms)
 assert all(V.holds(O.row(O.unit(cell))[0])==(j!=idx)for j,(_,_,cell)in enumerate(own))
 # Actual target prefix using the other two owner unit occurrences, extension and resolution.
 other=[O.unit(cell)for j,(_,_,cell)in enumerate(own)if j!=idx]
 a,b=[next(iter(O.row(i)[0]))for i in other];z=O.n+1;q=O.q
 p=encode_proof([('e',z,a,b),('s',q+2,other[0],-a,{z,-b}),('s',q+3,other[1],-b,{z})],q+4)
 assert core_indices(O,p,own,False)[0]==set(range(len(F)))-{idx}
 assert V.proof(O,p)==2
 print('actual omitted clause',idx,'assignment',x,'full k-slot CP defect cell',bad[0],'target prefix bits',len(p),'actual used units true',2,'all other dense tensor cells exact',len(R.T)-1,flush=True)
# General assignment may violate >1 original clause: repeat source with explicit contradictory units and duplicate source occurrence.
cs=[[(0,1)],[(0,1)],[(0,0)]]
raw=U.N.encode_formula(cs);F=U.S.Raw.parse_raw(tuple(raw)+(1,));n,Dag=U.dag(raw);R=U.ST.compile_system(Dag.eqs);own=owners(F,R,Dag)
for x in [(0,),(1,)]:
 terms,bad=altered(F,Dag,R,own,x)
 print('actual duplicate clause owners',x,'defect count',len(bad),'distinct cell ids',len(set(bad)),flush=True)
from slice import *
cs=[[(0,1),(1,1)],[(0,0)],[(1,0)]]
Fraw=U.N.encode_formula(cs);C=U.S.Raw.parse_raw(tuple(Fraw)+(1,));n,Dag=U.dag(Fraw);R=U.ST.compile_system(Dag.eqs);O=Dense(R.T,R.dim,R.k);own=owners(C,R,Dag)
# Only clause owner 1 and2 in final ancestry. Include an actual omitted owner
# gate row in retained ancestor, plus an unused proof row using omitted unit.
other=[O.unit(own[i][2])for i in (1,2)];om=O.unit(own[0][2]);g=2+own[0][2]*O.Q;A=O.row(g)[0]
u,v=[next(iter(O.row(i)[0]))for i in other];z=O.n+1;q=O.q
# derive z and weaken to z OR a gate-row literal, using gate row as a separate
# non-dead extension input; extension definition must not force omitted unit.
p=[('w',om,O.row(om)[0]),('e',z,u,v),('s',q+3,other[0],-u,{z,-v}),('s',q+4,other[1],-v,{z})]
# use omitted cell gate row as actual weakening ancestor? add extension on
# one gate variable and retain a tautology of that variable in terminal.
l=next(iter(A));zz=z+1;p.append(('e',zz,z,l));p.append(('w',g,A|{zz}))
# terminal is z; last gate weaken is dead; force actual other-cell gate
# mention in terminal via weakening of z (no output unit requested).
p.append(('w',q+5,{z,l}))
word=encode_proof(p,q+10);T,end,I,S=ancestry(O,word,False)
assert core_indices(O,word,own,False)[0]=={1,2}
sliced=slice_proof(O,word,False);L=CoreLift(Fraw,{1,2})
out=convert(O,L,sliced,False);assert out and own[0][2] in L.cells
assert om not in out[1].used and L.Fraw!=tuple(Fraw)+(1,)
Q=State(L.Fraw);rs,end=decode(out[0])
for row in rs:Q.emit(row)
assert Q.db==L.P.db and Q.db[end]==L.P.db[out[2]]
print('actual ancestry slicing and core lift',len(word),len(sliced),'source original/core bits',len(Fraw)+1,len(L.Fraw),'checked source seed bits',len(out[0]),'omitted owner gate touched',own[0][2] in L.cells,'omitted unit absent',om not in out[1].used,flush=True)
