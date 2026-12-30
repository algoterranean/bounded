"""Unguarded mixed-interface affine components; genuine historical ER/EF proof."""
from pathlib import Path
import sys,itertools
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2537_C2544/R2537'),str(base/'C2537_C2544/D2538'),str(base/'C2009_C2016/G2012'),str(base/'recovery_20261230/R')]
import native_prefix as R
import ef_signed as E
import outer as V
from er_charge import Arith,Tree,node,fold,flatten,sorted_fold
class Unguarded(Arith):
    def prove(self,c): return self.E.rup(tuple(c))
def canon(c):return tuple(sorted(set(c)))
def raw(rows):return R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in rows])
def sat(rows,env):return all(any(bool(env[abs(l)])==(l>0) for l in c) for c in rows)
def component(p,start,n=3,b=0):
    # oriented cycle edges; all charges zero except vertex0 b. Two public bits
    # x,y at vertex0. Original component has no guard and is satisfiable.
    graph=[(0,1)] if n==2 else [(i,(i+1)%n) for i in range(n)]
    w=(p-1).bit_length()
    groups={0:(1,),1:(2,)}
    for i,e in enumerate(graph):groups[i+2]=tuple(range(start+i*w,start+(i+1)*w))
    rows=[];clauses=[]
    for i,e in enumerate(graph):
        bits=groups[i+2]
        for a in itertools.product((0,1),repeat=w):
            if sum(v<<j for j,v in enumerate(a))>=p:clauses.append(tuple(-q if v else q for q,v in zip(bits,a)))
    for v in range(n):
        terms=[(i+2,1 if e[0]==v else p-1) for i,e in enumerate(graph) if v in e]
        if v==0:terms += [(0,1),(1,1)]
        rhs=b if v==0 else 0
        local=sorted({q for i,c in terms for q in groups[i]})
        for a in itertools.product((0,1),repeat=len(local)):
            env=dict(zip(local,a))
            vals={i:sum(env[q]<<j for j,q in enumerate(groups[i])) for i,_ in terms}
            if any(vals[i]>=p for i,_ in terms) or sum(c*vals[i] for i,c in terms)%p!=rhs:
                clauses.append(tuple(-q if z else q for q,z in zip(local,a)))
        rows.append((terms,rhs,local))
    return p,groups,rows,list(map(canon,clauses)),start+len(graph)*w,b
def prove_component(er,comp):
    p,groups,rows,cnf,end,b=comp
    A=Unguarded(er,p,0); vec={}
    for i,rawbits in groups.items():
        bits=rawbits+tuple(er.false for _ in range(A.width-len(rawbits)))
        vec[i]=A.from_bits(bits,range(2) if i<2 else range(p),rawbits)
    def leaf(i):return Tree(vec[i],((i,),))
    trees=[]
    for terms,rhs,local in rows:
        t=fold(A,[leaf(i) for i,c in terms for _ in range(c)])
        A.value(t.value,rhs,local);trees.append(t)
    whole=fold(A,trees)
    A.value(whole.value,b)
    flat,fl=flatten(A,whole);sorted_tree=sorted_fold(A,flat[:])
    groups2=[leaf(0),leaf(1)]
    for i in sorted(groups):
        if i<2:continue
        block=fold(A,[leaf(i) for _ in range(p)])
        A.value(block.value,0,groups[i]);groups2.append(block)
    grouped=fold(A,groups2)
    flat2,fl2=flatten(A,grouped)
    assert tuple(q.leaves for q in flat2)==tuple(sorted(q.leaves for q in flat))
    A.equiv(sorted_tree.value,fl2.value,[sorted_tree.value])
    A.equiv(whole.value,grouped.value,[grouped.value])
    learned=[]
    for x,y in itertools.product((0,1),repeat=2):
        if (x+y)%p!=b:
            c=(1 if x==0 else -1,2 if y==0 else -2)
            er.rup(c);learned.append(c)
    return learned
A=component(2,3,n=2,b=0); B=component(3,A[4],n=2,b=1)
m=B[4]-1
# Original actual raw projection exhaustive: each component separately
# satisfiable iff the indicated interface equation, never pre-unsat.
proj=0;pos=0
for comp in (A,B):
    p,groups,rows,cnf,end,b=comp
    width=max(abs(l) for c in cnf for l in c);F=raw(cnf)
    private=sorted(q for i,bs in groups.items() if i>=2 for q in bs)
    for x,y in itertools.product((0,1),repeat=2):
        found=False
        for zs in itertools.product((0,1),repeat=len(private)):
            env={i:0 for i in range(1,width+1)};env.update({1:x,2:y});env.update(zip(private,zs))
            yes=V.val(F,V.mark(tuple(env[i] for i in range(1,width+1))))
            assert yes==sat(cnf,env)
            found|=yes;proj+=1
        assert found==((x+y)%p==b);pos+=int(found)
# Independently confirm arithmetic producer emits interface consequences
# from EACH component alone (no clauses of the other place used).
for comp in (A,B):
    local=R.ER(comp[3],m)
    learnt=prove_component(local,comp)
    assert len(learnt)==2
# Actual whole original CNF, no guard or new assumptions.
rows=A[3]+B[3];er=R.ER(rows,m)
l2=prove_component(er,A);l3=prove_component(er,B)
assert set(l2+l3)=={(x,y) for x in (1,-1) for y in (2,-2)}
er.rup((1,));er.rup((-1,));er.rup(())
records,end=R.expand(er,er.idx[()])
proof=R.encode_proof(records,end);F=raw(rows)
assert R.check_er_native(F,proof)
ef=E.convert(F,proof);assert E.check_ef(F,ef) and not E.check_ef(F,ef[:-1])
print(f'{proj} actual raw component assignments, {pos} satisfiable interface rows; both unguarded components local proofs independently generated; original raw {len(F)} bits, native ER {len(proof)} bits/{len(records)} records, EF {len(ef)} bits; tamper rejected.')
