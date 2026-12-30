"""Actual pre-first returning candidate cover through native sparse ancestry."""
from pathlib import Path
import sys,itertools
here=Path(__file__).resolve().parent
p=here.parents[1]/'C2065_C2072/Z2067/check.py'
ns={'__file__':str(p),'__name__':'z2067_support'}
exec(p.read_text().split('for _ in range(80):')[0],ns)
# nested imports occur before source controls; exact raw parser/cover.
a=ns['a'];cover=ns['cover'];raw_eval=ns['raw_eval'];wt=ns['wt']
sys.path.insert(0,str(here.parents[1]/'C2017_C2024/D2018'))
import transport as T
N=T.N;Q=T.Q;P=T.P
S=dict(native_pre_steps=0,first_rank=0,candidate_width=0,return_labels=0,
       verified_candidates=0,actual_core_coverage=0,nonreturn_escape=0,
       actual_forward_circuit=0,proof_rows=0,full_yes_packet=0,
       full_no_packet=0,first_local_no=0,uncovered_return_reject=0,full_cover_pops=0,projected_cover_pops=0,actual_wrapper_prefix=0,full_joint_dimension=0,projected_joint_dimension=0)
# Actual source C: pairwise clauses on four signed variables; all but
# at most one clause literal must be true. Actual native guard source
# computes normalized raw K before virtual target sign.
C=tuple(tuple((v,v%2) for v in ij) for ij in itertools.combinations(range(4),2))
raw0=N.encode_formula(C);src,sq,srows=T.compile_source(('guard_start',),T.guard_step)
res=T.src_run(src,raw0);assert res is not None
K,h,ok=res;K=tuple(K);assert ok and T.rawparse(K)==T.spec(C)[0]
S['native_pre_steps']=len(h)-1
# Marked first key exact historical parser. The 4 signed coordinates
# yield a high nominal source rank relative to cap1; candidate map is
# actual deterministic normalization forward.
Fm=Q.mark(K);F1=a.mark(K);assert a.parse(F1)==T.rawparse(K)
m=a.width(a.parse(F1));L=sum(map(len,C));assert m==2*L
S['candidate_width']=m
# Independently use actual prior high-rank section recognizer at cap1.
r=here.parents[1]/'C2049_C2056/A2053/check.py'
rr={'__file__':str(r),'__name__':'z2075_rank'}
exec(r.read_text().split('rng=random.Random(2053);')[0],rr)
st,_,rank,_=rr['section'](rr['raw'].mark(K),1);assert st=='reject'
S['first_rank']=rank
# Actual F2 with private guarded copies of each source clause, a return
# selector and unrelated noise bits. Its proof-derived core C is obtained
# by resolution on private guard variables, not assumed semantic.
n0=4;clauses=[];proof=[]
for i,c in enumerate(C):
    p=n0+i;k=len(clauses)
    clauses.extend((c+((p,0),),c+((p,1),)))
    proof.append((k,k+1,p,c))
sel=n0+len(C);off=sel+1;n=off+m
clauses.append(((sel,0),(sel,1)))
clauses.extend(((j,0),(j,1)) for j in range(off,n))
F2=a.encode(tuple(clauses));assert a.width(a.parse(F2))==n
for i,j,p,c in proof:
    A=set(clauses[i]);B=set(clauses[j]);assert (p,0) in A and (p,1) in B
    assert (A-{(p,0)})|(B-{(p,1)})==set(c);S['proof_rows']+=1
# Actual candidate evaluator from T.forward: copy fields, prefix-falsity
# ANDs on each original clause. On nonreturn branch emit irrelevant
# arbitrary noise bits instead, to show output cover must condition on it.
g=[]
def gate(op,i,j=0):
    v=n+len(g);g.append((op,i,j));return v
def NOT(x):return gate('not',x)
def AND(x,y):return gate('and',x,y)
def OR(x,y):return NOT(AND(NOT(x),NOT(y)))
copies=[];aux=[]
for c in C:
    prev=None
    for v,b in c:
        copies.append(v);bad=v if b==0 else NOT(v)
        prev=bad if prev is None else AND(prev,bad);aux.append(prev)
goodout=tuple(copies+aux);assert len(goodout)==m
out=tuple(OR(AND(sel,x),AND(NOT(sel),off+j)) for j,x in enumerate(goodout))
S['full_joint_dimension']=n+sum(op=='and' for op,i,j in g)
# Conditioned first-return branch: actual proof-derived source clauses C
# and selector true, no hidden actual second witness. This is a cover
# computation over symbolic second witness bits.
F2_ret=a.encode(tuple(clauses)+tuple(C)+(((sel,1),),))
# Genuine return candidate coverage independently from all small source
# complete assignments; private/noise arbitrary samples, not enumerated.
expected=set()
for b in itertools.product((0,1),repeat=n0):
    if not N.raw_verify(raw0,b):continue
    for fill in (0,1):
        v=tuple(b)+(fill,)*len(C)+(1,)+(fill,)*m
        assert a.verify(F2,a.mark(v)) and a.verify(F2_ret,a.mark(v))
        q=raw_eval(n,g,out,idx:=sum(t<<j for j,t in enumerate(v)))
        z=T.forward(C,b);assert q==z and N.raw_verify(K,z)
        expected.add(sum(t<<j for j,t in enumerate(z)));S['actual_forward_circuit']+=1
assert len(expected)==5
# A cheap source-derived projected cover. Can stop on small candidate
# image even if the private/noise factors or source gates unresolved.
palette,vis=cover(n,g,out,F2_ret,1,32,16)
assert palette is not None and expected<=palette
S['return_labels']=len(palette);S['full_cover_pops']=vis
candidates=[x for x in sorted(palette) if a.verify(F1,wt(x,m))]
assert set(candidates)==expected;S['verified_candidates']=len(candidates);S['actual_core_coverage']=len(expected)
# Stronger proof-backed forward projection: for return selector=true
# candidate ignores all private/noise fields, and actual second Val
# implies C by checked resolution. No reverse section of F2 needed.
sg=[]
def sg_gate(op,i,j=0):
    v=n0+len(sg);sg.append((op,i,j));return v
sc=[];sa=[]
for cl in C:
    prev=None
    for v,b in cl:
        sc.append(v);bad=v if b==0 else sg_gate('not',v)
        prev=bad if prev is None else sg_gate('and',prev,bad);sa.append(prev)
sout=tuple(sc+sa);FG=a.encode(C)
S['projected_joint_dimension']=n0+sum(op=='and' for op,i,j in sg)
p2,v2=cover(n0,sg,sout,FG,1,32,16);assert p2 is not None and expected<=p2
assert {x for x in p2 if a.verify(F1,wt(x,m))}==expected
S['projected_cover_pops']=v2
# Actual physical wrapper prefix before any virtual target sign,
# recovering the exact same normalized K from genuine tape bytes.
q0=1;rows0=tuple(N.Row(q0+1,(1,1,1,1,1,1,1,1,1,1,1)) for _ in range(972))
E0=N.serialize(rows0,q0,5);u0=Q.mark((1,));SS,CC,wire,up=T.prepare(E0,u0)
MM=N.Machine(raw0,5,CC.q,CC.literal_row)
while CC.states[MM.s][0]!='read1':
    MM.step();assert MM.s<CC.q
tape0=MM.tapes[0];tail=max(tape0)
KK=tuple(tape0[i+1]-1 for i in range(2,tail-1,2));assert KK==K
S['actual_wrapper_prefix']=MM.t
# Without conditioning on return, noise output yields a huge image,
# so the same small palette cap necessarily escapes.
r,vis2=cover(n,g,out,F2,1,8,16)
assert r is None;S['nonreturn_escape']+=1
# Actual full native YES/NO Q control (semantic menu compiler not a
# universal self-specialized native program).
def rows_for(always_yes):
    q=1 if always_yes else 2;rows=[]
    for state in range(q):
        for a0,w in itertools.product(range(4),itertools.product(range(3),repeat=5)):
            if always_yes:dest=q;acts=tuple(w)+(1,)*6
            elif state==0:dest=1;acts=tuple(w)+(2,)+(1,)*5
            else:dest=q if a0==3 else q+1;acts=tuple(w)+(1,)*6
            rows.append(N.Row(dest,acts))
    return q,tuple(rows)
def packet(E,q,rows,F,z):
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);tr=[P.snap(M)]
    while M.s<q:M.step();tr.append(P.snap(M))
    cert=P.build(E,F,tr,1,z);return Q.packet(cert),cert.yes
candidate=tuple((candidates[0]>>j)&1 for j in range(m));u=Q.mark((1,));w1=Q.mark(())
q,rows=rows_for(True);E=N.serialize(rows,q,5);p,yes=packet(E,q,rows,K,candidate)
assert yes and Q.qcheck(E,u,Fm,w1,p) and Q.qcheck(E,u,Fm,Q.mark(candidate),p)
S['full_yes_packet']=len(p)
q,rows=rows_for(False);E=N.serialize(rows,q,5);p,yes=packet(E,q,rows,K,())
assert not yes and Q.qcheck(E,u,Fm,w1,p)
assert not Q.qcheck(E,u,Fm,Q.mark(candidate),p)
S['full_no_packet']=len(p);S['first_local_no']=1;S['uncovered_return_reject']=1
print(S)
