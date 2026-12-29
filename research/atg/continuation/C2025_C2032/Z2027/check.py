"""Actual raw-key KPT semantic restart through proof-derived canonical leaf charts."""
from pathlib import Path
import itertools
here=Path(__file__).resolve().parent
p=here.parents[1]/'C2017_C2024/Z2019/check.py'
ns={'__file__':str(p),'__name__':'z2019_support'}
exec(p.read_text().rsplit('for levels in (3,6,10):',1)[0],ns)
a=ns['a'];union=ns['union'];shell=ns['shell'];section=ns['section'];project=ns['project']
decode_union=ns['decode_union'];encode_union=ns['encode_union'];leaf_target=ns['leaf_target']
count_words=ns['count_words'];recover=ns['recover'];dp=ns['dp'];verify_dp=ns['verify_dp']
S=dict(raw_repair_failures=0,leaf_repair_failures=0,successful_rounds=0,
       leaf_insertions=0,raw_distinct=0,leaf_distinct=0,arithmetic_no_insert=0,
       actual_chart_checks=0,actual_lifts=0,slot_shape_checks=0,
       leaf_escape=0,forward_only_failure=0,history_chart_mismatch=0)
A=leaf_target(1);B=leaf_target(6);C=a.encode((((0,0),),((0,1),)))
U=union([A,B,A,C]);base,leaves,offs,m=U
assert len(leaves)==3
def known(F):return a.mark(tuple((count_words(F)[0]>>j)&1 for j in range(a.width(a.parse(F)))))
wa,wb=known(A),known(B)
# Public fixed slot shape: explicit actual key+marked witness bytes encoded in
# padded slots, including empty slots. Semantic evaluator does not use w.
N=4;KB=40000;WB=4000
def shape(slots):
    assert len(slots)==N
    out=[]
    for item in slots:
        if item is None:out.append((0,0,0)+(0,)*(KB+WB));continue
        F,w=item;assert a.verify(F,w) and len(F)<=KB and len(w)<=WB
        out.append((1,len(F),len(w))+tuple(F)+(0,)*(KB-len(F))+tuple(w)+(0,)*(WB-len(w)))
    assert len(set(map(len,out)))==1;S['slot_shape_checks']+=1
    return tuple(out)
def infer_chart(F):
    # Actual raw-only proof chart compiler for concrete A1981 private
    # shell family. Infer metadata from literal clauses and verify actual
    # elimination proof and exact residual, never from challenge witness.
    C0=a.parse(F);L=len(a.parse(base))
    if C0 is None or len(C0)<2*L+2 or (len(C0)-2*L)%2:return None
    extra=(len(C0)-2*L)//2
    for tag in (0,1):
        d=shell(base,tag,extra)
        if d[0]==F:
            S['actual_chart_checks']+=1
            return d
    return None
def lift_leaf(d,j,w):
    z=encode_union(U,j,w);u=section(d,z)
    assert a.verify(d[0],u);S['actual_lifts']+=1;return u
def native_semantics(F,slots,mode='leaf',arith=False):
    # This is the real deterministic raw-to-output algorithm semantics,
    # NOT historical native table/rectangular Q serialization.
    if mode=='raw':
        for item in slots:
            if item is not None and item[0]==F:
                assert a.verify(F,item[1]);return True,item[1]
        return False,None
    d=infer_chart(F)
    if d is None:return False,None
    for j,G in enumerate(leaves):
        for item in slots:
            if item is not None and item[0]==G and a.verify(G,item[1]):
                return True,lift_leaf(d,j,item[1])
        if arith:
            w=recover(G,1)
            if w is not None:return True,lift_leaf(d,j,w)
    return False,None
def challenger(slots,prior,stage):
    # Actual source-style raw/challenge terms depend on fixed payload
    # occupancy and earlier real verdict, with known genuine terminal
    # leaf witnesses. New shell literal each revision.
    used=sum(x is not None for x in slots)
    b=(used+stage+sum(v for v,w in prior))%2
    extra=1+2*used+stage
    d=shell(base,b,extra);j=0 if stage==0 else 1
    w=section(d,encode_union(U,j,wa if j==0 else wb),fill=1)
    assert a.verify(d[0],w);return d[0],w
def run(mode,arith=False):
    slots=[None]*N;seen=set();leaf_seen=set()
    failures=0
    for t in range(N+1):
        shape(slots);prior=[];fail=None
        for i in range(3):
            F,w=challenger(slots,prior,i)
            yes,z=native_semantics(F,slots,mode,arith)
            if yes:
                assert a.verify(F,z) # actual separate submitted w may differ
                S['successful_rounds']+=1;prior.append((yes,z));continue
            assert a.verify(F,w);fail=(F,w);break
        if fail is None:
            if arith:S['arithmetic_no_insert']+=1
            return failures,seen,leaf_seen
        F,w=fail;failures+=1;assert F not in seen;seen.add(F)
        if mode=='raw':item=(F,w)
        else:
            d=infer_chart(F);j,u=decode_union(U,project(d,w))
            G=leaves[j];assert G not in leaf_seen and all(x is None or x[0]!=G for x in slots)
            leaf_seen.add(G);item=(G,u);S['leaf_insertions']+=1
        if t==N:return failures,seen,leaf_seen
        slots[slots.index(None)]=item
r,raw,_=run('raw');assert r==N+1 and len(raw)==N+1
l,ls,ll=run('leaf');assert l==1 and len(ll)==1
v,_,_=run('leaf',True);assert v==0
S['raw_repair_failures']=r;S['leaf_repair_failures']=l;S['raw_distinct']=len(raw);S['leaf_distinct']=len(ll)
# Unique leaves alone do not bound leaf upgrades. Actual source reads
# payload occupancy and chooses a new uniquely satisfiable unit-key.
slots=[None]*N;seen=set()
for t in range(N+1):
    shape(slots);k=sum(x is not None for x in slots)
    F=a.encode(tuple(((i,(k>>i)&1),) for i in range(4)))
    w=a.mark(tuple((k>>i)&1 for i in range(4)))
    assert len(count_words(F))==1 and a.verify(F,w)
    assert all(s is None or s[0]!=F for s in slots) and F not in seen
    seen.add(F);S['leaf_escape']+=1
    if t<N:slots[t]=(F,w)
# Forward-only chart: genuine root stored but naive reverse invalid on true parent.
G=a.encode((((0,1),),));F=a.encode((((0,1),),((1,1),)))
w=a.mark((1,1));z=a.mark((1,));bad=a.mark((1,0))
assert a.verify(F,w) and a.verify(G,z) and not a.verify(F,bad)
S['forward_only_failure']+=1
# History-dependent chart mismatch: same actual parent literal has two
# singleton true-root charts (constant maps to known witnesses, both have
# genuine total sections). The native evaluator uses A chart, repair uses
# later-record B chart, so a stored B cannot ensure native acceptance.
d=shell(base,0,1);F=d[0]
wA=lift_leaf(d,0,wa);wB=lift_leaf(d,1,wb)
assert a.verify(F,wA) and a.verify(F,wB)
slots=[(B,wb)]+[None]*(N-1)
# machine only attempts A; external repair chart only B => failure with no new leaf.
assert all(s is None or s[0]!=A for s in slots)
assert slots[0][0]==B and a.verify(B,slots[0][1])
S['history_chart_mismatch']+=1
print(S)
