"""Actual fixed literal finite palette and SAT self-reduction fixture."""
from pathlib import Path
import importlib.util,sys,itertools
P=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
s=importlib.util.spec_from_file_location("d1834fixture",P)
A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
def raw(cs):return A.enc(tuple(cs))
def extension(F,prefix):
    return raw(tuple(A.parse(F))+tuple(((i,b),) for i,b in enumerate(prefix)))
def search(run,F):
    w=[]
    for i in range(A.width(A.parse(F))):
        T=extension(F,tuple(w)+(0,));yes,t=run(T)
        assert t<=len(T)+1
        w.append(0 if yes else 1)
    return A.mark(tuple(w))
Fs=[raw((((0,1),),((0,0),(1,1)))),raw((((0,0),),((1,1),))),
    raw((((0,1),),)),raw((((0,1),),((0,0),))),raw(((),))]
# Exact finite fixture table contains every query on all possible prefixes.
table={}
for F in Fs:
    for i in range(1,A.width(A.parse(F))+1):
        for prefix in itertools.product((0,1),repeat=i):
            Q=extension(F,prefix)
            table[Q]=bool(A.allw(Q))
E,good,q=A.literal_lookup(tuple(table.items()))
Ebad,bad,qbad=A.literal_lookup(()) # defaults YES
tests=palette=rank=0
for F in Fs:
    answers=(search(bad,F),search(good,F))
    val=next((w for w in answers if A.verify(F,w)),None)
    assert (val is not None)==bool(A.allw(F));tests+=1
    if val is not None:
        assert A.verify(F,val);palette+=1
for ee,qq in ((E,q),(Ebad,qbad)):
    # Actual PaperI rank header bit count and literal fixed table length.
    b=A.N.width(qq);rankbits=(qq+2)*b
    assert rankbits>=qq+2
    assert len(ee)==qq+1+qq*972*(b+22)+1
    rank+=1
print(dict(fresh_actual_palette_searches=tests,verified_positive_outputs=palette,
           literal_rank_code_bound_checks=rank,fixed_good_table_inputs=len(table),
           finite_fixture_not_global_solver=True))
