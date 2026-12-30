"""Arbitrary raw bitstrings: compare physical validator to independent actual parser;
valid random formulas get actual guarded sparse native output and exact Val maps."""
from transport import *
from sparse_pipeline import spec
r=random.Random(2018);S,q,rows=compile_source(('guard_start',),guard_step)
# independently parse legal old raw syntax; width parser in sparse_source requires same actual grammar.
def legal(F):
    try:rawparse(F);return True
    except (AssertionError,IndexError):return False
# rawparse in sparse_source loops over 3-bit tokens; compare short all binary words.
allwords=0;actual=0;invalid=0;valid=0;steps=0
for n in range(10):
    for F in itertools.product((0,1),repeat=n):
        expected=legal(F);g=guard_raw(F)
        assert g==expected;allwords+=1
        if n<=7 or r.randrange(4)==0:
            rr=src_run(S,F);assert rr is not None
            K,h,ok=rr;assert ok==expected;actual+=1;steps+=len(h)-1
            if ok:assert rawparse(K)==spec(rawparse(F))[0];valid+=1
            else:invalid+=1
for _ in range(60):
    n=r.randrange(1,5);C=[]
    for i in range(r.randrange(0,6)):
        C.append(tuple((r.randrange(n),r.randrange(2)) for j in range(r.randrange(0,5))))
    F=N.encode_formula(C);rr=src_run(S,F);assert rr is not None
    K,h,ok=rr;assert ok and rawparse(K)==spec(C)[0];valid+=1;actual+=1;steps+=len(h)-1
    for w in itertools.product((0,1),repeat=width(C)):
        assert N.raw_verify(F,w)==N.raw_verify(K,forward(C,w))
print('raw grammar comparisons',allwords,'actual guarded literal cases',actual,'valid sparse outputs',valid,'malformed physical NO',invalid,'actual physical source steps',steps,'guarded source states',q)
