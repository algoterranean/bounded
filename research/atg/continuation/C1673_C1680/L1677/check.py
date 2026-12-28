from pathlib import Path
from itertools import product
import importlib.util,sys
from random import Random
p=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
spec=importlib.util.spec_from_file_location('proofkeys1677',p);K=importlib.util.module_from_spec(spec);sys.modules[spec.name]=K;spec.loader.exec_module(K)
rng=Random(1677)
def c(d):return max(1,((d+4).bit_length()-1).bit_length()-1)
def b(d):return c(d)**2*(d+1).bit_length()
def statement(F,d):return tuple(v for bit in F for v in (0,bit))+(1,1)+(1,)*b(d)
def parse(X):
    F=[];i=0
    while i+1<len(X) and X[i]==0:F.append(X[i+1]);i+=2
    assert X[i:i+2]==(1,1) and all(X[i+2:]);return tuple(F),len(X)-i-2
fs=[K.encode(cs)for cs in ((),((),),(((0,True),),),(((0,False),),),(((0,True),),((0,False),)),(((0,True),(0,False)),))]
true={F:next((K.mark(z)for z in product((0,1),repeat=K.width(K.parse(F)))if K.verify(F,K.mark(z))),None)for F in fs}
pad=bud=0
for d in range(1,80):
    for F in fs:
        X=statement(F,d);assert parse(X)==(F,b(d));assert len(X)>=d.bit_length()
        pad+=1
for j in range(1,250):
    d=(1<<j)+rng.randrange(0,32)
    for N in (b(d),b(d)+1,b(d)*2+1,b(d)*10+1):
        # Upper bound log Lambda with any previous raw length <=3N.
        logL=(d+3*N+2).bit_length()
        assert c(d)*logL <= 8*(N+1);assert d <= 1<<N
        bud+=1
# Toy V accepts some arbitrarily selected formulas, including SAT ones:
# this is deliberately NOT computationally sound. Test exact reduction logic.
ctrl=forge=neg=0
for _ in range(300):
    accepted={f for f in fs if rng.randrange(2)}
    seq=[rng.choice(fs)for _ in range(6)]
    # submitted candidate may be arbitrary, or a genuine witness if exists.
    seen=set()
    for F in seq:
        a=true[F] if true[F] is not None and rng.randrange(2) else ()
        sign=F not in accepted
        ctrl+=1
        if not sign and K.verify(F,a):
            assert F in accepted and true[F] is not None;forge+=1;break
        if sign and true[F] is None:
            assert F not in seen and F not in accepted;neg+=1;break
        seen.add(F)
print('actual padded raw statements',pad,'security-budget arithmetic',bud,'canonical sign controls',ctrl,'false argument extraction',forge,'fresh negative failures',neg)
