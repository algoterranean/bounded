"""Finite descriptor/replay support controls with genuine marked raw Val."""
from pathlib import Path
import importlib.util,sys,itertools
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw2070',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
F=[raw.encode((((i,1),),)) for i in range(5)]
W=[raw.mark(tuple(1 for _ in range(i+1))) for i in range(5)]
bad=[raw.mark(tuple(0 for _ in range(i+1))) for i in range(5)]
assert len(set(F))==len(F)
for i in range(len(F)):assert raw.verify(F[i],W[i]) and not raw.verify(F[i],bad[i])
# P's input: stage + earlier framed reply values. No access to target.
# 0..4 valid, 5..9 invalid, 10 safety dummy, 11 partial-dialogue stop.
def P(desc,i,prior):
    delta=sum((a[1]+a[2]+1) for a in prior if a[0]=='yes')
    return (desc[i]+delta)%12
D=('dummy',0,0)
counts=dict(descriptors=0,runs=0,yes=0,invalid=0,safety=0,partial=0,recursive=0,roster_missing=0)
def run(desc,target,upper=None):
    prior=[]
    for i in range(len(desc)):
        if upper is not None: assert i<=upper
        req=P(desc,i,prior)
        if req==11:
            counts['partial']+=1
            return ('partial',0,0)
        if req==10:
            counts['safety']+=1
            prior.append(D);continue
        f=req%5; w=W[f] if req<5 else bad[f]
        if not raw.verify(F[f],w):
            counts['invalid']+=1
            prior.append(D);continue
        if F[f]==F[target]:
            return ('yes',i,f)
        counts['recursive']+=1
        ans=run(desc,f,i)
        assert ans[0]=='yes' and ans[1]<=i and ans[2]==f
        prior.append(ans)
    return ('no',0,0)
for r in range(1,4):
    for desc in itertools.product(range(12),repeat=r):
        outcomes=[run(desc,t) for t in range(5)]
        ys=[i for i,x in enumerate(outcomes) if x[0]=='yes']
        assert len(ys)<=r
        assert any(outcomes[i][0]!='yes' for i in range(r+1))
        counts['descriptors']+=1;counts['runs']+=5;counts['yes']+=len(ys);counts['roster_missing']+=1
print(counts)
