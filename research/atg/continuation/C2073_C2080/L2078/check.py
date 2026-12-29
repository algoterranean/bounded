"""Finite complete-NO log extraction controls with genuine raw syntax and Val."""
from pathlib import Path
import importlib.util,sys,itertools
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw2078',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
F=[raw.encode((((i,1),),)) for i in range(5)]
W=[raw.mark(tuple(1 for _ in range(i+1))) for i in range(5)]
bad=[raw.mark(tuple(0 for _ in range(i+1))) for i in range(5)]
F.append(raw.encode((((0,1),),((0,0),)))) # fixed contradictory legal raw
for i in range(5):assert raw.verify(F[i],W[i]) and not raw.verify(F[i],bad[i])
assert not any(raw.verify(F[5],raw.mark((b,))) for b in (0,1))
D=('dummy',0,0,())
counts=dict(descriptors=0,runs=0,full_no=0,partial=0,yes=0,log_checks=0,
            fresh_valid_negative=0,contradiction_no=0,recursive=0)
def P(desc,i,prior):
    delta=sum(a[1]+a[2]+1 for a in prior if a[0]=='yes')
    return (desc[i]+delta)%12
def run(desc,target,upper=None):
    prior=[]; log=[]
    for i in range(len(desc)):
        if upper is not None:assert i<=upper
        req=P(desc,i,prior)
        if req==11:return ('partial',0,0,tuple(log))
        if req==10:
            prior.append(D);continue
        f=req%5; w=W[f] if req<5 else bad[f]
        if not raw.verify(F[f],w):
            prior.append(D);continue
        log.append(f)
        if F[f]==F[target]:return ('yes',i,f,tuple(log))
        counts['recursive']+=1
        ans=run(desc,f,i)
        assert ans[0]=='yes' and ans[1]<=i and ans[2]==f
        prior.append(ans)
    return ('no',len(desc),target,tuple(log))
for r in range(1,4):
    for desc in itertools.product(range(12),repeat=r):
        results=[run(desc,t) for t in range(6)]
        ys=[i for i,a in enumerate(results) if a[0]=='yes']
        nos=[a for a in results if a[0]=='no']
        for tag,i,f,L in results:
            if tag=='yes':counts['yes']+=1
            elif tag=='partial':counts['partial']+=1
            else:
                counts['full_no']+=1
                assert i==r and len(L)<=r and all(y in L for y in ys)
                assert all(a[3]==L for a in nos)
                counts['log_checks']+=len(ys)+1
                fresh=next(j for j in range(r+1) if j not in L)
                assert raw.verify(F[fresh],W[fresh])
                assert results[fresh][0]=='no'
                counts['fresh_valid_negative']+=1
        counts['contradiction_no']+=results[5][0]=='no'
        counts['descriptors']+=1;counts['runs']+=len(F)
print(counts)
