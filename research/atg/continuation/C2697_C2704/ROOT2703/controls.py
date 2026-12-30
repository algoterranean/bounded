from pathlib import Path
import runpy,itertools
old=Path(__file__).resolve().parents[2]/'C2689_C2696/ROOT2695/controls.py'
x=runpy.run_path(str(old))
raw=x['raw'];family=x['family'];Q=x['Q'];lift=x['lift_tail'];project=x['project_tail']
rows=[[[1]], [[1],[-1]], [[-1]], [[1],[-2]], [[1]]]
witnesses=[[1],None,[0],[1,0],[1]]
count=0;conflicts=0
for mask in itertools.product([False,True],repeat=len(rows)):
    if any(b and w is None for b,w in zip(mask,witnesses)):continue
    missing=[i for i,b in enumerate(mask) if not b]
    rs=[rows[i] for i in missing]
    if not rs:continue
    F=raw(rs[0] if len(rs)==1 else family(rs))
    for j,i in enumerate(missing):
        w=witnesses[i]
        if w is None:continue
        a=w if len(rs)==1 else lift(rs,j,w)
        assert Q.val(F,Q.mark(a))
        k,b=(0,a) if len(rs)==1 else project(rs,a)
        assert k==j and Q.val(raw(rs[k]),Q.mark(b))
        conflicts+=1
    count+=1
print('actual literal mask profiles',count,'actual missed-row residual lift/projection',conflicts)

def diagonal(A,N):
    k=0;out=[];calls=0
    for n in range(N):
        hit=False
        for i in range(k):
            calls+=1
            if A(i,n):hit=True;break
        if not hit:
            assert all(not A(i,n) for i in range(k));out.append(n);k+=1
    assert all(sum(A(i,n) for n in out)<=i+1 for i in range(12))
    return out,calls
A=lambda i,n: i==n
B=lambda i,n:(n+1)%2**(i+1)==2**i
C=lambda i,n:i<2 and n%2==i
for A0 in [A,B,C]:
    r,c=diagonal(A0,2048)
    print('uniform support finite scan selected',len(r),'tests',c,'first selected',r[:12])
    if A0 is C:assert len(r)<=2
