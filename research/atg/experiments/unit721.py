#!/usr/bin/env python3
"""Independent literal v1 constant-state unit-CNF solver, exact clock."""
import itertools,sys,random
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,run,cnf,V
# Parser phase, sign (1=false,2=true where needed), pending triple prefix.
phases=[('open',0),('sign',0),('first',1),('first',2),('more',1),('more',2),('close',0)]
states=[('boot',),('rewind',),('output',)]+[(phase,sig,p) for phase,sig in phases for p in ('','0','1','00','01','10','11')]
ids={s:i for i,s in enumerate(states)};q=len(states)
def trans(s,i,a,b):
    state=states[s]
    def go(dest,aw=a,bw=b,inp=1,am=1,bm=1,out=0):
        return (ids[dest] if isinstance(dest,tuple) else dest,aw,bw,inp,am,bm,out)
    def reject():return go(q+1)
    if state==('boot',):
        return go(('open',0,''),bw=2,inp=2) if i==0 and a==0 and b==0 else reject()
    if state==('rewind',):
        if b==2:return go(('close',0,''))
        if b==1:return go(state,am=0,bm=0)
        return reject()
    if state==('output',):
        if b==0:return go(q)
        if b==1:return go(state,am=2,bm=2,out=2 if a==2 else 1)
        return reject()
    phase,sig,p=state
    if i==3:
        if phase=='open' and p=='' and b==2:return go(('output',),am=2,bm=2)
        return reject()
    if i not in (1,2):return reject()
    # Only origin B=2 exists after boot; a fresh visited positive cell must be marked.
    bw=1 if b==0 else b
    p+=str(i-1)
    if len(p)<3:return go((phase,sig,p),bw=bw,inp=2)
    tok=int(p,2)
    if phase=='open' and tok==0:return go(('sign',0,''),bw=bw,inp=2)
    if phase=='sign' and tok in (2,3):return go(('first',2 if tok==2 else 1,''),bw=bw,inp=2)
    if phase in ('first','more') and tok==4:return go(('more',sig,''),bw=bw,inp=2,am=2,bm=2)
    if phase=='more' and tok==5 and a in (0,sig) and b==1:
        return go(('rewind',),aw=sig,bw=bw,inp=2,am=0,bm=0)
    if phase=='close' and tok==1:return go(('open',0,''),bw=bw,inp=2)
    return reject()
E=table(q,trans)
assert read_table(E) is not None
def prefix_table(total,h):
    assert 1<=h and total>=h+q
    def tr(s,i,a,b):
        if s==0 and i==0 and a==b==0:return (h,a,b,2,1,1,0)
        if h<=s<h+q:
            if s==h:
                return (h+ids[('open',0,'')],a,2,1,1,1,0) if i in (1,2,3) and a==b==0 else (total+1,a,b,1,1,1,0)
            dest,*act=trans(s-h,i,a,b)
            return ((h+dest if dest<q else total+dest-q),*act)
        return (total+1,a,b,1,1,1,0)
    return table(total,tr)
def expected(ls):
    values={}
    for lit in ls:
        j=abs(lit);v=int(lit>0)
        if j in values and values[j]!=v:return None
        values[j]=v
    return ''.join(str(values.get(i,0)) for i in range(1,max(values,default=0)+1))
def one(ls):
    F=cnf([[lit] for lit in ls]); a=expected(ls)
    ok,out,t=run(E,F)
    if a is None:assert not ok
    else:
        assert ok and out==a and V(F,out)
        assert t==len(F)+3+sum(map(abs,ls))+len(a), (ls,len(F),t)
        assert t<=(len(F)+2)**2
    return len(F),t
if __name__=='__main__':
    tests=[[]]
    for j in (1,2,3,6,10,60,120,300):tests.extend([[j],[-j],[j,1,j],[-j,2,-j] if j!=2 else [-2,1,-2],[j,-j]])
    tests.extend(list(x) for x in itertools.product((1,-1,3,-3),repeat=2))
    for ls in tests:one(ls)
    EP=prefix_table(q+7,3)
    assert read_table(EP) is not None
    for ls in ([],[1],[-3,4,9],[300,-5,300]):
        F=cnf([[l] for l in ls]);a=expected(ls);ok,out,t=run(EP,F)
        assert ok and out==a and V(F,out) and t==len(F)+4+sum(map(abs,ls))+len(a) and t<=(len(F)+2)**2
    bad=['000','000001','000010101001','000010100101','111','0','000010100101010100101001']
    for F in bad:assert not run(E,F)[0]
    print(f'Z721 {q} states/{36*q} rows/{len(E)} raw code bits; {len(tests)} unit controls, {len(bad)} malformed/non-unit; 4 padded-prefix controls (empty exact deadline); exact success time n+3+Σj+m; original clock passed')
