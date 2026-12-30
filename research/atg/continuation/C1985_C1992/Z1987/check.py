"""Actual proof-conditioned affine coset solver on decoder gates and raw CNFs."""
from pathlib import Path
import random,itertools
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1977_C1984/Z1979/check.py'
ns={'__file__':str(p),'__name__':'z1979_support'}
exec(p.read_text().split('for _ in range(100):')[0],ns)
a=ns['a'];solve=ns['solve'];ev=ns['ev'];dot=ns['dot'];basis=ns['basis'];raw_eval=ns['raw_eval'];chart=ns['chart'];rng=random.Random(1987)
S=dict(cases=0,affine_pins=0,branch_nodes=0,dead=0,completed=0,root_counts=0,
       root_lifts=0,proof_nodes=0,proof_reject=0,cap_abort=0,
       wide_projection=0,large_conditioned=0,proof_gain=0,essential_candidates=0)
def canon(C):
    s=frozenset(C)
    return None if any((v,b^1) in s for v,b in s) else s
def resolution(C,w,cap):
    # actual original clauses; fixed width, explicitly checked derivations.
    D={};log=[]
    for i,C0 in enumerate(C):
        q=canon(C0)
        if q is not None and q not in D:
            D[q]=len(log);log.append((q,('input',i)))
    changed=True
    while changed and len(log)<cap:
        changed=False;items=list(D.items())
        for (p,i),(q,j) in itertools.combinations(items,2):
            for v,b in p:
                if (v,b^1) not in q:continue
                r=canon((p-{(v,b)})|(q-{(v,b^1)}))
                if r is not None and len(r)<=w and r not in D:
                    D[r]=len(log);log.append((r,('res',i,j,v,b)));changed=True
                    if len(log)>=cap:break
            if len(log)>=cap:break
    return log
def check_proof(C,log):
    for k,(p,step) in enumerate(log):
        if step[0]=='input':
            _,i=step
            if not 0<=i<len(C) or canon(C[i])!=p:return False
        elif step[0]=='res':
            _,i,j,v,b=step
            if not 0<=i<k or not 0<=j<k:return False
            q=log[i][0];r=log[j][0]
            if (v,b) not in q or (v,b^1) not in r:return False
            if canon((q-{(v,b)})|(r-{(v,b^1)}))!=p:return False
        else:return False
    return True
def make(n,gates,outs,F,proof=True):
    C=a.parse(F);assert C is not None and a.width(C)==len(outs)
    if proof:
        log=resolution(C,2,min(300,len(C)*10+1))
        assert check_proof(C,log);S['proof_nodes']+=sum(t[0]=='res' for _,t in log)
        C=tuple(p for p,_ in log)
    # root bits plus one innovation coordinate per actual AND gate.
    N=n+sum(op=='and' for op,i,j in gates);E=[1<<i for i in range(n)]
    factors=[];z=n
    for op,i,j in gates:
        if op=='xor':E.append(E[i]^E[j])
        elif op=='not':E.append(E[i]^(1<<N))
        else:
            E.append(1<<z);z+=1
            factors.append(((E[i],E[j],E[-1]),{0,1,2,7},'gate'))
    assert z==N
    # Actual allowed tuple bit positions x,y,z: AND relation {000,100,010,111}
    for C0 in C:
        assert len(C0)<=3
        forms=tuple(E[outs[v]] for v,b in C0)
        allowed={p for p in range(1<<len(forms)) if any((p>>i&1)==b for i,(v,b) in enumerate(C0))}
        factors.append((forms,allowed,'clause'))
    return N,factors
def restrict(o,B,forms,N):
    lin=tuple(sum(dot(f,u)<<i for i,u in enumerate(B)) for f in forms)
    org=tuple(ev(f,o,N) for f in forms)
    return lin,org
def affine_intersect(o,B,rows,rhs):
    z=solve(rows,rhs,len(B))
    if z is None:return None
    x,K=z
    def lin(q):
        u=0
        for j,v in enumerate(B):
            if q>>j&1:u^=v
        return u
    return o^lin(x),tuple(lin(q) for q in K)
def actual_profiles(lin,org,d,allow):
    alls=[];valid=[]
    for p in range(1<<len(lin)):
        z=solve(lin,[(p>>i&1)^org[i] for i in range(len(lin))],d)
        if z is not None:
            alls.append(p)
            if p in allow:valid.append(p)
    return alls,valid
def analyze(o,B,factor,N):
    forms,allow,_=factor;d=len(B);lin,org=restrict(o,B,forms,N)
    alls,valid=actual_profiles(lin,org,d,allow)
    if not valid:return 'dead',None
    if len(valid)==len(alls):return 'done',None
    # All affine equations true of the ACTUAL feasible local bit profiles.
    rows=[];rhs=[]
    for h in range(1,1<<len(lin)):
        b=dot(h,valid[0])
        if all(dot(h,p)==b for p in valid):
            row=0;v=b
            for i,q in enumerate(lin):
                if h>>i&1:row^=q;v^=org[i]
            if row:rows.append(row);rhs.append(v)
    if rows:
        Z=affine_intersect(o,B,rows,rhs);assert Z is not None and len(Z[1])<d
        return 'shrink',Z
    # Exact period quotient relative to the current attainable affine image.
    H=[z^alls[0] for z in alls if all((p^z^alls[0]) in valid for p in valid)]
    for h in range(1,1<<len(lin)):
        if any(dot(h,z) for z in H):continue
        r=0;c=0
        for i,q in enumerate(lin):
            if h>>i&1:r^=q;c^=org[i]
        if r:
            A=affine_intersect(o,B,[r],[c]);B0=affine_intersect(o,B,[r],[c^1])
            assert A and B0
            S['essential_candidates']+=1
            return 'branch',(A,B0)
    raise AssertionError('unresolved constant')
def conditioned(n,gates,outs,F,budget,proof=True,full=True):
    N,fac=make(n,gates,outs,F,proof)
    stack=[(0,tuple(1<<i for i in range(N)))];cells=[];visited=0
    while stack:
        o,B=stack.pop();visited+=1
        if visited>budget:S['cap_abort']+=1;return None,None,visited
        while True:
            next_branch=None;changed=False;bad=False
            # Prefer every affine contraction over any unresolved split.
            for factor in fac:
                mode,data=analyze(o,B,factor,N)
                if mode=='dead':bad=True;break
                if mode=='shrink':
                    S['affine_pins']+=len(B)-len(data[1]);o,B=data;changed=True;break
                if mode=='branch' and next_branch is None:next_branch=data
            if bad:S['dead']+=1;break
            if changed:continue
            if next_branch is not None:
                S['branch_nodes']+=1;stack.extend(next_branch);break
            # Every actual gate AND relation and raw clause holds on entire coset.
            x=o&((1<<n)-1);W=a.mark(raw_eval(n,gates,outs,x));assert a.verify(F,W)
            S['root_lifts']+=1;S['completed']+=1
            # Project the coset to root space. It must be injective since gates deterministic.
            Bx=tuple(v&((1<<n)-1) for v in B);assert len(basis(Bx))==len(B)
            cells.append((x,Bx,W))
            if not full:return True,cells,visited
            break
    return bool(cells),cells,visited
def all_roots(cells,n):
    out=set()
    for x,B,W in cells:
        for z in range(1<<len(B)):
            y=x
            for i,u in enumerate(B):
                if z>>i&1:y^=u
            assert y not in out;out.add(y)
    return out
for _ in range(100):
    n=rng.randrange(2,6);g=[];m=n
    for j in range(rng.randrange(1,10)):
        g.append((rng.choice(('xor','and','not')),rng.randrange(m),rng.randrange(m)));m+=1
    outs=tuple(rng.randrange(m) for _ in range(2*n))
    C=[]
    for _ in range(rng.randrange(1,6)):
        C.append(tuple((v,rng.randrange(2)) for v in rng.sample(range(2*n),rng.randrange(1,4))))
    C.append(((2*n-1,0),(2*n-1,1)));F=a.encode(tuple(C))
    ok,cells,v=conditioned(n,g,outs,F,1<<15)
    assert ok is not None
    expected={x for x in range(1<<n) if a.verify(F,a.mark(raw_eval(n,g,outs,x)))}
    assert all_roots(cells,n)==expected and ok==bool(expected)
    assert sum(1<<len(B) for x,B,W in cells)==len(expected)
    S['root_counts']+=1;S['cases']+=1
# Wide demanded output, full projection genuinely expensive; proof-derived
# unit clauses delete all nonlinear branches before any root split.
n=40;g=[('and',i,i+1) for i in range(0,n,2)]
outs=tuple(range(n))+tuple(range(n,n+20))
# Every root AND is forced by paired guard clauses; raw F has no explicit units.
C=[]
for j in range(20):
    v=n+j;u=2*((j+1)%20)
    C.extend((((v,1),(u,0)),((v,1),(u,1))))
C.append(((len(outs)-1,0),(len(outs)-1,1)))
F=a.encode(tuple(C))
assert chart(n,g,outs,tuple(1<<i for i in range(len(outs))),1) is None;S['wide_projection']+=1
ok,cells,v=conditioned(n,g,outs,F,1,True)
assert ok and v==1 and len(cells)==1 and len(cells[0][1])==0
assert cells[0][0]==(1<<n)-1
S['large_conditioned']+=1
ok0,cells0,v0=conditioned(n,g,outs,F,1,False)
assert ok0 is None and v0>1;S['proof_gain']+=1
log=resolution(a.parse(F),2,300)
i=next(i for i,(_,s) in enumerate(log) if s[0]=='res')
bad=log.copy();bad[i]=(bad[i][0],('res',i,i,0,0));assert not check_proof(a.parse(F),bad);S['proof_reject']+=1
print(S)
