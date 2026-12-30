"""Exact original ST tensor flattening ranks and paid witness defect."""
from pathlib import Path
import contextlib,io
from collections import Counter
from itertools import product
base=Path(__file__).resolve().parents[2]
prior=base/'C3137_C3144/ROOT3143/controls.py'
with contextlib.redirect_stdout(io.StringIO()):
    env={'__file__':str(prior)}
    exec(compile(prior.read_text().split('checks=positives=')[0],str(prior),'exec'),env)
ST=env['ST'];N=env['N'];build=env['build'];eval_source=env['eval_source'];mul2=env['mul2'];mul4=env['mul4'];valid4=env['valid4'];pack4=env['pack4']
def rk(rows):
    piv={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i in piv:x^=piv[i]
            else:piv[i]=x;break
    return len(piv)
def ranks(R):
    a,b,c=R.dim
    rows=[0]*a;cols=[0]*b;sl=[0]*c;nnz=0
    # Actual nonzero coordinates certified against dense native bit tensor.
    for h,(rs,cs) in enumerate(R.matrices):
        for i in rs:
            for j in cs:
                assert R.T[(i*b+j)*c+h]==1
                rows[i]|=1<<(j*c+h);cols[j]|=1<<(i*c+h);sl[h]|=1<<(i*b+j);nnz+=1
    for p,v in enumerate(R.constants):
        if v:
            i,j=divmod(p,b);h=c-1
            assert R.T[p*c+h]==1
            rows[i]|=1<<(j*c+h);cols[j]|=1<<(i*c+h);sl[h]|=1<<p;nnz+=1
    assert nnz==sum(R.T)
    # Explicit invertible slice change: v -> v + sum auxiliary rectangles.
    aux={}
    for h,v in R.auxiliaries:aux.setdefault(v,[]).append(h)
    d0=len(R.central)+len(R.copies)
    corrected=list(sl)
    for v,hs in aux.items():
        for h in hs:corrected[v]^=sl[h]
    # Corrected v slices and constants block diagonal; each block has
    # exact unique variable entry and constant block. Compute actual
    # local row/col rank from these slices.
    for h in list(range(d0))+[c-1]:
        x=corrected[h]
        while x:
            p=(x&-x).bit_length()-1;x^=1<<p;i,j=divmod(p,b)
            assert i//3==j//3
    for l in range(a//3):
        rr=[0]*3;cc=[0]*3
        for h in list(range(d0))+[c-1]:
            for i,j in product(range(3),repeat=2):
                if corrected[h]>>((3*l+i)*b+3*l+j)&1:
                    rr[i]|=1<<(3*h+j);cc[j]|=1<<(3*h+i)
        assert rk(rr)==rk(cc)==3
    return (rk(rows),rk(cols),rk(sl)),nnz
fixtures=[[],[[]],[[(0,True)]],[[(0,True)],[(0,False)]],[[(0,True),(1,False)],[(1,True)]],[[(0,True),(0,False),(0,True)]]]
total=0;p2=0;n2=0
for F in fixtures:
    raw=N.encode_formula(F);_,D=build(raw);E=D.eqs
    occ=Counter(x for op,w,u,v in E for x in ((w,) if op=='const' else (w,u) if op=='eq' else (w,u,v)))
    e=len(E);a=sum(occ.values());b=sum(s>=2 for s in occ.values())
    red=ST.compile_system(E);m=e+a;d=4*a+b
    assert len(red.normalized)==m and len(red.matrices)==d and red.dim==(3*m,3*m,d+1) and red.k==2*m+d
    rs,nnz=ranks(red);assert rs==red.dim
    defect=tuple(red.k-r for r in rs)
    assert defect==(3*a-e+b,3*a-e+b,2*m-1)
    assert all(x>0 for x in defect)
    s4,ok=eval_source(raw,D,[0]*D.n,2,mul4);assert ok
    w4=red.witness(s4,mul4);assert valid4(red,pack4(w4));total+=1
    w=next((w for w in product((0,1),repeat=D.n) if N.raw_verify(raw,w)),None)
    if w is not None:
        s2,ok=eval_source(raw,D,w,0,mul2);assert ok and red.check_witness(red.witness(s2,mul2),mul2);p2+=1
    else:n2+=1
    print('actual ST raw',len(raw),'e/a/b',e,a,b,'dims/ranks',rs,'threshold',red.k,'mode defects',defect,'dense bits',len(red.T),'checked nnz',nnz,'F2 SAT',w is not None,flush=True)
# Defect arithmetic exhaustive controls (actual quantities + arbitrary valid budgets).
tests=0
for k,r,q,s in product(range(8),repeat=4):
    if r<=k and s<=q:
        assert k+q-r-s>=k-r and k*q-r*s>=q*(k-r)
        tests+=1
print('exact supplied GF4',total,'F2 positive',p2,'standard F2 negative',n2,'padding/tensor defect inequalities',tests,flush=True)
