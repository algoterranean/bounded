"""Successive left/right boundary duals, using actual compact train states."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3289_C3296/D3290'))
from project import *

def boundary_step(z,left,t,x):
    mat=z.layers[0 if left else -1][t,x]
    return step(z.initial,mat) if left else sum(dot(row,z.final)<<i for i,row in enumerate(mat))

def boundary_vec(z,left,t,dim):
    vals=[boundary_step(z,left,t,x)for x in range(dim)]
    if len(set(vals)-{0})>1:raise ValueError('nonseparable live boundary')
    return tuple(int(bool(v)) for v in vals)

def choose_boundary(T,d,k,tr,left):
    bs=[boundary_vec(tr[1],left,t,d[1])for t in range(k)]
    cs=[boundary_vec(tr[2],left,t,d[2])for t in range(k)]
    cols=[pair(b,c)for b,c in zip(bs,cs)]
    width=d[1]*d[2]
    slices=[sum(int(v)<<i for i,v in enumerate(T[x*width:(x+1)*width]))for x in range(d[0])]
    for t,f in sparse_duals(cols):
        x=next((x for x,s in enumerate(slices)if dot(f,s)),None)
        if x is not None:return t,(x,bs[t].index(1),cs[t].index(1))
    raise ValueError('no pinned boundary singleton')

def fix_boundary(z,left,t,x):
    v=boundary_step(z,left,t,x)
    if left:return Train(z.widths[1:],v,z.final,z.layers[1:])
    return Train(z.widths[:-1],z.initial,v,z.layers[:-1])

def drop_boundary(T,d,k,tr,left):
    t,xyz=choose_boundary(T,d,k,tr,left)
    return [fix_boundary(z,left,t,x)for z,x in zip(tr,xyz)],(left,t,xyz)

def project_sequence(T,d,k,j,tr,schedule=None):
    if j<1 or len(tr)!=3 or not all(goodtrain(z,k,n,j)for z,n in zip(tr,d)):
        raise ValueError('invalid train data')
    if schedule is not None and (len(schedule)!=j-1 or any(type(b)is not bool for b in schedule)):
        raise ValueError('invalid schedule')
    hist=[]
    for r in range(j-1):
        choices=[schedule[r]] if schedule is not None else [True,False]
        for left in choices:
            try:nxt,rec=drop_boundary(T,d,k,tr,left)
            except ValueError:continue
            tr=nxt;hist.append(rec);break
        else:raise ValueError('no admissible boundary elimination')
    fs=[]
    for t in range(k):
        fs.append(tuple(tuple(evaluate(z.initial,z.layers,z.final,((t,x),))for x in range(n))for z,n in zip(tr,d)))
    if not P.check(T,d,fs,A.mul2):raise ValueError('projected base equality failed')
    return fs,hist

def compact_seq_witness(tr,d,k,j,schedule):
    if len(schedule)!=j-1 or any(type(x)is not bool for x in schedule):raise ValueError
    return W.mark(W.frame([compact_witness(tr,d,k,j),tuple(map(int,schedule))]))

def parse_seq(w,j):
    fs=W.parseframes(W.unmark(w),2)
    if fs is None or len(fs[1])!=j-1:return None
    ws=W.parseframes(W.unmark(fs[0]),3)
    if ws is None:return None
    return ws,tuple(map(bool,fs[1]))

def compact_verify_seq(F,w,growing=True):
    inp=compact_parse(F,growing)
    if inp is None:return False
    T,d,k,j=inp;p=parse_seq(w,j)
    if p is None:return False
    ws,sched=p
    tr=[parse_train(u,k,n,j,len(F))for u,n in zip(ws,d)]
    if any(z is None for z in tr):return False
    if full_mismatch(T,d,k,j,tr) is not None:return False
    try:project_sequence(T,d,k,j,tr,sched)
    except ValueError:return False
    return True

def compact_seq_up(F,w,growing=True):
    v=compact_sat_up(F,w,growing)
    if not v:return ()
    raw=W.unmark(F)
    if raw is None:return ()
    _,D=A.U.dag(raw);R=A.ST.compile_system(D.eqs)
    j=R.dim[2]-1 if growing else 1
    return W.mark(W.frame([v,(1,)*(j-1)]))

def compact_seq_down(F,w,growing=True):
    raw=W.unmark(F)
    if raw is None:return ()
    try:
        _,D=A.U.dag(raw);R=A.ST.compile_system(D.eqs)
        j=R.dim[2]-1 if growing else 1
        p=parse_seq(w,j)
        if p is None:return ()
        ws,sched=p
        dat=A.base(raw,j,1);n=dat[4].d[0];k=len(dat[4].terms);d=(n,n,n)
        inp=compact_input(dat[5],j)
        tr=[parse_train(u,k,n,j,len(inp))for u in ws]
        if any(z is None for z in tr):return ()
        fs,_=project_sequence(dat[4].T,d,k,j,tr,sched)
        return A.U.project(raw,W.mark(P.pack(fs)),dat[:6],1)
    except (ValueError,AssertionError,IndexError,TypeError):
        return ()
