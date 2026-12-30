from pathlib import Path
from itertools import product
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(BASE/'C2537_C2544/R2537'),str(BASE/'C2537_C2544/D2538'),str(BASE/'recovered/C1130_exact_decision_wrapper')]
import native_prefix as R
import ef_signed as E
from native_wrapper1130 import raw_verify

def raw(cs):return R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in cs])
def out(typ,a):
    a=list(a)
    if typ=='NOT':a[0]^=1
    elif typ=='CNOT':a[1]^=a[0]
    elif typ=='TOFFOLI':a[2]^=a[0]&a[1]
    else:raise AssertionError
    return tuple(a)
def apply(state,g):
    t,ids=g;s=list(state);v=out(t,tuple(s[i] for i in ids))
    for i,b in zip(ids,v):s[i]=b
    return tuple(s)
def rev(state,gs):
    for g in reversed(gs):state=apply(state,g) # involutions
    return state

def build(N,gs):
    rows=[];meta=[];cur=[list(range(1,N+1)),list(range(1,N+1))]
    n=N;infos=[]
    for h,g in enumerate(gs):
        typ,ids=g;inputs=[];outputs=[];indices=[]
        for twin in range(2):
            I=[cur[twin][i] for i in ids]; O=list(range(n+1,n+1+len(ids)));n+=len(ids)
            for i,v in zip(ids,O):cur[twin][i]=v
            inputs.append(I);outputs.append(O)
            group=[[] for _ in O]
            for a in product((0,1),repeat=len(ids)):
                v=out(typ,a);guard=[(-x if b else x) for x,b in zip(I,a)]
                for j,y in enumerate(O):
                    group[j].append(len(rows))
                    rows.append(tuple(guard+[y if v[j] else -y]));meta.append(('gate',h,twin,a,j))
            indices.append(group)
        infos.append((inputs,outputs,indices))
    ds=list(range(n+1,n+N+1));n+=N;comp=[]
    for j,(x,y,d) in enumerate(zip(*cur,ds)):
        comp.append([len(rows),len(rows)+1])
        rows.extend([(-d,x,y),(-d,-x,-y)]);meta.extend([('comp',j,0),('comp',j,1)])
    rows.append(tuple(ds));meta.append(('or',))
    return rows,meta,infos,cur,ds,n,comp

def assignment(N,gs,infos,ds,n,initial,fault=None,override=None,return_diffs=False):
    states=[initial,initial];a={i+1:b for i,b in enumerate(initial)}
    for h,g in enumerate(gs):
        typ,ids=g;I,O,_=infos[h]
        for t in range(2):
            v=out(typ,tuple(states[t][i] for i in ids))
            if fault and fault[:2]==(h,t):
                j=fault[2];v=tuple(x^(i==j) for i,x in enumerate(v))
            s=list(states[t])
            for i,z,b in zip(ids,O[t],v):s[i]=b;a[z]=b
            states[t]=tuple(s)
    dif=[i for i in range(N) if states[0][i]!=states[1][i]]
    if return_diffs:return dif
    chosen=set(override) if isinstance(override,(set,list,tuple)) else ({override} if override is not None else ({dif[0]} if dif else set()))
    for i,d in enumerate(ds):a[d]=int(i in chosen)
    assert len(a)==n
    return tuple(a[i] for i in range(1,n+1))

def proof(rows,infos,cur,ds,comp):
    db=list(map(frozenset,rows));records=[]
    def res(a,b,p):
        c=(db[a]-{p})|(db[b]-{-p});k=len(db)
        db.append(c);records.append(['s',a,b,p,sorted(c)])
        return k
    def elim(idx,pivots):
        U={db[i]:i for i in idx if not any(-x in db[i] for x in db[i])}
        for p in sorted(set(pivots)):
            plus=[(c,i) for c,i in U.items() if p in c]
            minus=[(c,i) for c,i in U.items() if -p in c]
            V={c:i for c,i in U.items() if p not in c and -p not in c}
            for a,i in plus:
                for b,j in minus:
                    c=(a-{p})|(b-{-p})
                    if any(-x in c for x in c) or c in V:continue
                    V[c]=res(i,j,p)
            U=V
        return U
    eq={}
    for I,O,groups in infos:
        inp=[]
        for x,y in zip(*I):
            if x!=y:inp+=eq[(x,y)]
        for j,(x,y) in enumerate(zip(*O)):
            V=elim(inp+groups[0][j]+groups[1][j],I[0]+I[1])
            eq[(x,y)]=[V[frozenset((-x,y))],V[frozenset((x,-y))]]
    cur_or=len(rows)-1
    for i,(x,y,d) in enumerate(zip(*cur,ds)):
        V=elim(comp[i]+(eq[(x,y)] if x!=y else []),[x,y])
        z=V[frozenset((-d,))]
        cur_or=res(cur_or,z,d)
    assert not db[cur_or]
    F=raw(rows);p=R.encode_proof(records,cur_or)
    assert R.check_er_native(F,p) and not R.check_er_native(F,p[:-1])
    return len(records),len(p),F,p

def fixture(N,gs):
    rows,meta,infos,cur,ds,n,comp=build(N,gs);checks=0
    for idx,m in enumerate(meta):
        if m[0]=='gate':
            _,h,t,pat,j=m; state=[0]*N
            for i,b in zip(gs[h][1],pat):state[i]=b
            start=rev(tuple(state),gs[:h]);a=assignment(N,gs,infos,ds,n,start,fault=(h,t,j))
        elif m[0]=='comp':
            _,j,b=m;state=[0]*N;state[j]=b
            start=rev(tuple(state),gs);a=assignment(N,gs,infos,ds,n,start,override=j)
        else:a=assignment(N,gs,infos,ds,n,(0,)*N)
        assert not any(a[abs(l)-1]==(l>0) for l in rows[idx]),(idx,m)
        # raw historical grammar (marker convention of native_prefix)
        assert raw_verify(raw(rows[:idx]+rows[idx+1:])[:-1],a),(idx,m)
        checks+=1
    # Enumerate all fault fibres over the N free inputs, not the 2^full-width space.
    expected=verified=0
    for idx,m in enumerate(meta):
        deleted=raw(rows[:idx]+rows[idx+1:])[:-1]
        if m[0]=='gate':
            _,h,t,pat,j=m
            for inp in product((0,1),repeat=N):
                st=inp
                for g in gs[:h]:st=apply(st,g)
                if tuple(st[i] for i in gs[h][1])!=pat:continue
                dif=assignment(N,gs,infos,ds,n,inp,fault=(h,t,j),return_diffs=True)
                assert dif
                expected+=(1<<len(dif))-1
                for mask in range(1,1<<len(dif)):
                    S={v for i,v in enumerate(dif) if mask>>i&1}
                    a=assignment(N,gs,infos,ds,n,inp,fault=(h,t,j),override=S)
                    assert raw_verify(deleted,a);verified+=1
        elif m[0]=='comp':
            _,j,b=m;expected+=1<<(N-1)
            for inp in product((0,1),repeat=N):
                st=inp
                for g in gs:st=apply(st,g)
                if st[j]!=b:continue
                a=assignment(N,gs,infos,ds,n,inp,override=j)
                assert raw_verify(deleted,a);verified+=1
        else:
            expected+=1<<N
            for inp in product((0,1),repeat=N):
                a=assignment(N,gs,infos,ds,n,inp)
                assert raw_verify(deleted,a);verified+=1
    assert expected==verified
    print(f'deleted-clause expected/verified fibre assignments {expected}/{verified}')
    steps,pbits,F,p=proof(rows,infos,cur,ds,comp)
    print(f'N={N} gates={len(gs)} vars={n} clauses={len(rows)} all essential={checks} ER steps={steps} raw/ER bits={len(F)}/{pbits}')
    return F,p
fixtures=[(2,[('CNOT',(0,1)),('NOT',(0,)),('CNOT',(0,1))]),
          (3,[('TOFFOLI',(0,1,2)),('CNOT',(2,1)),('NOT',(0,)),('TOFFOLI',(1,2,0))]),
          (4,[('TOFFOLI',(0,1,2)),('TOFFOLI',(2,3,0)),('CNOT',(3,1)),('NOT',(3,)),('TOFFOLI',(1,2,3))])]
for N,G in fixtures:fixture(N,G)
