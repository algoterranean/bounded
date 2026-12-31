"""Proof restriction/subsumption/component replay on actual native CNF and ER."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3305_C3312/G3309'))
import importlib.util
spec=importlib.util.spec_from_file_location('old3309',B/'C3305_C3312/G3309/controls.py')
old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
from lift3260 import *
from source3244 import g
rawc=old.rawc; SplitCNF=old.SplitCNF

def record_clause(r):
    if r[0]=='s':return frozenset(r[4])
    if r[0]=='w':return frozenset(r[2])
    raise AssertionError('not resolution/weakening')

def restrict_clause(c,a):
    if any(abs(l) in a and a[abs(l)]==(l>0) for l in c):return None
    return frozenset(l for l in c if abs(l) not in a)

def extract(S,ss,rec,root):
    """One forward pass; at most one new resolution per prior row.
    Every surviving row points to a SUBCLAUSE in a single local proof.
    No weakening is emitted; no proof search/negative query."""
    a0=S.eval(ss)
    env={s:a0[s-1] for s in range(S.guard_n+1,S.n+1)}
    env.update({s:a0[s-1] for s in S.sel})
    assert all(restrict_clause(c,env) is None for c in S.affine)
    local={j:[] for j in ss};srcptr={}
    for i,c in enumerate(S.guard):
        r=restrict_clause(c,env)
        if r is None:continue
        j=next(j for j,s in enumerate(S.sel) if -s in c)
        assert j in ss
        assert all(j*S.w<abs(l)<=(j+1)*S.w for l in r)
        srcptr[i]=(j,len(local[j]))
        local[j].append(r)
    P={j:Proof(c,-1) for j,c in local.items()}
    db=[frozenset(c) for c in S.source];ptr={};counts={'satisfied':0,'assigned':0,'drop':0,'resolved':0,'weaken':0}
    for i,c in enumerate(db):
        if restrict_clause(c,env) is not None:ptr[i]=srcptr[i]
        else:counts['satisfied']+=1
    for k,R in enumerate(rec):
        i=len(db);c=record_clause(R);db.append(c)
        rc=restrict_clause(c,env)
        if rc is None:
            counts['satisfied']+=1
            continue
        if R[0]=='w':
            ptr[i]=ptr[R[1]];counts['weaken']+=1
        else:
            _,p,q,v,_=R
            if abs(v) in env:
                # Oriented signed pivot is false in selected parent.
                par=q if env[abs(v)]==(v>0) else p
                ptr[i]=ptr[par];counts['assigned']+=1
            else:
                lp,li=ptr[p];rp,ri=ptr[q]
                C=P[lp].db[li];D=P[rp].db[ri]
                if v not in C:ptr[i]=(lp,li);counts['drop']+=1
                elif -v not in D:ptr[i]=(rp,ri);counts['drop']+=1
                else:
                    assert lp==rp and lp in ss
                    ptr[i]=(lp,P[lp].res(li,ri,v));counts['resolved']+=1
        j,r=ptr[i]
        assert P[j].db[r]<=rc
        assert all(j*S.w<abs(l)<=(j+1)*S.w for l in P[j].db[r])
    j,r=ptr[root];assert not P[j].db[r]
    w=S.w;shift=j*w
    def x(l):return (abs(l)-shift)*(1 if l>0 else -1)
    C=[tuple(sorted(map(x,c)))for c in local[j]]
    pr=[]
    for R in P[j].rec:
        assert R[0]=='s'
        _,i,k,v,c=R;pr.append(['s',i,k,x(v),sorted(map(x,c))])
    # Compare literal source with canonical unshifted generator block.
    label=S.labels[j]
    expected=signed(xor_gate(0,1,w-1)+[((i,b),)for i,b in enumerate(label)])
    assert [frozenset(c)for c in C]==[frozenset(c)for c in expected]
    # Keep original canonical source ordering when serializing; clause
    # literal order is irrelevant to actual set-based proof checker.
    raw=rawc(expected);proof=encode_proof(pr,r)
    assert check_er_native(raw,proof)
    assert not check_er_native(raw,proof[:-1])
    assert label not in tuple(g(s)for s in product((0,1),repeat=3))
    width=w
    for a in product((0,1),repeat=width):
        assert not old.verify(expected,a)
    return j,counts,(len(pr),len(raw),len(proof))

def full(S,ss):
    P=Proof(S.source,-1)
    # Unit-propagating fixture with unique Boolean support; proof uses
    # actual affine and guard rows, not a separately guessed component.
    root=P.rup(())
    assert not P.db[root]
    # Append actual mixed weakening and resolution via independent
    # selector unit already derived by native RUP; final proof visits
    # old contradiction, affine path and weakening.
    # A foreign unassigned pin in an active positive block is a real
    # cross-component pivot. Weaken the old contradiction to its
    # opposite, resolve against original guarded input pin, then
    # resolve with the selected selector. Restriction/subsumption
    # must DROP this foreign pivot (the refined subclause lacks it).
    j=next(j for j in ss if S.labels[j] in tuple(g(seed)for seed in product((0,1),repeat=3)))
    v=S.sel[j]
    x=(j*S.w+1)*(1 if S.labels[j][0] else -1)
    pin=next(i for i,c in enumerate(P.db[:len(S.guard)])if c==frozenset((-v,x)))
    mix=P.add((-x,),['w',root,[-x]])
    n=P.res(pin,mix,x)
    assert P.db[n]==frozenset((-v,))
    u=P.rup((v,))
    end=P.res(u,n,v)
    assert not P.db[end]
    raw=rawc(S.source);proof=encode_proof(P.rec,end)
    assert check_er_native(raw,proof) and not check_er_native(raw,proof[:-1])
    j,counts,metrics=extract(S,ss,P.rec,end)
    return dict(support=len(ss),owner=j,original=(len(P.rec),len(raw),len(proof)),extracted=metrics,counts=counts)

imgs=tuple(g(s)for s in product((0,1),repeat=3))
outs=tuple(b for b in product((0,1),repeat=4)if b not in imgs)
results=[]
for m in (2,3,4,5,6,8):
    for absent in (0,m-1):
        labels=[imgs[i%len(imgs)]for i in range(m)]
        labels[absent]=outs[absent%len(outs)]
        # Unique full Boolean support by identity equations.
        S=SplitCNF(tuple(1<<i for i in range(m)),tuple(labels),(1<<m)-1,m)
        z=full(S,set(range(m)));assert z['owner']==absent
        results.append(z)
# A support with inactive absent blocks: output must come from active
# absent component, not merely any missing label.
S=SplitCNF((1,2,4,8),(outs[0],imgs[1],outs[2],imgs[2]),6,4)
z=full(S,{1,2});assert z['owner']==2;results.append(z)
for z in results:print('actual arbitrary mixed Res/weak source→single canonical absent component',z)
print('new native original/refutation pairs',len(results),'accepted proofs',2*len(results),'truncations rejected',2*len(results),'exhaustive local Val controls',16*len(results))
print('aggregate row handling',{k:sum(z['counts'][k]for z in results)for k in results[0]['counts']})
