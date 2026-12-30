"""Actual label regeneration when stored witnesses cannot themselves join.
Source labels may be long; sparse actual states, verified Horn completions."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2953_C2960'/'R2953'))
import frontier as H
N,Q=H.N,H.Q
def base(L,orient=True):
    # All L shared bits equal; one free private tag.
    return [[(0,False),(i,True)] for i in range(1,L)]+[[(0,True),(i,False)] for i in range(1,L)]+[[(L,orient),(L,not orient)]]
def joint(L):
    A=base(L);B=[[(L+1 if i==L else i,b) for i,b in c] for c in base(L,False)]
    # hidden tags must agree; plus actual non-Horn OR two private bits.
    return A+B+[[(L,False),(L+1,True)],[(L,True),(L+1,False)],
               [(L+2,True),(L+3,True)],[(L+2,False),(L+3,False)]]
def recover(F,L,a,K=2):
    seed=dict(enumerate(a));B=sorted(set(H.backdoor(F))|set(range(L)))
    front,rows,tests,prunes=H.menu(F,B,seed,K,2)
    wid=max(i for c in F for i,_ in c)+1
    raw=N.encode_formula(F)
    for b in front:
        w=H.horn(F,b,wid)
        if w is not None:
            assert N.raw_verify(raw,w) and tuple(w[:L])==a
            return w,rows,tests
    return None,rows,tests
n=rows=tests=good=bad=prunes=0
for L in (2,8,16,32,64):
    A=base(L);B=base(L,False);C=joint(L);keys=[A,B,C];raws=[N.encode_formula(x) for x in keys]
    assert len(set(map(tuple,raws)))==3
    a=(False,)*L;one=(True,)*L;impossible=(True,)+(False,)*(L-1)
    u=list(a)+[False];v=list(a)+[True]
    assert N.raw_verify(raws[0],u) and N.raw_verify(raws[1],v)
    # These particular retained reps cannot form a literal joined witness.
    assert not N.raw_verify(raws[2],list(a)+[u[-1],v[-1],True,False])
    # However both equal-label keys have alternative valid reps.
    assert N.raw_verify(raws[1],list(a)+[False])
    # Sparse dynamic dictionary keyed by actual RAW words, not indices.
    ka,kb,kc=map(tuple,raws)
    marked={(ka,a):u,(kb,a):v}
    discovered={ka:A,kb:B}
    attempted=set();calls=lifts=misses=0
    while True:
        work=[]
        for key,x in list(marked):
            if key==ka and (kb,x) in marked:
                new=joint(L);newkey=tuple(N.encode_formula(new))
                work += [(newkey,new,x),(newkey,new,impossible)]
            if key==kc:
                work += [(ka,A,one),(kb,B,one)]
        changed=False
        for key,ast,b in work:
            if (key,b) in attempted or (key,b) in marked:continue
            attempted.add((key,b));calls+=1
            w,rr,tt=recover(ast,L,b);rows+=rr;tests+=tt
            if w is not None:
                marked[key,b]=w;discovered[key]=ast;changed=True;lifts+=1
            else:misses+=1
        if not changed:break
    assert (kc,a) in marked and (kc,one) in marked and (kc,impossible) not in marked
    assert len(marked)==6 and misses==1
    assert all(N.raw_verify(key,w) and tuple(w[:L])==b for (key,b),w in marked.items())
    # Actual physical one-tick YES machine accepts every marked key;
    # teacher replies use actual regenerated witnesses. Not whole
    # generic source-self-specializing compiler.
    code=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*972,1,5)
    q,tab=N.parse(code,5)
    for (key,b),w in marked.items():
        F=key;M=N.Machine(F,5,q,lambda st,a,v:tab[N.scan_index(st,a,v)])
        hist=[Q.snap(M)];M.step();hist.append(Q.snap(M))
        rec=Q.build(code,F,hist,1,w)
        assert Q.check_q(code,Q.mark(F),Q.mark([1]),Q.mark(()),rec,(q,tab))
        n+=1
    good+=lifts;bad+=misses
    print('label bits',L,'states',len(marked),'recovery calls',calls,'valid new',lifts,'infeasible ignored',misses)
print('new totals actual Q',n,'local PC records',rows,'tests',tests,'valid regens',good,'infeasible ignored',bad)
