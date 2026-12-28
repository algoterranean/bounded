"""Finite actual-mask classifier source envelope controls.
Truth-table CNF construction is fixture-only; theorem uses uniform circuits."""
from pathlib import Path
from itertools import product
import importlib.util,sys
HERE=Path(__file__).resolve().parent
p=HERE.parents[1]/"C1513_C1520"/"A1518"/"proofkeys.py"
sp=importlib.util.spec_from_file_location("proofkeys",p);P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
N=P.N;A=P.A;mark=P.mark;unmark=P.unmark;encode=P.encode;parse=P.parse;verify=P.verify
def tag(i,core):return P.tagged(core,{"class":i})
def prefix(i):return N.encode_formula(P.metadata({"class":i}))
def make_dfa(mask):
    trie=[{}];terminal={}
    for i,v in enumerate(mask):
        s=0
        for b in prefix(i):
            if b not in trie[s]:trie[s][b]=len(trie);trie.append({})
            s=trie[s][b]
        terminal[s]=v
    q=len(trie)
    def row(s,a,w):
        if s in terminal:return N.Row(q if terminal[s] else q+1,(0,)*5+(1,)+(1,)*5)
        if a==0:return N.Row(0,(0,)*5+(2,)+(1,)*5)
        if a==3 or a-1 not in trie[s]:return N.Row(q+1,(0,)*5+(1,)+(1,)*5)
        return N.Row(trie[s][a-1],(0,)*5+(2,)+(1,)*5)
    # Explicit state/input table; work scans all replicate.
    table=tuple(tuple(row(s,a,(0,)*5) for a in range(4)) for s in range(q))
    assert all(z.dest<=q+1 and len(z.actions)==11 for rs in table for z in rs)
    def run(F):
        raw=unmark(F);M=N.Machine(raw,5,q,lambda s,a,w:table[s][a])
        ret=M.run(len(raw)+2);assert ret>=q and M.t<=len(raw)+2
        return ret==q,M.t
    return q,run
def forbid(a):
    return tuple((i,1-b) for i,b in enumerate(a))
def test(refined):
    k=3 if refined else 2;T=tag(0,encode((((0,0),(0,1)),)))
    cases=[];runs=0
    for mask in product((0,1),repeat=k):
        q,run=make_dfa(mask)
        yes,t=run(T);assert yes==bool(mask[0]);runs+=1
        # If YES, a is actual separate witness bit. If NO, submitted
        # invalid placeholder permits NO even though T is SAT.
        for a in (0,1) if yes else (0,):
            if yes:assert verify(T,mark((0,a)))
            toggle=(((0,1),(0,0)),) if mask[1] else ()
            core=encode((((0,mask[1]),),)+toggle) if a==0 else encode(((),((0,1),(0,0)))+toggle)
            i=(1+a) if refined else 1
            F=tag(i,core);v,t=run(F);assert v==bool(mask[i]);runs+=1
            # θ = mask,a,slot; slot0 always taut, slot1 actual bit-dependent.
            cases.append((mask+(a,0),0,T));cases.append((mask+(a,1),i,F))
    table={theta:(i,F) for theta,i,F in cases}
    assert len(table)==len(cases)
    lows=[];ups=[];lift=0;steps=0
    for i in range(k):
        good=[]
        for theta in product((0,1),repeat=k+2):
            for w in product((0,1),repeat=2):
                entry=table.get(theta)
                if entry is not None and entry[0]==i and verify(entry[1],mark(w)):good.append(theta+w)
        L=encode(tuple(forbid(a) for a in product((0,1),repeat=k+4) if a not in good))
        if good:assert verify(L,mark(good[0]));lift+=1
        # Tiny explicit selector circuits: constant or read mask bit1.
        # Mixed family has a genuinely UNSAT core, so no larger C can work.
        sections=[lambda theta,w=w:w for w in product((0,1),repeat=2)]+[lambda theta:(0,theta[1])]
        common=[sec for sec in sections if all(verify(F,mark(sec(theta))) for theta,j,F in cases if j==i)]
        upp=bool(good and common)
        if upp:
            sec=common[0]
            # Counterexample CNF over θ computed explicitly for fixture;
            # no failing θ, so all complete assignments excluded.
            bad=[theta for theta,j,F in cases if j==i and not verify(F,mark(sec(theta)))]
            assert not bad
            raw=tuple(forbid(a) for a in product((0,1),repeat=k+2) if a not in bad)
            C=P.clauses_int(raw);proof=P.resprove(k+2,C)
            assert proof is not None and P.check_er(k+2,C,proof)
            steps+=len(proof)
        lows.append(bool(good));ups.append(upp)
    return lows,ups,runs,lift,steps
coarse=test(False);fine=test(True)
assert coarse[:2]==([True,True],[True,False])
assert fine[:2]==([True,True,False],[True,True,False])
print("coarse lower/upper",coarse[:2],"refined lower/upper",fine[:2])
print(coarse[2]+fine[2],"actual native first-terminal trajectories;",coarse[3]+fine[3],"raw lower lifts;",coarse[4]+fine[4],"ER upper section proof steps")
