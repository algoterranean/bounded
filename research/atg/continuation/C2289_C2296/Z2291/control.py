from collections import deque
from itertools import product
from pathlib import Path
import sys
cont=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(cont/'C2009_C2016/G2012'),str(cont/'C1505_C1512/A1510')]
import outer as Q
import closure2sat as raw
N,P=Q.N,Q.P
U=Q.mark((1,))
# parse fixed raw tokens; global mask records which constant assignments
# satisfy every completed clause; local mask records signs seen in clause.
START=(0,0,3,0,0) # phase outside, count partial bits, global, local, partial token
DEAD=None
def token(phase,g,c,t):
    if phase==0:
        return (1,g,0) if t==0 else None
    if phase==1:
        if t==1: return (0,g&c,0) if g&c else None
        if t==2:return (2,g,c|2)
        if t==3:return (2,g,c|1)
    if phase==2 and t==4:return (3,g,c)
    if phase==3:
        if t==4:return (3,g,c)
        if t==5:return (1,g,c)
    return None
def step(s,b):
    if s is None:return None
    phase,n,g,c,v=s
    v=2*v+b
    if n!=2:return phase,n+1,g,c,v
    t=token(phase,g,c,v)
    return None if t is None else (t[0],0,t[1],t[2],0)
def end(s):return s is not None and s[0]==s[1]==0 and s[2]!=0
def choose(F):
    C=raw.parse(Q.mark(F))
    if C is None:return None
    m=raw.width(C)
    for b in (0,1):
        w=(b,)*m
        if Q.val(Q.mark(F),Q.mark(w)):return w
    return None
def dfa(B):
    # Trie carries only exact residual positives; finite parser runs in parallel.
    prefixes={K[:j] for K in B for j in range(len(K)+1)}
    first=(START,() if B else None)
    states=[first];seen={first:0};rows=[];ok=[]
    for s,p in states:
        ok.append(end(s) or p in B)
        row=[]
        for b in (0,1):
            t=(step(s,b),p+(b,) if p is not None and p+(b,) in prefixes else None)
            if t not in seen:seen[t]=len(states);states.append(t)
            row.append(seen[t])
        rows.append(tuple(row))
    # deterministic partition refinement, exact DFA bisimulation.
    part=list(map(int,ok))
    while True:
        sig={};new=[]
        for i,row in enumerate(rows):
            k=(ok[i],part[row[0]],part[row[1]])
            if k not in sig:sig[k]=len(sig)
            new.append(sig[k])
        if new==part:break
        part=new
    reps={v:i for i,v in enumerate(part)}
    return part[0],tuple(tuple(part[j] for j in rows[reps[r]]) for r in range(len(reps))),tuple(ok[reps[r]] for r in range(len(reps)))
def compile(B):
    assert all(choose(K) is None and Q.val(Q.mark(K),Q.mark(w)) for K,w in B.items())
    first,go,ok=dfa(B)
    q=len(go)+1;rows=[]
    for s in range(q):
      for a in range(4):
        for w in product(range(3),repeat=5):
            if s==0:d=first+1 if a==0 else q+1
            elif a in (1,2):d=go[s-1][a-1]+1
            elif a==3:d=q if ok[s-1] else q+1
            else:d=q+1
            rows.append(N.Row(d,tuple(w)+(2,)+(1,)*5))
    rs=tuple(rows);E=N.serialize(rs,q,5)
    assert N.parse(E,5)==(q,rs)
    return E,(q,rs)
def replay(E,ep,F,B,full=True):
    q,rows=ep;w=choose(F)
    if w is None:w=B.get(F)
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[P.snap(M)] if full else []
    while M.s<q:
        M.step();assert M.t<=len(F)+2
        if full:H.append(P.snap(M))
    assert (M.s==q)==(w is not None)
    if not full:return M.s==q
    z=Q.packet(P.build(E,F,H,1,w))
    assert Q.qcheck(E,U,Q.mark(F),bytearray(),z,ep)
    return z
def enc(*cs):return tuple(N.encode_formula(cs))
# Exhaust finite parser semantics against exact literal raw verifier.
def accept(F):
    s=START
    for b in F:s=step(s,b)
    return end(s)
clauses=[(),((0,0),),((0,1),),((1,0),),((1,1),),((0,0),(1,1)),((1,1),(1,0)),((0,1),(0,0))]
controls=0
for n in range(4):
 for C in product(clauses,repeat=n):
    F=enc(*C);assert accept(F)==(choose(F) is not None);controls+=1
    for G in (F+(0,),F+(1,1,1),F[:-1]):
        assert accept(G)==(choose(G) is not None);controls+=1
print('literal parser and both constant-witness checks',controls,flush=True)
# Code-observing generators; each pass sees complete E and earlier full Q.
# The first query searches a changing old-compiler escape by opposite-order
# tautology. Fallback must YES independently of code. Residual queries mix
# both signs, defeating the fallback, and must be promoted.
tau=((0,1),(0,0));tau2=((1,0),(1,1));pos0=enc(((0,0),),((1,1),))
pos1=enc(((0,1),),((1,0),));neg=enc(((0,0),),((0,1),))
def make_queries(E,ep,B):
    q,rows=ep
    F=enc(tau if (q+rows[0].dest)%2 else tau2)
    z=replay(E,ep,F,B);items=[(F,z)]
    # hostile code inspection chooses a literal residual key by whether
    # the machine actually accepts the formerly absent core.
    if replay(E,ep,pos0,B,False):F=pos1
    else:F=pos0
    z=replay(E,ep,F,B);items.append((F,z))
    if Q.decode(E,Q.mark(F),U,z,ep).yes:
        F=neg
    else:F=F  # exact currently negative duplicate
    z2=replay(E,ep,F,B);items.append((F,z2))
    assert len(z2)>0
    return items
B={};passes=[];hits=checks=bits=0
for r in range(4):
    E,ep=compile(B);items=make_queries(E,ep,B);failed=[]
    for F,z in items:
        bits+=len(z)
        # actual extractor sees full code, exact terminal and packet length
        rec=Q.decode(E,Q.mark(F),U,z,ep);assert rec is not None
        guess=(ep[0]+len(z)+rec.t+ep[1][0].dest)%2
        for candidate in ((guess,1-guess),(1-guess,guess),(guess,),(1-guess,)):
            c=Q.mark(candidate)
            if not Q.qcheck(E,U,Q.mark(F),c,z,ep):
                assert Q.val(Q.mark(F),c) and choose(F) is None and F not in B
                failed.append((F,candidate))
            checks+=1
    passes.append((ep[0],tuple(Q.decode(E,Q.mark(F),U,z,ep).yes for F,z in items),len(failed)))
    if not failed:break
    for F,w in failed:
        if F not in B:B[F]=w;hits+=1
assert not failed and hits==2 and len(passes)==3
print('hostile exact source passes',passes,'promotions',hits,'Q challenge checks',checks,'packed bits',bits,flush=True)
# Actual escape for ANY compiled finite residual table; construct different
# mixed-sign SAT raw with > longest dictionary length so exact trie misses.
for dic in ({},B):
    E,ep=compile(dic);n=ep[0]
    F=pos0+tuple(N.encode_formula([tau]))*(1+max(map(len,dic),default=0)//len(N.encode_formula([tau])))
    assert F not in dic and choose(F) is None
    assert Q.val(Q.mark(F),Q.mark((0,1)))
    assert not replay(E,ep,F,dic,False)
    Fq=pos0+tuple(N.encode_formula([tau]))*(n+1)
    assert Q.val(Q.mark(Fq),Q.mark((0,1))) and choose(Fq) is None
    assert not replay(E,ep,Fq,dic,False)
    # Old tautological escape cannot work: every tautology valid with any assignment.
    assert replay(E,ep,enc(tau2),dic,False)
print('exact residual escape and former tautological escape blocked',2,flush=True)
