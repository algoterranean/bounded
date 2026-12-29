"""Finite native terminal-cap / chart / self-reduction calibration.  The fixed
trie is correct only on its supplied finite catalogue, not a SAT algorithm."""
from pathlib import Path
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def raw(C): return tuple(N.encode_formula(C))
def marked(f): return Q.mark(f)
def truth(f):
    return next((w for w in itertools.product((0,1),repeat=2) if Q.val(marked(f),Q.mark(w))),None)
def fixed_code(forms):
    names=[('begin',),()]; ids={x:i for i,x in enumerate(names)}
    for f in forms:
        for j in range(1,len(f)+1):
            if f[:j] not in ids: ids[f[:j]]=len(names); names.append(f[:j])
    q=len(names); rows=[]
    for idx in range(q):
        for a in range(4):
            if idx==0: dest,move=1,2
            elif a in (1,2) and names[idx]+(a-1,) in ids:
                dest,move=ids[names[idx]+(a-1,)],2
            elif a==3 and names[idx] in forms and forms[names[idx]] is not None:
                dest,move=q,1
            else:dest,move=q+1,1
            rows.extend([N.Row(dest,(0,)*5+(move,)+(1,)*5)]*243)
    E=N.serialize(tuple(rows),q,5)
    assert N.parse(E,5)==(q,tuple(rows))
    return E,q,tuple(rows)
def prefix(C,p):return raw(C+tuple(((i,b),) for i,b in enumerate(p)))
base=(((0,1),),((1,0),))
prefixes=[p for j in range(3) for p in itertools.product((0,1),repeat=j)]
F={prefix(base,p):truth(prefix(base,p)) for p in prefixes}
# Actual same-code chart: x=0 accepted, x=1 accepted, x=2 rejected;
# values represent 2-bit width naturally, all stated signs standard Val.
chain=[raw(base),raw(base+(((0,1),(0,0)),)),raw(base+(((0,0),),))]
F.update({f:truth(f) for f in chain})
E,q,rs=fixed_code(F);u=Q.mark((1,)*2);B=max(map(len,F));C=B+2
stats=[0,0,0,0]
def replay(f,cap):
    M=N.Machine(f,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[P.snap(M)]
    while M.s<q and M.t<cap:M.step(); rows.append(P.snap(M))
    if M.s<q:return None
    return M.s==q,rows
for f,w in F.items():
    b,rows=replay(f,C);assert b==(w is not None)
    t=len(rows)-1;assert replay(f,t-1) is None
    z=Q.packet(P.build(E,f,rows,2,w if b else None))
    for x in itertools.product((0,1),repeat=2):
        assert Q.qcheck(E,u,marked(f),Q.mark(x),z,(q,rs))
        stats[3]+=1
    stats[0]+=1;stats[1]+=len(z);stats[2]+=t
p=()
while len(p)<2:
    b,_=replay(prefix(base,p+(0,)),C)
    p=p+(0 if b else 1,)
    assert replay(prefix(base,p),C)[0]
assert Q.val(marked(prefix(base,())),Q.mark(p)) and p==(1,0)
chart=[replay(f,C)[0] for f in chain];assert chart==[True,True,False]
i=next(i for i in range(2) if chart[i] and not chart[i+1]);assert i==1
print('same native code',len(E),'bits; common length/cap',B,C,'actual Q packets/bits/steps/challenges',stats,'forced witness',p,'chart',chart)
