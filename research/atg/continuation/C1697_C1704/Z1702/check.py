"""Actual finite native lookup-table fixtures; not full all-input NCO model."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1139_corrected_bound_bridge'))
from native_wrapper1130 import Machine,Row,scan_index,serialize,parse,width,encode_formula,raw_verify
def make(keys, default):
    tr=[{}];sig={}
    for F,b in keys:
        s=0
        for a in F:
            if a not in tr[s]:tr[s][a]=len(tr);tr.append({})
            s=tr[s][a]
        sig[s]=b
    q=len(tr)
    stay=(0,)*5+(1,)+(1,)*5;adv=(0,)*5+(2,)+(1,)*5
    def row(s,a):
        if a==0:return Row(0,adv)
        if a==3:return Row(q if sig.get(s,default) else q+1,stay)
        if a-1 not in tr[s]:return Row(q if default else q+1,stay)
        return Row(tr[s][a-1],adv)
    rows=tuple(row(s,a) for s in range(q) for a in range(4) for _ in range(243))
    E=serialize(rows,q,5)
    assert len(E)==q+1+972*q*(width(q)+22)+1
    assert parse(E,5)==(q,rows)
    return E,q,rows
def run(F,q,rows):
    M=Machine(F,5,q,lambda s,a,w:rows[scan_index(s,a,w)])
    M.run(len(F)+2)
    assert M.s>=q and M.t<=len(F)+2
    return M.s==q,M.t
def sat(F,v):return any(raw_verify(F,w) for w in product((0,1),repeat=v))
# Several finite truthful dictionaries of genuine raw CNFs.
F0=encode_formula([[(0,1)],[(0,0)]])
pool=[]
for v in (1,2):
    for a in product((0,1),repeat=v):
        F=encode_formula([[(i,b)] for i,b in enumerate(a)])
        G=F+encode_formula([[(v-1,1-a[-1])]])
        pool.extend([(F,v),(G,v)])
# Both lanes: decision table default YES; verification table (empty guess)
# accepts precisely listed negative formulas and defaults reject.
def pair(F,pi=()):return (1,)*len(F)+(0,)+F+pi
runs=rank_checks=codebits=0
for size in (2,4,8,12):
    old=pool[:size]
    entries=[(F,sat(F,v)) for F,v in old]
    E,q,rows=make(entries,True);codebits+=len(E)
    NE,nq,nrows=make([(pair(F),not b) for F,b in entries],False);codebits+=len(NE)
    for F,b in entries:
        z,t=run(F,q,rows);assert z==b;runs+=1
        yes,T=run(pair(F),nq,nrows);assert yes==(not b);runs+=1
        # Full original record has rank header even if elapsed is tiny.
        for statect,N,elapsed in ((q,len(F),t),(nq,len(pair(F)),T)):
            rank=(statect+2)*width(statect)
            full=rank+(elapsed+1)*(statect+N+4+15*(elapsed+1))+1
            assert full>=rank>=statect;rank_checks+=1
        yes,_=run(pair(F,(1,)),nq,nrows);assert not yes;runs+=1
    G=F0+encode_formula([[(0,0),(0,1)]])*100
    assert not sat(G,1) and all(len(G)>len(F) for F,_ in old)
    assert run(G,q,rows)[0] and not run(pair(G),nq,nrows)[0];runs+=2
print('actual native code bits',codebits,'native terminal runs',runs,'rank-header lower-bound controls',rank_checks)
