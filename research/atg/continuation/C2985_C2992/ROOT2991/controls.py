"""Real old raw/3CNF literals and complete native Q reply-coherence controls."""
from pathlib import Path
from contextlib import redirect_stdout
from itertools import product
import sys,io
base=Path(__file__).resolve().parents[2]
source=base/'C2977_C2984/ROOT2983/controls.py'
env={'__file__':str(source)}
with redirect_stdout(io.StringIO()):
    exec(source.read_text(),env)
compile3,lift,project,width,parse=map(env.__getitem__,('compile3','lift','project','width','parse'))
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
counts={'actual_Q_pass':0,'actual_Q_reject':0,'raw_Val_checks':0,'memo_repeat':0}

def rec(F,sign,assignment=()):
    E=N.serialize([N.Row(1 if sign else 2,(0,0,0,0,0,1,1,1,1,1,1))]*N.SCAN_D,1,5)
    p=N.parse(E,5);assert p
    q,rows=p;M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[Q.snap(M)];M.step();H.append(Q.snap(M))
    return E,p,Q.build(E,F,H,2,assignment)
def check(F,full,challenge,expected):
    E,p,packet=full
    v=Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(challenge),packet,p)
    assert v==expected
    counts['actual_Q_pass' if expected else 'actual_Q_reject']+=1

for F0 in [
    [[(0,True),(1,False),(0,False),(1,True)]],
    [[(0,True),(1,True),(0,True),(1,True)],[(0,False)]],
    [[(0,True),(1,True),(0,True),(1,True)],[[]][0]],
    [[(0,True)]*4,[(0,False)]],
]:
    F=N.encode_formula(F0);B,n,g=compile3(F)
    allw=list(product((False,True),repeat=n))
    W=[w for w in allw if N.raw_verify(F,w)]
    counts['raw_Val_checks']+=len(allw)
    sign=bool(W)
    Bw=lift(W[0],n,g) if W else ()
    Aw=project(Bw,n) if W else ()
    br=rec(B,sign,Bw);ar=rec(F,sign,Aw)
    memo={}
    for w in [(),*allw,(),*allw]:
        bw=lift(w,n,g)
        k=(B,bw)
        if k in memo: counts['memo_repeat']+=1
        else: memo[k]=br
        assert memo[k] is br
        check(B,memo[k],bw,True)
        check(F,ar,w,True)
    if W:
        # False-NO on dummy challenge can pass; same immutable NO on mapped
        # genuine witness is rejected in both raw encodings.
        badB=rec(B,False);badA=rec(F,False)
        dummyB=lift((),n,g)
        # malformed-width source lift can accidentally give a valid B witness;
        # use original actual marked empty challenge as dummy on both.
        check(B,badB,(),True)
        check(F,badA,(),True)
        check(B,badB,lift(W[0],n,g),False)
        check(F,badA,W[0],False)
print(counts)
