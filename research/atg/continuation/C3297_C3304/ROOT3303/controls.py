"""Native small control of verified-output universal portfolio inversion.
Toy NOT permutation is NOT asserted one-way; actual raw CNF/physical machines.
"""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def raw(f):return tuple(N.encode_formula(f))
def f(x):return x^1
def query(y):
    # Actual inversion formula f(x)=y with trial prefix x=0.
    return raw([[(0,1-y)],[(0,0)]])
def truth(F):
    return any(N.raw_verify(F,(x,))for x in (0,1))

def trie_codes(mapping):
    # A genuine dense five-tape literal finite parser/selector on two raws.
    prefixes={()}
    for s in mapping:prefixes.update(s[:i]for i in range(len(s)+1))
    pref=sorted(prefixes,key=lambda x:(len(x),x));idx={p:i+1 for i,p in enumerate(pref)}
    loop=len(pref)+1;q=loop+1;dest=[]
    for s in range(q):
      for a in range(4):
        for _ in range(3**5):
            mv=1
            if s==0 and a==0:ds=idx[()];mv=2
            elif s==loop or s==0:ds=loop
            else:
                p=pref[s-1]
                if a in (1,2) and p+(a-1,)in idx:ds=idx[p+(a-1,)];mv=2
                elif a==3 and p in mapping:ds=q if mapping[p] else q+1
                else:ds=loop
            dest.append(N.Row(ds,(0,)*5+(mv,)+(1,)*5))
    E=N.serialize(dest,q,5);assert N.parse(E,5)==(q,tuple(dest))
    return E,N.parse(E,5)
def trivial(yes):
    E=N.serialize([N.Row(1 if yes else 2,(0,)*5+(1,)+(1,)*5) for _ in range(4*3**5)],1,5)
    return E,N.parse(E,5)
def nop():
    E=N.serialize([N.Row(0,(0,)*5+(1,)+(1,)*5) for _ in range(4*3**5)],1,5)
    return E,N.parse(E,5)

def run(code,F,d):
    E,(q,rows)=code;M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    hist=[Q.snap(M)];cap=(len(F)+2)**d
    while M.s<q and M.t<cap:M.step();hist.append(Q.snap(M))
    if M.s<q:
        assert len(hist)==cap+1 and all(r[1]<q for r in hist)
        return None,hist
    return M.s==q,hist

def invert(menu,y,d):
    for code in menu:
        verdict,_=run(code,query(y),d)
        if verdict is None:continue
        x=0 if verdict else 1
        if f(x)==y:return x
    return None

mapping={query(y):truth(query(y)) for y in (0,1)}
good=trie_codes(mapping);liar=trivial(True);slow=nop()
assert all(invert([slow,liar,good],y,1)==1-y for y in (0,1))
hard=next(y for y in (0,1)if invert([liar,slow],y,1)is None)
assert all(run(code,query(hard),1)[0]!=truth(query(hard))for code in (liar,slow))
# Actual wrong terminal and timeout rows in the same original native format.
badF=query(hard);E,p=liar;v,h=run(liar,badF,1)
rec=Q.build(E,badF,h,1,(0,))
assert Q.check_trace(E,Q.mark(badF),rec.t,rec.trace,rec.yes,p)
assert Q.check_clock(len(badF),rec.t,rec.d,rec.clock)
assert not truth(badF)
# Actual good terminal both signs; full historic Q with genuine assignment.
for y in (0,1):
    F=query(y);E,p=good;v,h=run(good,F,1);assert v==truth(F)
    rec=Q.build(E,F,h,1,(0,)if v else ())
    assert Q.check_q(E,Q.mark(F),Q.mark((1,)),Q.mark((0,)),rec,p)
print('native actual inversion query lengths',*[len(query(y))for y in (0,1)],'finite exact prover/inverter controls',2,'failed portfolio image',hard,'wrong terminal and full live timeout faults',2)
# Exact degree/code size arithmetic in the asymptotic construction, no claim
# these tiny fixtures are secure or a practical universal TM enumeration.
for c in (4,6,8):
    for m,d in product(range(1,21),repeat=2):
        s=m+d+3;n=s**c;assert m<=s and d<=s and n>=s
        assert (n+1).bit_length()>=s.bit_length()
print('simultaneous menu arithmetic controls',3*20*20)
