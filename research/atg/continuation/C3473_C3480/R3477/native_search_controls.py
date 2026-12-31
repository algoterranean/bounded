"""Actual native mode-search programs, supplied tiny stage roster.
Tests exact validation and physical cap, not exhaustive program enumeration.
"""
from producer import *
from itertools import product
def raw_of(f):
    return mark(N.encode_formula([tuple((abs(p)-1,p>0)for p in c)for c in f]))
def printer(packet,yes=True):
    q=max(1,len(packet))
    rows=[N.Row(s+1 if s+1<q else (q if yes else q+1),(w,v,1,1,1,1+packet[s] if s<len(packet) else 0))
          for s,a,w,v in product(range(q),range(4),range(3),range(3))]
    E=N.serialize(rows,q,2);assert N.parse(E,2)
    return E
def checked(raw,p):
    if not p:return None
    if p[0]:
        if len(p)>1 and p[-1]==1 and N.raw_verify(raw[:-1],p[1:-1]):return True
    elif check_er_native(raw,p[1:]):return False
    return None

def simulate(raw,E,T):
    M0=N.parse(E,2)
    if not M0:return None,0
    q,rows=M0
    M=N.Machine(raw[:-1],2,q,lambda s,a,w: rows[N.scan_index(s,a,w)])
    M.run(T)
    return (checked(raw,bytes(M.out)) if M.s==q else None),M.t

cases=tests=elapsed=accepts=0
for f in [[],[[]],[(1,)],[(1,),(-1,)],[(1,2),(-1,2),(1,-2),(-1,-2)],[(1,2),(-1,2)]]:
    raw=raw_of(f);packet,_,_=produce(raw)
    E=printer(packet)
    roster=[E,printer(bytes([not packet[0]])+packet[1:]),printer(packet[:-1]),printer(packet,False),printer(b''),tuple(E[:-1])]
    # wrong sign tag is not trusted, and a valid packet on a NO
    # terminal is not accepted by the chosen search contract.
    for i,P in enumerate(roster):
        for T in [0,len(packet)-1,len(packet),len(packet)+1]:
            sig,t=simulate(raw,P,T);tests+=1;elapsed+=t
            if sig is not None:
                assert sig==bool(packet[0]);accepts+=1
                if i==0:assert T>=len(packet)
    cases+=1
print('actual native candidate codes',cases,'bounded physical stage trials',tests,'accepted signs',accepts,'simulated elapsed',elapsed)
