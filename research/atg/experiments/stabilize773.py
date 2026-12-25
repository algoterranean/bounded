#!/usr/bin/env python3
"""Finite control of E773 compact-projection closure using native raw CNF verifier.
Projected states only; no native machine histories are claimed by this script."""
from pathlib import Path
import sys,hashlib,random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,V

def closure(q,fn,B):
    ledger={}; seen=[set() for _ in range(q+1)]; passes=0; all_keys=set()
    while True:
        passes+=1;prefix=[];restart=False;pairs=[]
        for i in range(q):
            seen[i].add(tuple(prefix))
            F,a=fn(i,tuple(prefix))
            all_keys.add(F)
            pairs.append((F,a))
            if V(F,a) and F not in ledger:
                ledger[F]=a;restart=True;break
            label=F in ledger;out=ledger.get(F,'')
            # Only compact metadata, not a synthetic trace.
            tail=('accept' if label else 'reject',0,0,0,'blank',out)
            prefix.append((F,a,label,out,B.bit_length(),B,len(F),tail))
        if not restart:
            seen[q].add(tuple(prefix))
            assert all(not V(F,a) or (F in ledger and V(F,ledger[F])) for F,a in pairs)
            break
        assert passes<=2**q
    assert all(len(vals)<=2**i for i,vals in enumerate(seen))
    assert len(ledger)<=2**q-1
    return passes,len(ledger),len(all_keys),max(map(len,seen))

def binary_tree(q,B):
    # q-1 levels, one final challenge that upgrades deepest zero.
    # Exact tree key encoded by repetitions of the native positive unit for name1.
    def fn(i,p):
        if i<q-1:
            bits=tuple(h[2] for h in p)
            tag=(1<<i)+sum(int(b)<<(i-1-j) for j,b in enumerate(bits))
            # Fixed B used as compact binary metadata; not materialized.
            return cnf([[1]]*(tag+(B.bit_length()%3))), '0'
        for h in reversed(p):
            if not h[2]:return h[0],'1'
        return p[0][0],'0'
    r=closure(q,fn,B)
    assert r[1]==2**(q-1)-1 and r[0]==2**(q-1),r
    return r

def main():
    controls=[];B=77**13
    for q in range(2,9):controls.append((q,binary_tree(q,B)))
    rng=random.Random(773);passes=upgrades=0
    formulas=['',cnf([[]]),cnf([[1]]),cnf([[-1]]),cnf([[1,-1]]),cnf([[2]]),cnf([[1,2],[-1,2]]),'010']
    assignments=['','0','1','00','01','10','11']
    for _ in range(200):
        q=rng.randrange(1,9);salt=rng.randbytes(8)
        def fn(i,p):
            h=hashlib.sha256(salt+str(i).encode()+repr(p).encode()).digest()
            return formulas[h[0]%len(formulas)],assignments[h[1]%len(assignments)]
        r=closure(q,fn,B);passes+=r[0];upgrades+=r[1]
    # A later different valid witness must not overwrite first.
    raw=cnf([[1,-1]])
    calls=closure(4,lambda i,p:(raw,'1' if i==0 else '0'),B)
    assert calls[1]==1 and calls[0]==2
    print('E773 stable compact projections: 200 deterministic ledgers,',passes,'passes,',upgrades,'permanent upgrades; deep-key tree controls',controls,'; first-valid witness frozen PASS')
if __name__=='__main__':main()
