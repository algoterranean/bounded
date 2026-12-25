#!/usr/bin/env python3
"""Concrete standard controls of R598 term; NOT a ground-stage SAT proof."""
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,run,W,cnf,pair,native
from provenance601 import formula,substitute,digest

def mark(w):return (1<<len(w))+sum(int(b)<<i for i,b in enumerate(w))
def unmark(x):return ''.join(str((x>>i)&1) for i in range(x.bit_length()-1)) if x else None
def prefix(z,x):
    old=0
    # Evaluate the exact limited notation recursion bottom-up by depth.
    for j in range(z.bit_length()):
        if old==j and j+2<=x.bit_length() and x>>j&1:old+=1
    return old

def cand(c):
    q=prefix(c,c);off=q+1+(q+1).bit_length()+10;hi=(c>>off)&1;lo=(c>>(off+1))&1
    return q,hi,lo,mark(pair(cnf([[-1]]) if hi else cnf([[1]]),'0' if hi else '1'))
# Reuse actual existing baseline chain/walk controls from checks.py, no new fixture.
def chain(q,act):return table(q,lambda s,i,a,b:(s+1,a,b,1,1,1,act))
def walk(s,i,a,b):
    if s==0:return 1,0,0,2,2,0,0
    if s==1:return 2,1,2,2,1,1,0
    return (3 if (i,a,b)==(1,1,2) else 4),0,0,1,1,1,2

def main():
    native()
    for name,e,expected in [('baseline_chain_emit0',chain(1,1),True),('baseline_chain_emit1',chain(1,2),True),('baseline_walk_idle_start',table(3,walk),False)]:
        q,h,l,t=cand(mark(e));assert q==read_table(e)[0];y=unmark(t);hit=W(e,y)
        assert hit==expected and (not(h or l) or hit)
        print(name,'q',q,'hi',h,'lo',l,'T598',t,'baseline_actual_W',hit)
    M=json.loads((HERE/'native598.json').read_text());B=json.loads((HERE/'native598_proposed_basis.json').read_text())
    for rr in M['records']:
        p=rr['provenance'];sch=B['schemas'][p['schema_id']];assert p['status']=='conditional';assert p['schema_sha256']==digest(sch);assert rr['formula']==substitute(sch['formula'],p['substitution']);formula(rr['formula'],B['signature'])
    print('exact literal substitutions and digests checked',len(M['records']),'all conditional; no native PV function/proof authentication claimed')
if __name__=='__main__':main()
