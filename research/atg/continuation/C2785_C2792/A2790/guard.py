"""Literal native prefix comparator + restart preserving the original source."""
import sys
from itertools import product
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import Row,Machine,parse,serialize,scan_index,encode_formula,constant_output,raw_verify

def guarded(e, target):
    old,rows=parse(e,2)
    # state 0 enter left, prefix states 1..len(target)+1, rewind last
    rewind=len(target)+2
    offset=rewind+1
    q=offset+old
    rr=[]
    for z,a,w in product(range(q),range(4),product(range(3),repeat=2)):
        if z>=offset:
            r=rows[scan_index(z-offset,a,w)]
            rr.append(Row(offset+r.dest,r.actions))
            continue
        dest=rewind; im=1
        if z==0:
            dest,im=(1,2) if a==0 else (rewind,1)
        elif z==rewind:
            dest,im=(offset,1) if a==0 else (rewind,0)
        else:
            i=z-1
            if i==len(target):
                dest=q+1 if a==3 else rewind
            elif a==target[i]+1:
                dest,im=z+1,2
        rr.append(Row(dest,tuple(w)+(im,1,1,0)))
    return serialize(rr,q,2)

def actual(e, F):
    q,rs=parse(e,2); M=Machine(F,2,q,lambda z,a,w:rs[scan_index(z,a,w)])
    M.run(10000)
    assert M.s>=q
    return (M.s==q,tuple(M.out),M.t)

def main():
    # exhaustive bit words, arbitrary zero length and proper prefix cases
    words=[z for n in range(5) for z in product((0,1),repeat=n)]
    old=constant_output((1,0),True)
    checks=0
    for target in words:
        e=guarded(old,target)
        for F in words:
            yes,out,t=actual(e,F)
            if F==target:
                assert not yes and out==() and t==len(F)+2
            else:
                assert yes and out==(1,0)
                assert t<=2*len(target)+6
            checks+=1
    # original genuine legal satisfiable/unsatisfiable formula words
    F=encode_formula([[(0,True)]])
    G=encode_formula([[(0,False)]])
    H=encode_formula([[(0,True)],[(0,False)]])
    assert raw_verify(F,[1]) and not raw_verify(H,[1]) and not raw_verify(H,[0])
    e=guarded(constant_output((1,),True),F)
    assert actual(e,F)[:2]==(False,())
    assert actual(e,G)[:2]==(True,(1,))
    assert actual(e,H)[:2]==(True,(1,)) # toy source NOT claimed sound
    print('literal native exact-match/restart checks',checks,'plus 3 actual raw-formula controls')
if __name__=='__main__':main()
