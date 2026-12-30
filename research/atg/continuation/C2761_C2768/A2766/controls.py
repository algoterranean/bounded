from pathlib import Path
import sys,itertools
b=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(b/'C2009_C2016/G2012'))
import outer as Q
N=Q.N
def raw(cnf):return Q.mark(N.encode_formula(cnf))
f=[[(0,True),(1,False)],[(2,True)]]
checks=0
for w in itertools.product((False,True),repeat=3):
    lens=[]
    for k in range(4):
        cf=f+[[(i,w[i]),(i,w[i])] if i<k else [(i,True),(i,False)] for i in range(3)]
        F=raw(cf);lens.append(len(F))
        for z in itertools.product((False,True),repeat=3):
            expected=all(any(z[i]==v for i,v in c) for c in cf)
            assert Q.val(F,Q.mark(z))==expected
            checks+=1
    assert len(set(lens))==1
print(f'{checks} actual native raw fixed-length prefix-slot valuation checks, 8 chains of 4 equal-sized states.')
