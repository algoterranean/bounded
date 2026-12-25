"""E413 finite control: accepting-bit structural propagation while the product path
is not selected. Uses actual native table/read_table; relaxes unrelated scan,
tape, output verifier gates, so the tested contradiction uses only control gates.
This is not a verifier for arbitrary full native Tseitin CNF.
"""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "baseline" / "Track_A"))
from checks import table, read_table

class CNF:
    def __init__(self):
        self.n=0; self.cl=[]
    def var(self):
        self.n+=1; return self.n
    def add(self,*lits): self.cl.append(tuple(dict.fromkeys(lits)))
    def AND(self,*xs):
        g=self.var()
        for x in xs:self.add(-g,x)
        self.add(g,*(-x for x in xs));return g
    def OR(self,*xs):
        g=self.var()
        for x in xs:self.add(g,-x)
        self.add(-g,*xs);return g
    def up(self):
        A={}
        while True:
            changed=False
            for C in self.cl:
                if any(abs(l) in A and A[abs(l)]==(l>0) for l in C):continue
                free=[l for l in C if abs(l) not in A]
                if not free:return None
                if len(free)==1:
                    l=free[0];A[abs(l)]=l>0;changed=True
            if not changed:return A

cases=0
for z in product((0,1),repeat=2):
    W=2;k=2;q=(k+1)*W
    def rule(s,i,a,b):
        j,p=divmod(s,W)
        dst=(j+1)*W+(p^z[j]) if j<k else q+1
        return dst,a,b,1,1,1,0
    e=table(q,rule)
    assert read_table(e)
    _,rules=read_table(e)
    cn=CNF()
    T=k+2
    # D static destination flags from actual parsed native rows.
    D={}
    for j,c,v in product(range(q),range(36),range(q+2)):
        D[j,c,v]=cn.var()
        cn.add(D[j,c,v] if rules[36*j+c][0]==v else -D[j,c,v])
    S=[[cn.var() for _ in range(q+2)]]
    for j in range(q+2):
        cn.add(S[0][j] if j==0 else -S[0][j])
    for i in range(T):
        scan=[cn.var() for _ in range(36)] # deliberately not selected
        active={(j,c):cn.AND(S[i][j],scan[c]) for j,c in product(range(q),range(36))}
        nxt=[]
        for v in range(q+2):
            terms=[cn.AND(active[j,c],D[j,c,v]) for j,c in product(range(q),range(36))]
            if v in (q,q+1):terms.append(S[i][v])
            nxt.append(cn.OR(*terms))
        S.append(nxt)
    verifier=cn.var() # deliberately unknown
    success=cn.AND(S[T][q],verifier)
    a=cn.up();assert a is not None
    # The immediately derived invariants cover all states outside each live layer.
    for i in range(1,k+1):
        outside=[v for v in range(q+2) if not i*W<=v<(i+1)*W]
        assert all(a.get(S[i][v]) is False for v in outside)
    # The actual endpoint was never positively selected by these propagations.
    actual=k*W+(sum(z)%2)
    assert a.get(S[k][actual]) is not True
    assert a.get(S[T][q]) is False
    assert a.get(success) is False
    cn.add(success)
    assert cn.up() is None
    cases+=1
print(f"E413 controls passed: {cases} actual native permutation tables; control-only unit contradiction without selecting endpoint")
