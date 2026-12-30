"""Bounded-degree exact F2 PC proof search, no supplied functionality proof.
Actual raw two-copy CNF over shared seeds and projected witness."""
from pathlib import Path
from itertools import product
from collections import deque
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2889_C2896'/'R2889'))
import pc_seed as P
N,Q=P.N,P.Q
def deg(p):return max(map(len,p),default=0)
def search(ax,V,D):
    # Axioms above degree excluded. Keep genuine original axiom indices.
    R=[('a',i,p) for i,p in enumerate(ax) if deg(p)<=D]
    pending=deque(range(len(R)));basis={}
    while pending:
        i=pending.popleft();p=R[i][-1]
        while p and max(p,key=lambda m:(len(m),m)) in basis:
            j=basis[max(p,key=lambda m:(len(m),m))]
            p=p^R[j][-1];R.append(('x',i,j,p));i=len(R)-1
        if not p:continue
        lm=max(p,key=lambda m:(len(m),m));basis[lm]=i
        if p==P.one:
            P.verify(ax,R);assert all(deg(x[-1])<=D for x in R)
            return True,R,len(basis)
        if deg(p)<D:
            for v in V:
                q=P.mul(p,v);assert deg(q)<=D
                R.append(('m',i,v,q));pending.append(len(R)-1)
    P.verify(ax,R,False);assert all(deg(x[-1])<=D for x in R)
    return False,R,len(basis)
def wrong(vs,f):
    return [list(zip(vs,map(lambda b:not b,t))) for t in product((False,True),repeat=len(vs)) if not f(*t)]
def fixture(op):
    # z,z' are distinct; seeds 2,3 genuinely shared.
    A=wrong([0,2,3],lambda z,a,b:z==op(a,b))
    B=wrong([1,2,3],lambda z,a,b:z==op(a,b))
    H=A+B+[[(4,True),(5,True)],[(4,False),(0,False)],[(4,False),(1,True)],
            [(5,False),(0,True)],[(5,False),(1,False)]]
    ax=list(map(P.clausepoly,H))
    for i in range(6):ax.append(P.var(i)^P.mul(P.var(i),i))
    return A,H,ax
def extract(ax,R,b):
    a1,r1=P.restrict(ax,R,{2:b[0],3:b[1],4:True,5:False})
    sides=[[],[]]
    for p in a1:
        if not p:continue
        vs={v for m in p for v in m}
        if not vs:sides[0].append(p);continue
        s=next(iter(vs));assert s in (0,1) and vs=={s};sides[s].append(p)
    ans=[];rows=0
    for i in (0,1):
        ok,R2,_=search(sides[i],[i],3);ans.append(ok);rows+=len(R2)
    assert sum(ans)==1
    return ans[0],rows
totals=[0]*6
for name,op in [('xor',lambda a,b:a^b),('and',lambda a,b:a and b),('or',lambda a,b:a or b)]:
    A,H,ax=fixture(op);raw=N.encode_formula(H)
    no,R0,b0=search(ax,range(6),2);assert not no
    yes,R1,b1=search(ax,range(6),3);assert yes
    count=0;rr=0;native=0
    for s in product((False,True),repeat=2):
        z,nr=extract(ax,R1,s);assert z==op(*s);rr+=nr
        # specialization of original raw formula preserves z and
        # physically present shared seed coordinates.
        F=N.encode_formula(A+[[(2,s[0])],[(3,s[1])]])
        witness=[z,False,*s]
        assert N.raw_verify(F,witness);count+=1
        if not native:
            code=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*972,1,5)
            q,tab=N.parse(code,5);M=N.Machine(F,5,q,lambda st,a,w:tab[N.scan_index(st,a,w)])
            hist=[Q.snap(M)];M.step();hist.append(Q.snap(M))
            rec=Q.build(code,F,hist,1,witness)
            assert Q.check_q(code,Q.mark(F),Q.mark([1]),Q.mark(()),rec,(q,tab));native+=1
    print(name,'degree2 no',len(R0),b0,'degree3 yes',len(R1),b1,
          'side records',rr,'actual raw bits',len(raw),'Val',count,'Q',native)
    totals=[a+b for a,b in zip(totals,[len(R0),len(R1),rr,len(raw),count,native])]
print('new totals lower degree rows / successful proof rows / side rows / raw bits / Val / Q',totals)
