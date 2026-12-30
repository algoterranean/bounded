"""Actual guarded cubic Tseitin two-copy functionality, explicit F2 sparse PC,
Hakoniemi support-restricted interpolation, then genuine native Q replies."""
from pathlib import Path
from itertools import product
from collections import deque
import sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2001_C2008'/'G2004'))
import packed_q as Q
N=Q.N
# F2 formal polynomial = set of monomials with coefficient 1.
one=frozenset([()]);zero=frozenset()
def var(v):return frozenset([(v,)])
def times(a,b):
    out=set()
    for x in a:
        for y in b:
            m=tuple(sorted(x+y))
            if m in out:out.remove(m)
            else:out.add(m)
    return frozenset(out)
def mul(a,v):return times(a,var(v))
def subst(p,r):
    out=set()
    for mon in p:
        if any(v in r and not r[v] for v in mon):continue
        m=tuple(v for v in mon if v not in r)
        if m in out:out.remove(m)
        else:out.add(m)
    return frozenset(out)
def clausepoly(c):
    p=one
    for v,b in c:p=times(p,one^var(v) if b else var(v))
    return p
def verify(axioms,R,empty=True):
    for j,row in enumerate(R):
        tag=row[0];p=row[-1]
        if tag=='a':assert p==axioms[row[1]]
        elif tag=='x':assert row[1]<j and row[2]<j and p==R[row[1]][-1]^R[row[2]][-1]
        elif tag=='m':assert row[1]<j and p==mul(R[row[1]][-1],row[2])
        elif tag=='z':assert p==zero
        else:raise AssertionError(tag)
    if empty:assert R[-1][-1]==one
def build(edges):
    n=max(max(e) for e in edges)+1;m=len(edges);w=m+1;z=0
    A=[];blocks=[]
    for v in range(n):
        inc=[j+1 for j,e in enumerate(edges) if v in e];assert len(inc)==3
        ids=[];charge=(v==0)
        for b in product((0,1),repeat=3):
            if sum(b)%2==charge:continue
            ids.append(len(A));A.append([(z,False)]+[(e,not t) for e,t in zip(inc,b)])
        blocks.append(ids)
    H=A+[[(v+w,b) for v,b in c] for c in A]
    q0=2*w;q1=2*w+1
    H.extend([[(q0,True),(q1,True)],[(q0,False),(0,False)],[(q0,False),(w,True)],
             [(q1,False),(0,True)],[(q1,False),(w,False)]])
    ax=list(map(clausepoly,H));R=[('a',i,p) for i,p in enumerate(ax)]
    def xx(a,b):
        R.append(('x',a,b,R[a][-1]^R[b][-1]));return len(R)-1
    def mm(a,v):
        R.append(('m',a,v,mul(R[a][-1],v)));return len(R)-1
    Z=[]
    for side in (0,1):
        rows=[]
        for v,ids in enumerate(blocks):
            inds=[j+side*len(A) for j in ids]
            cur=inds[0]
            for p in inds[1:]:cur=xx(cur,p)
            zz=side*w
            expect=frozenset(tuple(sorted((zz,j+1+side*w))) for j,e in enumerate(edges) if v in e)
            if v==0:expect^=var(zz)
            assert R[cur][-1]==expect
            rows.append(cur)
        cur=rows[0]
        for j in rows[1:]:cur=xx(cur,j)
        assert R[cur][-1]==var(side*w);Z.append(cur)
    j=len(A)*2
    a=xx(j+2,mm(Z[1],q0));b=xx(j+3,mm(Z[0],q1))
    assert R[a][-1]==var(q0) and R[b][-1]==var(q1)
    c=xx(j,a);c=xx(c,b);c=xx(c,mm(a,q1))
    verify(ax,R)
    return A,H,ax,R,w,q0,q1
def restrict(ax,R,r):
    ax1=[subst(p,r) for p in ax];out=[];mp=[]
    for row in R:
        tag=row[0];p=subst(row[-1],r)
        if tag=='a':new=('a',row[1],p)
        elif tag=='x':new=('x',mp[row[1]],mp[row[2]],p)
        elif tag=='m':
            v=row[2]
            if v in r:
                if r[v]:mp.append(mp[row[1]]);continue
                new=('z',zero)
            else:new=('m',mp[row[1]],v,p)
        else:new=('z',zero)
        mp.append(len(out));out.append(new)
    verify(ax1,out);return ax1,out
def saturate(ax,S,V):
    # Hakoniemi Alg1: support S, larger S-hat=S∪xS; S monomials lower.
    S=set(S)|{()}|set().union(*ax)
    order=lambda mon:(mon not in S,len(mon),mon)
    R=[('a',j,p) for j,p in enumerate(ax)]
    pending=deque(range(len(R)));basis={}
    while pending:
        k=pending.popleft();p=R[k][-1]
        while p and max(p,key=order) in basis:
            j=basis[max(p,key=order)];p=p^R[j][-1]
            R.append(('x',k,j,p));k=len(R)-1
        if not p:continue
        lm=max(p,key=order);basis[lm]=k
        if p==one:
            verify(ax,R);return True,R
        if p<=S:
            for v in V:
                R.append(('m',k,v,mul(p,v)));pending.append(len(R)-1)
    verify(ax,R,False);return False,R
def fork(ax,R,w,q0,q1):
    rr={q0:True,q1:False};ax1,R1=restrict(ax,R,rr)
    sides=[[],[]]
    for p in ax1:
        if not p:continue
        vs={v for mon in p for v in mon}
        j=0 if all(v<w for v in vs) else 1
        assert all((v<w)==(j==0) for v in vs)
        sides[j].append(p)
    result=[]
    for j in (0,1):
        vset=set(range(j*w,(j+1)*w))
        S={tuple(v for v in mon if v in vset) for row in R1 for mon in row[-1]}
        ans,PP=saturate(sides[j],S,vset);result.append((ans,len(PP),len(S)))
    assert result[1][0] and not result[0][0]
    # Right copy assigned z'=1 is infeasible, hence all satisfying A have z=0.
    return result
k4=list((i,j) for i in range(4) for j in range(i+1,4))
prism=[(i,(i+1)%3) for i in range(3)]+[(i+3,(i+1)%3+3) for i in range(3)]+[(i,i+3) for i in range(3)]
checks=total=terms=rawbits=branches=0
for E in (k4,prism):
    A,H,ax,R,w,q0,q1=build(E);fr=fork(ax,R,w,q0,q1)
    F=N.encode_formula(A);U=N.encode_formula(H)
    x=[0]*w
    assert N.raw_verify(F,x) and not N.raw_verify(U,[0]*(2*w+2));checks+=2
    # Restriction certifying actual Γ: z=1, z'=0, q1 true, x' arbitrary.
    original=[[(v,b) for v,b in c if v!=0] for c in A]
    assert all(c[0]==(0,False) for c in A)
    r={0:True,w:False,q0:False,q1:True}|{i:False for i in range(w+1,2*w)}
    restricted=[]
    for c in H:
        if any(v in r and r[v]==b for v,b in c):continue
        restricted.append([(v,b) for v,b in c if v not in r])
    assert restricted==original
    print('cubic graph',len(E),'raw F/U',len(F),len(U),'PC lines',len(R),
          'monomial records',sum(len(p[-1]) for p in R),'support split',fr)
    total+=len(R);terms+=sum(len(p[-1]) for p in R);rawbits+=len(F)+len(U);branches+=sum(z[1] for z in fr)
    # actual immediate YES packet, witness produced using extracted z plus known default hidden x=0
    code=N.serialize((N.Row(1,(0,)*5+(1,)*6),)*972,1,5)
    q,tab=N.parse(code,5);M=N.Machine(F,5,q,lambda s,a,w:tab[N.scan_index(s,a,w)])
    hist=[Q.snap(M)];M.step();hist.append(Q.snap(M))
    rec=Q.build(code,F,hist,1,x)
    assert Q.check_q(code,Q.mark(F),Q.mark([1]),Q.mark(()),rec);checks+=1
    bad=Q.build(code,F,hist,1,[1]+[0]*(w-1))
    assert not Q.check_q(code,Q.mark(F),Q.mark([1]),Q.mark(()),bad);checks+=1
print('new old native checks',checks,'PC lines',total,'monomial records',terms,'raw bits',rawbits,'saturation records',branches)
