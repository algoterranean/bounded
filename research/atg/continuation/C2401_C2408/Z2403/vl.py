"""Cook–Nguyen (9.31) UniCONN witness, thesis SinglePATH, actual native
input-only parity calibration and genuine prefix raw CNFs.
"""
from pathlib import Path
import sys
from itertools import product,combinations
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def pair(x,y):return (x+y)*(x+y+1)+2*y
def seq(z,Y):
    Y=set(Y);length=max(Y,default=-1)+1
    return next((x for x in range(length) if pair(z,x) in Y),length)
def out(a,E):return all(sum((x,y) in E for y in range(a))<=1 for x in range(a))
def conn(a,E):
    """Exact bounded cumulative table of orbit of a functional partial graph."""
    if not out(a,E):return frozenset((0,))
    Y={0}
    for z in range(a+1):
        for x in range(a):
            node=0
            for t in range(z+1):
                if node==x:Y.add(pair(z,x));break
                node=next((y for y in range(a) if (node,y) in E),None)
                if node is None:break
    return frozenset(Y)
def check_conn(a,E,Y):
    return 0 in Y and all(pair(0,x) not in Y for x in range(1,a)) and all(
        (pair(z+1,x) in Y)==(pair(z,x) in Y or any(pair(z,y) in Y and (y,x) in E for y in range(a)))
        for z in range(a) for x in range(a))
def single(a,E):
    if not all(sum((x,y) in E for y in range(a))==1 for x in range(a)):return frozenset()
    if a==0:return frozenset()
    v=0;Y={pair(0,0)}
    for z in range(1,a+1):
        v=next(y for y in range(a) if (v,y) in E);Y.add(pair(z,v))
    return frozenset(Y)
def single_to_conn(a,E):
    if a==0:return frozenset((0,))
    assert out(a,E)
    G=set(E)|{(v,a) for v in range(a) if not any((v,y) in E for y in range(a))}|{(a,a)}
    P=single(a+1,G);Y={0}
    for z in range(a+1):
        for x in range(a):
            if any(seq(t,P)==x for t in range(z+1)):Y.add(pair(z,x))
    return frozenset(Y)
def conn_to_single(a,E):
    if a==0:return frozenset()
    assert all(sum((x,y) in E for y in range(a))==1 for x in range(a))
    A=(a+1)*a
    G={(t*a+x,(t+1)*a+y) for t in range(a) for x,y in E};Y=conn(A,G)
    return frozenset(pair(z,x) for z in range(a+1) for x in range(a) if pair(z,z*a+x) in Y)
# Fixed native input-only parity machine; all work tracks remain zero at origin.
def native_code():
    q=2;rs=[]
    for s in range(q):
        for a in range(4):
            for ww in product(range(3),repeat=5):
                dest=s^(a==2) if a!=3 else q+s
                rs.append(N.Row(dest,(0,0,0,0,0,2,1,1,1,1,1)))
    E=N.serialize(tuple(rs),q,5);return E,N.parse(E,5)
def history(ep,x):
    q,rs=ep;M=N.Machine(x,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[P.snap(M)]
    while M.s<q:M.step();rows.append(P.snap(M))
    return rows
def prefix_cnf(x,v,ep):
    q,rs=ep;m=len(x);stride=q+2+m+2
    # variable id by fixed position; primary exact state / input head fields.
    def S(t,s):return t*stride+s
    def H(t,h):return t*stride+q+2+h
    C=[]
    def guard(lits,conclusion):C.append(tuple((i,0) for i in lits)+((conclusion,1),))
    for t in range(v+1):
        for group in ([S(t,s) for s in range(q+2)],[H(t,h) for h in range(m+2)]):
            C.append(tuple((i,1) for i in group))
            C.extend(tuple((i,0) for i in pair) for pair in combinations(group,2))
    C.extend((((S(0,0),1),),((H(0,0),1),)))
    for t in range(v):
        C.extend((((S(t,q),0),),((S(t,q+1),0),)))
        for s in range(q):
            for h in range(m+2):
                rr=rs[N.scan_index(s,N.read_input(x,h),(0,)*5)]
                guard((S(t,s),H(t,h)),S(t+1,rr.dest))
                guard((S(t,s),H(t,h)),H(t+1,min(m+1,N.move(h,rr.actions[5]))))
    return Q.mark(N.encode_formula(tuple(C)))
def prefix_lift(rows,q,m):
    w=[]
    for t,s,h,heads,work in rows:
        assert heads==(0,)*5 and work==((),)*5
        w.extend(int(i==s) for i in range(q+2))
        w.extend(int(i==h) for i in range(m+2))
    return Q.mark(w)
def prefix_project(F,w,q,m):
    assert Q.val(F,w)
    raw=list(Q.unmark(w));stride=q+2+m+2
    out=[]
    for t in range(len(raw)//stride):
        z=raw[t*stride:(t+1)*stride]
        s=z[:q+2].index(1);h=z[q+2:].index(1)
        out.append((t,s,h,(0,)*5,((),)*5))
    return out
def first_terminal(ep,x,T,rows):
    q,rs=ep
    if len(rows)!=T+1 or rows[0]!=(0,0,0,(0,)*5,((),)*5):return False
    for t,row in enumerate(rows[:-1]):
        _,s,h,hd,C=row
        if s>=q:return False
        try:rr=rs[N.scan_index(s,N.read_input(x,h),tuple(dict(C[i]).get(hd[i],0) for i in range(5)))]
        except (IndexError,ValueError):return False
        if P.step(row,rr,x)!=rows[t+1]:return False
    return rows[-1][1] in (q,q+1)
