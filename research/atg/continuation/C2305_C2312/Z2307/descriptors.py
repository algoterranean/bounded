"""Physical native portfolio of paid ultimately periodic assignment descriptors."""
from pathlib import Path
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import Q,N,P,enc,YES,NO
def cost(d):return 2*(len(d[0])+len(d[1]))+4
def expand(d,n):
    a,b=d;assert b
    return tuple(a[i] if i<len(a) else b[(i-len(a))%len(b)] for i in range(n))
def width(F):
    raw=Q.unmark(F)
    if raw is None:return None
    # Maximum unary literal run; raw historical tokens.
    # malformed raw need no assignment; host Val remains authoritative.
    run=m=0
    for j in range(0,len(raw)-2,3):
        t=4*raw[j]+2*raw[j+1]+raw[j+2]
        if t==4:run+=1;m=max(m,run)
        else:run=0
    return m
def relate(F,d):
    n=width(F)
    return n is not None and Q.val(F,Q.mark(expand(d,n)))
def initial(i):return ('s',i,0,0,False,-1,0,0)
def step(A,s,a):
    if s[0]=='begin':return (initial(0),2) if A else (NO,1)
    if s[0]=='rew':return (initial(s[1]),2) if a==0 else (s,0)
    _,i,m,sg,h,c,k,t=s
    head,tail=A[i]; b=head+tail
    def fail(): return (('rew',i+1),0) if i+1<len(A) else (NO,1)
    if a==0:return fail()
    if a==3:return (YES,1) if not k and m==0 else fail()
    k+=1;t=2*t+a-1
    if k<3:return (('s',i,m,sg,h,c,k,t),2)
    if m==0:
        if t!=0:return fail()
        m=1;h=False
    elif m==1:
        if t==1:
            if not h:return fail()
            m=0;h=False
        elif t in (2,3):m=2;sg=int(t==2);c=-1
        else:return fail()
    elif m==2:
        if t==4:
            c=(c+1 if c+1<len(b) else len(head))
        elif t==5 and c>=0:
            h=h or b[c]==sg;m=1;sg=0;c=-1
        else:return fail()
    else:raise AssertionError(m)
    return (('s',i,m,sg,h,c,0,0),2)
def compile(A):
    A=tuple((tuple(a),tuple(b)) for a,b in A)
    assert all(b and all(x in (0,1) for x in a+b) for a,b in A)
    names=[('begin',)];ids={names[0]:0}
    for s in names:
        for a in range(4):
            d,_=step(A,s,a)
            if d not in (YES,NO) and d not in ids:ids[d]=len(names);names.append(d)
    q=len(names);rs=[]
    for s in names:
        for a in range(4):
            d,m=step(A,s,a)
            row=N.Row(q if d==YES else q+1 if d==NO else ids[d],(0,)*5+(m,)+(1,)*5)
            rs.extend([row]*243)
    rs=tuple(rs);E=N.serialize(rs,q,5);assert N.parse(E,5)==(q,rs)
    return E,(q,rs),Q.mark((1,)*(2+(2*len(A)+2).bit_length()))
def run(E,ep,u,A,F,full=True):
    if Q.unmark(F) is None:
        assert Q.qcheck(E,u,F,bytearray(),bytearray(),ep)
        return bytearray(),None,0
    raw=tuple(Q.unmark(F));q,rs=ep
    M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[P.snap(M)]
    while M.s<q:
        M.step();rows.append(P.snap(M));assert M.t<=2*len(A)*(len(raw)+2)+1
    d=next((d for d in A if relate(F,d)),None)
    witness=None if d is None else expand(d,width(F))
    assert (M.s==q)==(d is not None)
    if not full:return None,witness,M.t
    z=Q.packet(P.build(E,raw,rows,len(Q.unmark(u)),witness))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    return z,witness,M.t
