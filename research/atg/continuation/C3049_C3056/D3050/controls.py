from pathlib import Path
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
q=64;degree=8;zero=(0,)*5
A=tuple(N.encode_formula([[(0,True)]]))
B=tuple(N.encode_formula([[(0,False),(0,True)],[(0,True)]]))
assert A!=B and N.raw_verify(A,(1,)) and N.raw_verify(B,(1,))
rows={};active={0};blocked=set();term={};witness={}
default=N.Row(q+1,(0,)*5+(1,)*6)
def fresh():
    s=next(i for i in range(q) if i not in active|blocked)
    active.add(s);return s
def get(s,a,w,probe=False):
    idx=N.scan_index(s,a,w)
    if idx in rows:return rows[idx]
    if s not in active:
        blocked.add(s);rows[idx]=default
    elif w!=zero:rows[idx]=default
    elif a==3 and not probe:
        rows[idx]=default
    else:
        rows[idx]=N.Row(fresh(),(0,)*5+((1,) if a==3 else (2,))+(1,)*5)
    return rows[idx]
def complete():
    E=N.serialize([rows.get(i,default) for i in range(q*N.SCAN_D)],q,5)
    p=N.parse(E,5);assert p
    return E,p
def packet(F,submitted):
    M=N.Machine(F,5,q,lambda s,a,w:get(s,a,w))
    H=[Q.snap(M)]
    while M.s<q:M.step();H.append(Q.snap(M));assert M.t<=q
    s=H[-2][1];idx=N.scan_index(s,3,zero)
    assert rows[idx].dest in (q,q+1)
    assert term.setdefault(F,idx)==idx
    sign=M.s==q
    E,p=complete();rec=Q.build(E,F,H,degree,witness[F] if sign else None)
    ok=Q.check_q(E,Q.mark(F),Q.mark([1]*degree),Q.mark(submitted),rec,p)
    assert ok==(sign or not N.raw_verify(F,submitted))
    return sign,ok,rec
# Probe active root before actual run: assigned nonterminal child.
get(0,0,zero,True)
signs=[];checks=patches=0;history_A=None;probe_flip=False
for attempt in range(8):
    v=[]
    s,ok,rec=packet(A,());checks+=1;assert ok;v.append(int(s))
    if not s:
        s1,ok1,_=packet(B,());checks+=1;assert ok1;v.append(int(s1))
        s2,ok2,_=packet(A,(1,));checks+=1;assert not s2 and not ok2;v.append(0)
        fail=A
    else:
        if history_A is None:history_A=rec
        else:assert rec==history_A
        # This actual terminal row was established last attempt.
        # Observe it BEFORE any query of B in this attempt.
        row=rows[term[B]];v.append(int(row.dest==q))
        s1,ok1,_=packet(B,(1,));checks+=1;v.append(int(s1))
        if ok1:
            probe_flip=True;signs.append(tuple(v));break
        fail=B
    signs.append(tuple(v))
    idx=term[fail];assert rows[idx].dest==q+1
    rows[idx]=N.Row(q,rows[idx].actions);witness[fail]=(1,);patches+=1
assert probe_flip and signs==[(0,0,0),(1,0,0),(1,1,1)]
print('actual lazy native code attempts',len(signs),'sign observations',signs,'actual Q checks',checks,'terminal patches',patches,'active states',len(active),'earlier actual A receipt preserved across B patch')
