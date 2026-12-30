from pathlib import Path
import sys,itertools
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
import portfolio as old
Q,N,P=old.Q,old.N,old.P

def raw(v):return old.enc(tuple(((i,b),) for i,b in enumerate(v)))
def compile_keyed(A,v):
    # Actual trie: fixed old keys, exact terminal selection. All work tapes unchanged.
    names=[('begin',),()]; ids={s:i for i,s in enumerate(names)}; keys={tuple(Q.unmark(F)):w for F,w in A}
    for f in keys:
        for j in range(1,len(f)+1):
            t=f[:j]
            if t not in ids:ids[t]=len(names);names.append(t)
    live=len(names);q=live+len(v);rs=[]
    for idx in range(q):
        for a in range(4):
            if idx>=live:dest=q if v[idx-live] else q+1;move=1
            elif idx==0:dest=1;move=2
            else:
                f=names[idx]
                if a in (1,2) and f+(a-1,) in ids:dest=ids[f+(a-1,)];move=2
                elif a==3 and f in keys and keys[f] is not None:dest=q;move=1
                else:dest=q+1;move=1
            row=N.Row(dest,(0,)*5+(move,)+(1,)*5);rs.extend([row]*243)
    rs=tuple(rs);E=N.serialize(rs,q,5);assert N.parse(E,5)==(q,rs)
    return E,(q,rs),Q.mark((1,)*2),live

def recover(ep,live):
    q,rs=ep
    # Actual physical code projection: scan reachable states under arbitrary input/work symbols.
    reach={0}; todo=[0]
    while todo:
        s=todo.pop()
        for row in rs[s*972:(s+1)*972]:
            d=row[0] if isinstance(row,tuple) else row.dest
            if d<q and d not in reach:reach.add(d);todo.append(d)
    assert reach==set(range(live))
    def dest(row):return row[0] if isinstance(row,tuple) else row.dest
    return tuple(int(dest(rs[s*972])==q) for s in range(q) if s not in reach)

def actual(E,ep,u,F,w):
    f=tuple(Q.unmark(F));q,rs=ep
    M=N.Machine(f,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)]);rows=[P.snap(M)]
    while M.s<q:
        M.step();rows.append(P.snap(M));assert M.t<=len(f)+2
    ans=w if M.s==q else None
    z=Q.packet(P.build(E,f,rows,len(Q.unmark(u)),ans))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    return z,Q.qcheck(E,u,F,Q.mark(w),z,ep)

V=list(itertools.product((0,1),repeat=2));Fbad=old.enc((((0,0),),((0,1),)));A=[(raw(V[0]),V[0]),(Fbad,None)]
full=bits=passing=0
for v in V:
    E,ep,u,live=compile_keyed(A,v)
    recovered=recover(ep,live);assert recovered==v
    F=raw(recovered);assert Q.val(F,Q.mark(recovered))
    z,ok=actual(E,ep,u,F,recovered);bits+=len(z);full+=1;passing+=ok
    assert ok==(v==V[0])
    if v==V[0]:
        assert not Q.val(Fbad,Q.mark((0,)))
        z,ok=actual(E,ep,u,Fbad,(0,));assert ok;bits+=len(z);full+=1;passing+=ok
print('genuine keyed native Q',full,'packet bits',bits,'passed selected challenge',passing)
# Exact native Val identity and modular rank and fallback counts.
controls=0
for b in range(1,7):
    V=list(itertools.product((0,1),repeat=b))
    for i,v in enumerate(V):
        F=raw(v)
        for j,w in enumerate(V):
            assert Q.val(F,Q.mark(w))==(i==j);controls+=1
    # Each additive observation: weighted digit projections modulo 2^s and 3.
    for s in range(1,b+1):
        D={}
        for v in V:
            z=(sum(x<<i for i,x in enumerate(v))%(2**s),sum(v)%3)
            D.setdefault(z,v)
        q=min(3,len(V));oldset=set(V[:q]);B=len(D)
        successes=sum(v in oldset or D[(sum(x<<i for i,x in enumerate(v))%(2**s),sum(v)%3)]==v for v in V)
        assert successes<=q+B<=q+3*(2**s)
        assert sum(Q.val(raw(v),Q.mark(D[(sum(x<<i for i,x in enumerate(v))%(2**s),sum(v)%3)])) for v in V)==B
print('genuine historical Val identity entries',controls,'with exact CRT fallback success bounds')
