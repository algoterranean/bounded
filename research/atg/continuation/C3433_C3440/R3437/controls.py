"""Exact same-code one-query packet checks on a restricted actual-code-dependent W.
The terminal sign is specialized using a stable unused transition metadata slot.
Not an arbitrary native self-referential compiler.
"""
from pathlib import Path
import sys,itertools
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def code(meta,yes):
    q=2;rs=[]
    for i in range(q):
        for a in range(4):
            if i==0:dest=q if yes else q+1;bits=(0,)*5
            else:dest=q+1;bits=(meta,)+(0,)*4
            rs.extend([N.Row(dest,bits+(1,)*6)]*243)
    E=N.serialize(tuple(rs),q,5)
    assert N.parse(E,5)==(q,tuple(rs))
    return E,(q,tuple(rs))
def W(E,d):
    q,rs=N.parse(E,5)
    # A genuine physically encoded unused transition action.
    meta=rs[N.scan_index(1,0,(0,)*5)].actions[0]
    assert meta in (0,1,2)
    v=(d+meta)%2
    if d%5==0:raw=(0,1,0) # malformed marked raw
    elif d%3==0:raw=N.encode_formula([[(0,0)],[(0,1)]])
    else:raw=N.encode_formula([[(0,v)]])
    w=((d//2+meta)%2,)
    return tuple(raw),w
counts=yes_ct=no_ct=sat_invalid=mal=bits=qbits=elapsed=checks=0
cache={}
for meta in range(3):
    E0,_=code(meta,False)
    for d in range(1,31):
        f,w=W(E0,d)
        good=Q.val(Q.mark(f),Q.mark(w))
        if (meta,good) not in cache:cache[meta,good]=code(meta,good)
        E,parsed=cache[meta,good];q,rs=parsed
        assert W(E,d)==(f,w) # actual serialized bytes, not extensional code replacement
        M=N.Machine(f,5,q,lambda s,a,b:rs[N.scan_index(s,a,b)])
        rows=[P.snap(M)];M.step();rows.append(P.snap(M))
        assert M.s==q if good else M.s==q+1
        z=Q.packet(P.build(E,f,rows,d,w if good else None))
        assert Q.qcheck(E,Q.mark((1,)*d),Q.mark(f),Q.mark(w),z,parsed)
        assert len(rows)-1 <= 2**d <= (len(f)+2)**d
        if good:
            yes_ct+=1
        else:
            no_ct+=1
            if any(Q.val(Q.mark(f),Q.mark(a))for a in [(0,),(1,) ]):sat_invalid+=1
            if d%5==0:mal+=1
        # opposite flag or malformed proof rejected by same checker
        assert not Q.qcheck(E,Q.mark((1,)*d),Q.mark(f),Q.mark(w),z[:-1],parsed);checks+=1
        counts+=1;bits+=len(E);qbits+=len(z);elapsed+=len(rows)-1
print('literal one-query native cases',counts,'YES',yes_ct,'NO',no_ct,
      'SAT with invalid submitted witness',sat_invalid,'malformed raw',mal,
      'aggregate code bits',bits,'Q bits',qbits,'elapsed',elapsed,'truncated rejected',checks)
