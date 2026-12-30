"""Actual native trie for offline semantic teacher restart schedule."""
from pathlib import Path
P=Path(__file__).resolve().parents[2]/'C3009_C3016/ROOT3015/controls.py'
ns={'__file__':str(P)}
exec(P.read_text().split('bases=')[0],ns)
N,Q,trie=(ns[k] for k in ('N','Q','trie'))
keys=[
 tuple(N.encode_formula([[(0,True)]])),
 tuple(N.encode_formula([[(0,False),(0,True)],[(0,True)]])),
 tuple(N.encode_formula([[(0,True),(0,False)],[(0,True)]])),
]
assert len(set(keys))==3 and all(N.raw_verify(F,(1,)) for F in keys)
def next_q(prefix):
    i=len(prefix)
    if i==0:return keys[0],()
    if i==1:return (keys[1],()) if prefix[0] else (keys[0],(1,))
    if i==2:return (keys[2],()) if prefix[1] else (keys[1],(1,))
    return keys[2],(1,)
T={};vectors=[];attempts=checks=passes=rejects=0
while True:
    E=trie(sorted(T));p=N.parse(E,5);q,tab=p
    prefix=[];failure=False
    for _ in range(4):
        F,w=next_q(prefix)
        M=N.Machine(F,5,q,lambda s,a,v:tab[N.scan_index(s,a,v)])
        H=[Q.snap(M)]
        while M.s<q:M.step();H.append(Q.snap(M))
        assert len(H)-1 <= (len(F)+2)**3
        sign=M.s==q;assert sign==(F in T)
        packet=Q.build(E,F,H,3,T[F] if sign else None)
        valid=Q.check_q(E,Q.mark(F),Q.mark([1,1,1]),Q.mark(w),packet,p)
        assert valid==(sign or not N.raw_verify(F,w))
        checks+=1;prefix.append(int(sign))
        if not valid:
            assert N.raw_verify(F,w)
            T[F]=w
            failure=True;rejects+=1;break
        passes+=1
    vector=tuple(prefix+[0]*(4-len(prefix)))
    if vectors:assert vectors[-1]<vector
    vectors.append(vector);attempts+=1
    if not failure:break
assert len(T)==3
print('actual trie restart attempts',attempts,'strict sign vectors',vectors,
      'actual Q checks',checks,'passes',passes,'first failed NO patches',rejects)
