"""Small finite controls for cap-bounded guessed truth and distinct NFA exhaustion.
No serialized native/EF/selector check is claimed."""
from itertools import product
from collections import deque
from random import Random
rng=Random(334)

def raw(F):
    return ''.join('000'+''.join(('010' if b else '011')+'100'*i+'101' for i,b in C)+'001' for C in F)

def sat(F,a):
    return all(any(a[i-1]==b for i,b in C) for C in F)

def stream(F,a,b,M):
    """Read actual raw tokens, simultaneous conjunction checks and max name."""
    if len(F)%3:return None
    phase='outer';flag=[True,True];m=0;i=0;sign=0;cur=[False,False]
    for p in range(0,len(F),3):
        t=F[p:p+3]
        if phase=='outer' and t=='000':phase='clause';cur=[False,False]
        elif phase=='clause' and t=='001':
            flag=[flag[j] and cur[j] for j in (0,1)];phase='outer'
        elif phase=='clause' and t in ('010','011'):
            i=0;sign=int(t=='010');phase='literal'
        elif phase=='literal' and t=='100':
            i+=1
            if i>M:return None
        elif phase=='literal' and t=='101' and i:
            m=max(m,i);cur=[cur[0] or a[i-1]==sign,cur[1] or b[i-1]==sign];phase='clause'
        else:return None
    return (m,flag[0],flag[1]) if phase=='outer' else None

truth=0
for _ in range(700):
    M=rng.randrange(1,5)
    F=[[(rng.randrange(1,M+1),rng.randrange(2)) for j in range(rng.randrange(5))]
       for k in range(rng.randrange(4))]
    w=raw(F);m=max((i for C in F for i,_ in C),default=0)
    actual=tuple(rng.randrange(2) for i in range(rng.randrange(M+3)))
    accept=bool(rng.getrandbits(1));adequate=bool(rng.getrandbits(1))
    should=any(sat(F,a) for a in product((0,1),repeat=M)) and not (accept and len(actual)==m and sat(F,actual)) and not adequate
    found=False
    for a in product((0,1),repeat=M):
        for b in product((0,1),repeat=M):
            info=stream(w,a,b,M)
            assert info==(m,sat(F,a),sat(F,b))
            if any(x!=y for x,y in zip(actual,b)):continue
            # This uses the actual e trajectory's already computed status/output and
            # monitored-pass flag; only the independent truth/guess check is tested.
            if info[1] and not (accept and len(actual)==m and info[2]) and not adequate:found=True
            truth+=1
    assert found==should
    # A cut final token and out-of-cap name must be rejected explicitly.
    if w:assert stream(w[:-1],(0,)*M,(0,)*M,M) is None
    assert stream(raw([[(M+1,1)]]),(0,)*M,(0,)*M,M) is None

def closure(S,es):
    S=set(S);todo=list(S)
    while todo:
        v=todo.pop()
        for u in es.get((v,None),()):
            if u not in S:S.add(u);todo.append(u)
    return S

def accepts(w,es,I,F):
    S=closure(I,es)
    for b in w:S=closure({u for v in S for u in es.get((v,b),())},es)
    return bool(S&F)

def findword(es,I,F,H,B):
    # Trie represented by its explicit prefix strings, with None mismatch sink.
    pref={''}|{w[:i] for w in B for i in range(len(w)+1)}
    starts={(v,0,'') for v in I};prev={x:None for x in starts};todo=deque(sorted(starts))
    while todo:
        p=todo.popleft();v,j,z=p
        if v in F and z not in B:
            chars=[]
            while prev[p] is not None:
                p_,b=prev[p]
                if b is not None:chars.append(b)
                p=p_
            return ''.join(chars[::-1]),set(prev)
        for bit in (None,'0','1'):
            if bit is not None and j==H:continue
            nz=z if bit is None else (z+bit if z is not None and z+bit in pref else None)
            nj=j+(bit is not None)
            for u in sorted(es.get((v,bit),())):
                nxt=(u,nj,nz)
                if nxt not in prev:prev[nxt]=(p,bit);todo.append(nxt)
    # Closed-set terminal certificate, verified independently from traversal.
    R=set(prev)
    assert starts<=R
    for v,j,z in R:
        assert not (v in F and z not in B)
        for bit in (None,'0','1'):
            if bit is not None and j==H:continue
            nz=z if bit is None else (z+bit if z is not None and z+bit in pref else None)
            nj=j+(bit is not None)
            for u in sorted(es.get((v,bit),())):assert (u,nj,nz) in R
    return None,R

bfs=0;certs=0;listed=0
for _ in range(500):
    n=rng.randrange(1,9);H=rng.randrange(0,7)
    es={(v,b):{u for u in range(n) if rng.random()<.17} for v in range(n) for b in (None,'0','1')}
    I={v for v in range(n) if rng.random()<.3};F={v for v in range(n) if rng.random()<.3}
    allwords={' '.join(z).replace(' ','') for l in range(H+1) for z in product('01',repeat=l)}
    # An initial distinct blacklist (may include accepted or rejected words).
    B={w for w in sorted(allwords) if rng.random()<.08}
    true={w for w in allwords-B if accepts(w,es,I,F)}
    t=rng.randrange(0,8);L=set()
    for _round in range(t+1):
        w,R=findword(es,I,F,H,B|L);bfs+=1
        if w is None:
            assert L==true;certs+=1;break
        assert w in true-L
        L.add(w);listed+=1
    assert (len(L)>t)==(len(true)>t)
print(f"R334 truth guesses {truth}, BFS rounds {bfs}, closed certificates {certs}, listed distinct words {listed}")
