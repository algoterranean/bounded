"""Physical native two-round obstruction for actual capped bit decision."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008'/'G2004'))
import packed_q as Q
N=Q.N
A=[[(0,True)]]
def raw(p):return N.encode_formula(A+[[(i,b)] for i,b in enumerate(p)])
def val(p,a):return bool(N.raw_verify(raw(p),a))
def const(yes):
    q=1
    dest=0 if yes is None else q if yes else q+1
    return N.serialize([N.Row(dest,(0,)*5+(1,)*6)]*972,q,5)
def trie(words):
    prefixes=[()]
    for w in words:
        for i in range(1,len(w)+1):
            if w[:i] not in prefixes:prefixes.append(w[:i])
    q=1+len(prefixes);rows=[]
    lookup={p:i+1 for i,p in enumerate(prefixes)}
    for z in range(q):
        for a in range(4):
            if z==0:d=lookup[()] if a==0 else q+1
            else:
                p=prefixes[z-1]
                d=q if a==3 and p in words else lookup.get(p+(a-1,),q+1) if a in (1,2) else q+1
            rows.extend([N.Row(d,(0,)*5+(2,)+(1,)*5)]*243)
    return N.serialize(rows,q,5)
codes=[const(False),const(True),const(None),trie([tuple(raw(()))]),trie([tuple(raw(())),tuple(raw((True,)))] )]
B=max(len(raw(())),len(raw((True,))))+3
run_count=packet_count=0
def run(code,p):
    global run_count
    run_count+=1
    F=raw(p);q,rows=N.parse(code,5)
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);H=[Q.snap(M)]
    for _ in range(B):
        if M.s>=q:break
        M.step();H.append(Q.snap(M))
    return None if M.s<q else M.s==q,H,(q,rows)
def packet(code,p,w,a):
    global packet_count
    sign,H,parsed=run(code,p)
    if sign is None:return False
    r=Q.build(code,raw(p),H,2,a if sign else None)
    packet_count+=1
    return Q.check_q(code,Q.mark(raw(p)),Q.mark([1,1]),Q.mark(w),r,parsed)
def search(code):
    sign,*_=run(code,())
    if sign is not True:return ('root',())
    for b in (False,True):
        sign,*_=run(code,(b,))
        if sign is True:return ('ok' if val((b,),(b,)) else 'leaf',(b,))
    return ('fork',())
for label,code in zip(('NO','YES','loop','root-only','correct-on-window'),codes):
    tag,p=search(code)
    W=(True,) if tag=='root' else (False,)
    if tag!='ok':
        replies=0
        for a in product((False,True),repeat=1):
            if packet(code,p,W,a):
                replies+=1
                assert tag=='fork'
                assert val(p,a)
                assert not packet(code,p+(a[0],),a,a)
        print(label,'descriptor',tag,'first valid replies',replies,'code bits',len(code))
    else:
        assert val(p,p)
        print(label,'success',p,'code bits',len(code))
print('paid cap',B,'actual runs',run_count,'actual Q checks',packet_count)
