"""Exact R3009 orientation selectors, full private width, actual all-witness extraction."""
from controls import *
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2865_C2872/R2865'))
import menu as M
h=3;V=1;edges=[]
F,B,rows0=full_rows(h,V,edges);W=B.n
H=[];slots={};n=3*W
pairs=list(itertools.combinations(range(3),2))
for i in range(3):
    H.extend([[(v+i*W,b) for v,b in c] for c in rows0])
for i,j in pairs:
    sels=[]
    for v in range(W):
        for b in (False,True):
            s=n;n+=1;slots[i,j,v,b]=s;sels.append((s,True))
            H.extend([[(s,False),(i*W+v,b)],[(s,False),(j*W+v,not b)]])
    H.append(sels)
E=er(H)
for i in range(3):q_clauses(E,h,V,i*W)
for i,j in pairs:
    x,y=signvar(h,0,i*W),signvar(h,0,j*W)
    E.rup((x,y));E.rup((-x,-y))
E.rup((1,));end=E.rup(())
records,terminal=R.expand(E,end);proof=R.encode_proof(records,terminal)
raw=raw_stream(H)
assert R.check_er_native(raw,proof) and not R.check_er_native(raw,proof[:-1])
print('orientation selector full raw/proof/records',len(raw),len(proof),len(records),flush=True)
H=list(map(M.cl,H))
pi=[('ax',i,c) for i,c in enumerate(H)];mp=list(range(len(H)))
def cllit(xs):return M.cl((abs(t)-1,t>0) for t in xs)
for rec in records:
    if rec[0]=='w':
        _,a,c=rec;assert pi[mp[a]][-1]<=cllit(c);mp.append(mp[a]);continue
    assert rec[0]=='s',rec
    _,a,b,x,c=rec;A,A2=mp[a],mp[b];v=abs(x)-1
    if x<0:A,A2=A2,A
    ca,cb=pi[A][-1],pi[A2][-1]
    if (v,True) not in ca:idx=A
    elif (v,False) not in cb:idx=A2
    else:
        idx=len(pi);pi.append(('r',A,A2,v,M.res(ca,cb,v)))
    assert pi[idx][-1]<=cllit(c);mp.append(idx)
pi=pi[:mp[terminal]+1];M.verify(H,pi)
def assign(c,r):
    if any(v in r and r[v]==b for v,b in c):return None
    return M.cl((v,b) for v,b in c if v not in r)
def prune(prefs):
    r={s:False for s in slots.values()}
    for i,p in enumerate(prefs):r.update((i*W+v,b) for v,b in enumerate(p))
    for i,j in pairs:
        k=next(k for k in range(len(prefs[i])) if prefs[i][k]!=prefs[j][k])
        r[slots[i,j,k,prefs[i][k]]]=True
    for idx,c in enumerate(H):
        if assign(c,r)==M.cl([]):
            assert idx<3*len(rows0)
            return idx//len(rows0),True
    H1,P1=M.restrict(H,pi,r)
    side,_=M.empty_side(H1,P1,W,3)
    return side,False
# Extract all full actual witnesses; exhaustive expected only 2 roots
# for this tiny fixture, but no exhaustive candidate enumeration used.
sat=[lift(B,h,(x,)) for x in (1,h-1)]
assert len(set(sat))==2
front=[()];cnt=collections.Counter()
for k in range(W):
    front=[p+(b,) for p in front for b in (False,True)]
    while len(front)>2:
        p=front[:3];side,empty=prune(p);bad=p[side]
        assert not any(w[:len(bad)]==bad for w in sat)
        front.remove(bad);cnt['direct_empty' if empty else 'derived']+=1
    assert all(w[:k+1] in front for w in sat)
raw0=N.encode_formula(rows0)
out=[p for p in front if N.raw_verify(raw0,p)]
assert set(out)==set(sat)
print('actual R3009 full-prefix extraction W',W,'DAG',len(pi),'all witnesses',len(out),dict(cnt),flush=True)
