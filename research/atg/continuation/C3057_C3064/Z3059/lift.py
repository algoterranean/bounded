"""Native HLT-style selector lift and bounded-width resolution transport."""
from pathlib import Path
from itertools import permutations,product,combinations
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C2537_C2544/R2537'),str(R/'C2001_C2008/G2004')]
import native_prefix as P
import packed_q as Q
N=Q.N
# Two copies of one monotone input gate with middle shared input z.
# x=false,y=true, z=>x, y=>z.
F=list(map(frozenset,[[-1],[2],[-3,1],[3,-2]]))
base=F+[frozenset([-2,1]),frozenset([-2]),frozenset()]
steps=[(2,3,-3),(4,0,1),(5,1,-2)]
n=3
assert all(base[4+i]==(base[a]-{p})|(base[b]-{-p}) for i,(a,b,p) in enumerate(steps))
H=[];idx={}
def ax(c):
    c=frozenset(c)
    if c not in idx:idx[c]=len(H);H.append(c)
    return idx[c]
S={};mapping={};nextvar=n+1
for j,C in enumerate(F):
    vs=sorted(map(abs,C));S[j]=[]
    for ps in permutations(range(1,n+1),len(vs)):
        t=nextvar;nextvar+=1;S[j].append(t);mapping[t]=dict(zip(vs,ps))
        ax([-t]+[(1 if l>0 else -1)*mapping[t][abs(l)] for l in C])
    ax(S[j])
def incompatible(s,t):
    a,b=mapping[s],mapping[t]
    return any((i==j)!=(x==y) for i,x in a.items() for j,y in b.items())
for s,t in combinations(mapping,2):
    if incompatible(s,t) or any(s in L and t in L for L in S.values()):ax([-s,-t])
db=H.copy();rec=[]
def add(c,r):
    c=frozenset(c);rec.append(r);db.append(c);return len(db)-1
def weak(a,c):
    c=frozenset(c);assert db[a]<=c,(a,db[a],c)
    return a if db[a]==c else add(c,['w',a,sorted(c)])
def res(a,b,p):
    assert p in db[a] and -p in db[b]
    c=(db[a]-{p})|(db[b]-{-p})
    return add(c,['s',a,b,p,sorted(c)])
def eliminate(L,rows,G):
    cur=idx[frozenset(L)]
    for t,r in zip(L,rows):
        if t in db[cur]:cur=res(cur,r,t)
        # if later pivot literal was absent, already removed: no reason to add it
    return weak(cur,G)
owner={v:next(j for j,C in enumerate(F) if any(abs(l)==v for l in C)) for v in range(1,n+1)}
def mapped(C,sel):
    return frozenset([-s for s in sel.values()]+[(1 if l>0 else -1)*mapping[sel[abs(l)]][abs(l)] for l in C])
def incompatible_ax(sel):
    for s,t in combinations(set(sel),2):
        if incompatible(s,t):return idx[frozenset([-s,-t])]
    return None
proof={}
for i,C in enumerate(base):
    vs=sorted(set(map(abs,C)))
    for ss in product(*(S[owner[v]] for v in vs)):
        sel=dict(zip(vs,ss));G=mapped(C,sel);bad=incompatible_ax(ss)
        if bad is not None:j=weak(bad,G)
        else:
            L=S[i] if i<len(F) else S[owner[abs(steps[i-len(F)][2])]]
            rows=[]
            for t in L:
                T=G|{-t};bad=incompatible_ax(ss+(t,))
                if bad is not None:j=weak(bad,T)
                elif i<len(F):
                    D=frozenset([-t]+[(1 if l>0 else -1)*mapping[t][abs(l)] for l in C])
                    j=weak(idx[D],T)
                else:
                    a,b,p=steps[i-len(F)];v=abs(p)
                    d=sel|{v:t}
                    def sub(k):return proof[k,tuple(d[x] for x in sorted(set(map(abs,base[k]))))]
                    q=(1 if p>0 else -1)*mapping[t][v]
                    j=weak(res(sub(a),sub(b),q),T)
                rows.append(j)
            j=eliminate(L,rows,G)
        assert db[j]==G
        proof[i,ss]=j
end=proof[len(base)-1,()]
assert not db[end]
raw=P.raw([[(abs(l)-1,l>0) for l in sorted(c)] for c in H])
assert P.parse_raw(raw)==H
er=P.encode_proof(rec,end)
assert P.check_er_native(raw,er)
assert not P.check_er_native(raw,er[:-1])
# No extension or tautology rule: only actual resolution and weakening.
assert set(r[0] for r in rec)<={'w','s'}
ct=0
for perm in permutations(range(1,n+1)):
    selected=[]
    for j,C in enumerate(F):
        selected.append(next(t for t in S[j] if all(mapping[t][x]==perm[x-1] for x in map(abs,C))))
    restricted=[]
    for D in H:
        if any(abs(l)>n and ((abs(l) in selected)==(l>0)) for l in D):continue
        restricted.append(frozenset(l for l in D if abs(l)<=n))
    expected=[frozenset((1 if l>0 else -1)*perm[abs(l)-1] for l in C) for C in F]
    assert restricted==expected
    for v in product([False,True],repeat=n):
        w=v+tuple(t in selected for t in range(n+1,nextvar))
        assert not N.raw_verify(raw[:-1],w)
        ct+=1
print('native lifted raw bits',len(raw),'clauses',len(H),'selector vars',len(mapping),
      'guarded lines',len(proof),'actual pure resolution/weakening records',len(rec),
      'packed native proof bits',len(er),'exact native permuted restrictions and false rows',ct)
