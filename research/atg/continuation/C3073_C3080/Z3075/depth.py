"""Literal parity-selector depth hierarchy controls. Uses exact historic raw,
native Resolution and deterministic common-order F3 ABP-IPS from Z3067."""
from pathlib import Path
from itertools import product,combinations
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3065_C3072/Z3067'),str(R/'C3057_C3064/Z3059')]
import roabp as A
F=A.F;G=A.G
# Tag 0=internal branch,1=Resolution leaf,2=roABP leaf.
def restrict(F,e):
    out=[]
    for c in F:
        if any(abs(l) in e and e[abs(l)]==(l>0) for l in c):continue
        out.append(frozenset(l for l in c if abs(l) not in e))
    vs=sorted({abs(l) for c in out for l in c});m={v:j+1 for j,v in enumerate(vs)}
    return [frozenset((1 if l>0 else -1)*m[abs(l)] for l in c) for c in out]
def make(k):
    selectors=list(range(1,k+1));H=[];blocks={};off=k
    for a in product([False,True],repeat=k):
        C=G if sum(a)%2 else F
        n=max(abs(l) for c in C for l in c)
        blocks[a]=list(range(off+1,off+n+1))
        guard=[-s if b else s for s,b in zip(selectors,a)]
        H.extend(frozenset(guard+[(1 if l>0 else -1)*(abs(l)+off) for l in c]) for c in C)
        off+=n
    return selectors,H,blocks
def make_tree(sel,a=()):
    if len(a)==len(sel):return ('q',A.rho) if sum(a)%2 else ('p',tuple(A.pi))
    return ('b',sel[len(a)],make_tree(sel,a+(False,)),make_tree(sel,a+(True,)))
def flatten(tr):
    rows=[]
    def emit(t):
        i=len(rows);rows.append(None)
        if t[0]=='b':
            a=emit(t[2]);b=emit(t[3]);r=A.enc([A.nat(0),A.nat(t[1]),A.nat(a),A.nat(b)])
        else:r=A.enc([A.nat(1 if t[0]=='p' else 2),t[1]])
        rows[i]=r;return i
    assert emit(tr)==0
    return A.enc(rows)
def verify(raw,w,cap):
    try:
        H=A.P.parse_raw(raw);vs={abs(l) for c in H for l in c};rows=A.dec(tuple(w));visited=set();depth=0
        q=[(0,{})]
        while q:
            i,e=q.pop();assert 0<=i<len(rows) and i not in visited;visited.add(i)
            depth=max(depth,len(e));assert depth<=cap
            row=A.dec(rows[i]);tag=A.num(row[0])
            if tag==0:
                assert len(row)==4;v,l,r=map(A.num,row[1:]);assert v in vs and v not in e
                q.append((l,e|{v:False}));q.append((r,e|{v:True}))
            else:
                assert len(row)==2 and tag in (1,2)
                f=A.raw(restrict(H,e))
                assert A.pure_resolution(f,row[1]) if tag==1 else A.check(f,row[1])
        assert len(visited)==len(rows)
        return True
    except (AssertionError,ValueError,IndexError,TypeError):return False
ct=leaf=cases=restr=0; sizes=[]
for k in range(1,4):
    sel,H,blocks=make(k);h=A.raw(H);assert A.P.parse_raw(h)==H
    tree=flatten(make_tree(sel))
    assert verify(h,tree,k) and not verify(h,tree,k-1) and not verify(h,tree[:-1],k)
    ct+=3;leaf+=2**k
    sizes.append((k,len(h),len(tree)))
    # Exact shallow-budget coverage over every selector query subset and
    # representative private query block subset, every bit assignment.
    for ns in range(k):
      for ss in combinations(sel,ns):
       for p in range(k-ns):
        for bs in combinations(list(blocks),p):
         # each query in any one block excludes at most that block; pick
         # actual maximal index as representative. Both truth values tested.
         qs=ss+tuple(blocks[a][-1] for a in bs)
         for vals in product([False,True],repeat=len(qs)):
          e=dict(zip(qs,vals));cases+=1
          for parity in (0,1):
           menu=[a for a in blocks if sum(a)%2==parity and all(a[s-1]==e[s] for s in ss)]
           assert len(menu)==2**(k-ns-1)>p
           a=next(a for a in menu if a not in bs)
           # all private queried blocks inactive. Match exact residual CNF.
           q=e|dict(zip(sel,a))
           result=restrict(H,q)
           assert result==(G if parity else F)
           restr+=1
print('flat paid case-split tree controls',ct,'checked real proof leaves',leaf,
      'all shallow representative paths',cases,'exact untouched-parity restrictions',restr,'(k,raw,packet)',sizes)
