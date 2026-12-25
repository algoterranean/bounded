"""Finite tree-support and grid barrier controls, not an EF verifier/H oracle."""
from itertools import product
from pathlib import Path
import random, sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import cnf,V

# Four leaves on balanced tree. Rows are (parent bond, child bond tuple,
# leaf bit or None, owned exclusive chunk). Root parent None.
CHILD={0:(1,2),1:(3,4),2:(5,6),3:(),4:(),5:(),6:()}
LEAVES=(3,4,5,6)
def feasible(rows, label=None):
    cache={}
    for v in reversed(range(7)):
        cache[v]={}
        for row in rows[v]:
            p,cs,b,chunk=row
            if v in LEAVES and label is not None and b!=label[LEAVES.index(v)]:continue
            if any(x not in cache[c] for c,x in zip(CHILD[v],cs)):continue
            cache[v][p]=row
    if None not in cache[0]:return None
    def take(v,p):
        row=cache[v][p]
        return {v:row,**{u:q for c,x in zip(CHILD[v],row[1]) for u,q in take(c,x).items()}}
    return take(0,None)

def join(A,B):
    out={}
    for v in CHILD:
        out[v]=[]
        for p,cs,b,w in A[v]:
            for q,ds,c,z in B[v]:
                if b==c:
                    out[v].append((None if v==0 else (p,q),tuple(zip(cs,ds)),b,(w,z)))
    return out

def random_rows(rnd):
    out={}
    for v,ch in CHILD.items():
        out[v]=[]
        for p,cs,b in product((None,) if v==0 else (0,1),
                              tuple(product((0,1),repeat=len(ch))), (0,1) if not ch else (None,)):
            if rnd.random()<.56:
                out[v].append((p,cs,b,rnd.randrange(2)))
    return out

def grid(m):
    return {(i*m+j,i*m+j+1) for i in range(m) for j in range(m-1)} | {
        (i*m+j,(i+1)*m+j) for i in range(m-1) for j in range(m)}

def induced(E,cross):
    N={}
    for u,v in E:
        N.setdefault(u,{u}).add(v);N.setdefault(v,{v}).add(u)
    M=[]
    while cross:
        uv=min(cross);M.append(uv);u,v=uv
        H=N[u]|N[v]
        cross={e for e in cross if not(H&set(e))}
    return M

def main():
    rnd=random.Random(298)
    for trial in range(100):
        A,B=random_rows(rnd),random_rows(rnd)
        labels=[x for x in product((0,1),repeat=4) if feasible(A,x) and feasible(B,x)]
        sel=feasible(join(A,B))
        assert bool(labels)==(sel is not None)
        if sel:
            x=tuple(sel[v][2] for v in LEAVES)
            assert x in labels
            for side,rows in enumerate((A,B)):
                for v,row in sel.items():
                    p,cs,b,w=row
                    one=(None if v==0 else p[side],tuple(c[side] for c in cs),b,w[side])
                    assert one in rows[v]
    cuts=0
    for m in (2,3):
        d=m*m;E=grid(m)
        L=cnf([[-u-1,-v-1] for u,v in E]+[[d+j,-d-j] for j in range(1,d+1)])
        R=cnf([[i,d+i] for i in range(1,d+1)]+[[-i,-d-i] for i in range(1,d+1)])
        assert V(L,"0"*(2*d)) and V(R,"0"*d+"1"*d)
        for pat in product((0,1),repeat=d):
            if not d<=3*sum(pat)<=2*d:continue
            crossing={e for e in E if pat[e[0]]!=pat[e[1]]}
            assert 6*len(crossing)>=m
            M=induced(E,crossing)
            ends={u for e in M for u in e}
            assert len(ends)==2*len(M) and {e for e in E if set(e)<=ends}==set(M)
            assert 40*len(M)>=len(crossing)
            for a in product((0,1),repeat=len(M)):
                for b in product((0,1),repeat=len(M)):
                    x=[0]*d
                    for (u,v),i,j in zip(M,a,b):
                        x[u]=i;x[v]=j
                    assert V(L,"".join(map(str,x))+"0"*d)==all(not(i and j) for i,j in zip(a,b))
            cuts+=1
    for r in range(1,7):
        vals=range(1<<r);full=(1<<r)-1
        for s in vals:
            for t in vals:
                if s==t:continue
                assert (s&(full^t)) or (t&(full^s))
    print(f"G298 checks passed: 100 support joins, {cuts} balanced grid cuts, induced matching and fooling sets")
if __name__=="__main__":main()
