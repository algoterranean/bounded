"""Literal ST clause-owner defects and exact native ER ancestry extraction."""
from pathlib import Path
import sys,itertools
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C3305_C3312/A3310'))
sys.path.insert(0,str(D/'C3241_C3248/ROOT3247'))
from lazy import Dense,LazyCheck,decode,encode_proof
import update3247 as U

def owners(F,R,Dag):
    """Original clause occurrence -> exact normalized ST residual cell."""
    idx=5+4*Dag.n;out=[]
    a,b,c=R.dim
    for C in F:
        for l in sorted(C):idx+=1+(l>0)
        op,w,x,y=Dag.gates[idx];assert op=='add'
        q=[i for i,(t,z,u,v)in enumerate(R.normalized)if t=='add' and R.copies[z]==w and R.copies[u]==x and R.copies[v]==y]
        assert len(q)==1;i=q[0]
        out.append((w,i,((3*i+2)*b+3*i+2)*c+c-1));idx+=2
    assert len({q for _,q,_ in out})==len(F)
    return out

def altered(F,Dag,R,own,x):
    """Force actual per-clause sat flag true, evaluate every other gate."""
    n=Dag.n-1;assert len(x)==n
    s={i:v for i,v in enumerate(x)};s[n]=1;s[Dag.t]=0
    wset={w for w,i,cell in own}
    for op,w,a,b in Dag.gates:
        s[w]=1 if w in wset else a if op=='const'else U.mul2(s[a],s[b])if op=='mul'else s[a]^s[b]
    expected={i for C,(_,i,_) in zip(F,own)if not any(x[abs(l)-1]==(l>0)for l in C)}
    z={v:s[i]for i,v in R.central.items()};z.update({v:s[i]for v,i in R.copies.items()})
    fail={i for i,e in enumerate(R.normalized)if not U.ST.eval_eq(e,z,U.mul2)}
    assert fail==expected
    for i,j in R.auxiliaries:z[i]=z[j]
    a,b,c=R.dim;terms=[]
    for i,(rs,cs) in enumerate(R.matrices):
        v=[0]*c;v[i]=1;v[-1]=z[i]
        terms.append((tuple(int(j in rs)for j in range(a)),tuple(int(j in cs)for j in range(b)),tuple(v)))
    bad=[]
    for j,B in enumerate(R.blocks):
        M=[[z[v[1]]if isinstance(v,tuple)else v for v in row]for row in B]
        residual=M[2][2]^U.mul2(M[2][0],M[0][2])^U.mul2(M[2][1],M[1][2])
        assert residual==int(j in expected)
        if residual:bad.append(((3*j+2)*b+3*j+2)*c+c-1)
        for l in range(2):
            u=[0]*a;v=[0]*b;w=[0]*c
            for i in range(3):u[3*j+i]=M[i][l]
            v[3*j+l]=1;v[3*j+2]=M[l][2];w[-1]=1
            terms.append((tuple(u),tuple(v),tuple(w)))
    assert len(terms)==R.k
    T=bytearray(R.T)
    for q in bad:T[q]^=1
    assert U.P.check(T,R.dim,terms,U.mul2)
    assert set(bad)=={cell for _,i,cell in own if i in expected}
    return terms,bad

def ancestry(O,word,require_empty=True):
    """Exact checked proof ancestry, extending native ER even if virtual.
    Original axiom refs used in final clause's actual parent DAG."""
    T=LazyCheck(O);parent={}
    rows,term=decode(word)
    for r in rows:
        i=T.emit(r)
        if r[0]=='e':
            # Fresh definitions sound under any extension of original assignment.
            parent.update({i:(),i+1:(),i+2:()})
        elif r[0]=='s':parent[i]=r[1:3]
        elif r[0]=='w':parent[i]=(r[1],)
        else:parent[i]=()
    C=T.get(term)
    if require_empty and C:raise ValueError('terminal not empty')
    seen=set();initial=set();stack=[term]
    while stack:
        j=stack.pop()
        if j in seen:continue
        seen.add(j)
        if j<O.q:initial.add(j)
        else:stack.extend(parent[j])
    return T,term,initial,seen

def core_indices(O,word,own,require_empty=True):
    T,end,initial,seen=ancestry(O,word,require_empty)
    return {j for j,(_,_,cell)in enumerate(own)if O.unit(cell)in initial},initial

class Values:
    """Actual target rank verifier variable valuation on supplied CP,
    using original dense digit IDs without allocating target gate formula."""
    def __init__(self,O,terms):self.O=O;self.terms=terms;self.ext={};self.cell={}
    def get(self,v):
        O=self.O
        if v<=O.NB:
            l,u=divmod(v-1,O.stride);a,b,c=O.d
            return self.terms[l][0][u]if u<a else self.terms[l][1][u-a]if u<a+b else self.terms[l][2][u-a-b]
        if v==O.NB+1:return 0
        if v==O.NB+2:return 1
        if v>O.n:return self.ext[v]
        cell,r=divmod(v-O.NB-3,O.G);r+=1
        if cell not in self.cell:
            vs=[];ps=[]
            for l in range(O.k):
                x,y,z=map(self.get,O.prime(cell,l));a=x&y;b=a&z;vs.extend([a,b]);ps.append(b)
            c=ps[0]
            for b in ps[1:]:c^=b;vs.append(c)
            self.cell[cell]=vs
        return self.cell[cell][r-1]
    def lit(self,l):return self.get(abs(l))==int(l>0)
    def holds(self,C):return any(self.lit(l)for l in C)
    def proof(self,O,word):
        T,end,initial,seen=ancestry(O,word,False)
        rows,_=decode(word);assert all(self.holds(O.row(i)[0])for i in initial)
        j=O.q
        for r in rows:
            if r[0]=='e':self.ext[r[1]]=int(self.lit(r[2])and self.lit(r[3]));j+=3
            else:
                if j in seen:assert self.holds(T.get(j))
                j+=1
        assert self.holds(T.get(end))
        return len(initial)
