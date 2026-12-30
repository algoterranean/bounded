"""Actual resolution over explicit fresh affine XOR definitions, generated tree."""
from pathlib import Path
from itertools import product,combinations
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'C2105_C2112/Z2107'))
from produce import Proof,resolve,weak,S,N,blocker,assignments

def lit(v,b):return v if b else -v
def xor_clauses(a,b,c):
    return {frozenset((lit(a,1-x),lit(b,1-y),lit(c,1-z))) for x,y,z in product((0,1),repeat=3) if x^y!=z}
def taut(C):return any(-x in C for x in C)

class ER:
    def __init__(self,n,C):
        self.n=n;self.fid={1<<j:j+1 for j in range(n)};self.next=n+1
        self.gates={};self.defs=[];self.P=None;self.rels={};self.loc=0
        self.form(0)
        self.original=[frozenset(lit(self.form(v),b) for v,b in c) for c in C]
        self.base=list(self.defs)+self.original
        self.initial_defs=len(self.defs);self.initial_width=self.next-1
        self.P=Proof(self.base,[])
    def add_defs(self,clauses):
        for c in sorted(clauses,key=lambda c:tuple(sorted(c))):
            self.defs.append(c)
            if self.P is not None:
                i=len(self.P.defs);self.P.defs.append(c);self.P.add(c,('def',i))
    def form(self,A):
        if A in self.fid:return self.fid[A]
        if A==0:
            v=self.next;self.next+=1;self.fid[0]=v
            C={frozenset((-v,))};self.gates[A]=(v,0,0,C);self.add_defs(C);return v
        h=1<<(A.bit_length()-1);x=self.form(A^h);y=self.form(h)
        v=self.next;self.next+=1;self.fid[A]=v
        assert x!=y and max(x,y)<v
        C=xor_clauses(x,y,v);assert len(C)==4 and not any(map(taut,C))
        self.gates[A]=(v,x,y,C);self.add_defs(C);return v
    def refs(self,A):
        self.form(A)
        return [self.P.index[c] for c in self.gates[A][3]] if A in self.gates else []
    def extend(self,x,initial=False):
        # All fresh output definitions satisfy the exact gate clauses by
        # actual topological Boolean evaluation; check freshness separately.
        a={j+1:(x>>j)&1 for j in range(self.n)}
        for z,u,v,C in sorted(self.gates.values()):
            if initial and z>self.initial_width:continue
            assert z not in a and (u==v==0 or u in a and v in a and z>max(u,v))
            a[z]=0 if u==v==0 else a[u]^a[v]
            assert all(any(a[abs(l)]==int(l>0) for l in c) for c in C)
        return tuple(a[j] for j in range(1,len(a)+1))
    def entail(self,refs,target):
        """Constant/local exhaustive proof of actual clause implication.
        Target may contain a large fixed guard; enumerate only unassigned
        variables of the local proof premises."""
        P=self.P;target=frozenset(target)
        if taut(target):return None
        if target in P.index:return P.index[target]
        fixed={abs(l):int(l<0) for l in target}
        J=tuple(sorted({abs(l) for i in refs for l in P.lines[i]}-set(fixed)))
        assert len(J)<=12,('local premise width unexpectedly large',J)
        rows={}
        for z,b in assignments(J):
            a=fixed|b
            i=next((i for i in refs if all(a[abs(l)]!=int(l>0) for l in P.lines[i])),None)
            assert i is not None,(target, [P.lines[i] for i in refs],a)
            rows[z]=weak(P,i,target|blocker(b))
        for j in reversed(range(len(J))):
            rows={z:resolve(P,rows[z+(0,)],rows[z+(1,)],J[j]) for z,_ in assignments(J[:j])}
        ans=rows[()];assert P.lines[ans]==target;self.loc+=1;return ans
    def relation(self,A,B):
        if (A,B) in self.rels:return self.rels[A,B]
        C=A^B;va,vb,vc=[self.form(x) for x in (A,B,C)];targets=xor_clauses(va,vb,vc)
        refs=self.refs(0)
        if A and B and C:
            h=1<<((A|B).bit_length()-1);aa=A&~h;bb=B&~h
            refs+=self.relation(aa,bb)
            for x in (A,B,C):
                if x&h:refs+=self.refs(x)
        ans=[self.entail(refs,q) for q in sorted(targets,key=lambda c:tuple(sorted(c))) if not taut(q)]
        assert all(i is not None for i in ans)
        self.rels[A,B]=ans;return ans
    def dead_guard(self,E):
        guard=frozenset(-lit(self.form(v),b) for v,b in E)
        if taut(guard):return None
        selected=coeff(E,(0,1));assert selected is not None
        old=0;val=0;prior=self.refs(0)[0];B=set()
        for i,(v,b) in enumerate(E):
            if not selected>>i&1:continue
            new=old^v;vnew=val^b
            refs=self.relation(old,v)+self.refs(0)
            if prior is not None:refs.append(prior)
            B.add(-lit(self.form(v),b))
            prior=self.entail(refs,B|{lit(self.form(new),vnew)})
            old,val=new,vnew
        assert old==0 and val==1
        if prior is None:
            assert -self.form(0) in B
            ans=weak(self.P,self.refs(0)[0],B)
        else:ans=self.entail([prior,*self.refs(0)],B)
        return weak(self.P,ans,guard)
    def dead_leaf(self,E,c,base):
        P=self.P;guard=frozenset(-lit(self.form(v),b) for v,b in E)
        row=weak(P,P.index[self.original[base]],guard|self.original[base])
        for v,b in c:
            l=lit(self.form(v),b)
            if l in guard or l not in P.lines[row]:continue
            ref=self.dead_guard(E+[(v,b)])
            if ref is None:raise AssertionError('unexpected taut guard')
            if P.lines[ref]==guard:return ref
            row=resolve(P,row,ref,l)
            row=weak(P,row,guard|(P.lines[row]-guard))
        assert P.lines[row]==guard
        return row

def coeff(E,target):
    D={}
    for i,(v,b) in enumerate(E):
        w=(v<<1)|b;t=1<<i
        while w:
            k=w.bit_length()-1
            if k not in D:D[k]=(w,t);break
            z,u=D[k];w^=z;t^=u
    w=(target[0]<<1)|target[1];t=0
    while w:
        k=w.bit_length()-1
        if k not in D:return None
        z,u=D[k];w^=z;t^=u
    return t

def consistent(E):return coeff(E,(0,1)) is None
def solution(E):
    D={}
    for v,b in E:
        while v:
            k=v.bit_length()-1
            if k not in D:D[k]=(v,b);break
            z,u=D[k];v^=z;b^=u
        else:
            if b:return None
    x=0
    for k,(v,b) in sorted(D.items()):
        if (x&v).bit_count()%2!=b:x|=1<<k
    return x

def basis(V):
    D={}
    for v in V:
        while v:
            k=v.bit_length()-1
            if k not in D:D[k]=v;break
            v^=D[k]
    return tuple(D.values())
def xsum(V):
    x=0
    for v in V:x^=v
    return x
def intersect(A,B):
    A=basis(A);B=basis(B);D={}
    for i,v in enumerate(A):D[v.bit_length()-1]=(v,1<<i)
    out=[]
    for v in B:
        t=0
        while v:
            k=v.bit_length()-1
            if k not in D:D[k]=(v,t);break
            w,s=D[k];v^=w;t^=s
        else:
            if t:out.append(xsum(A[i] for i in range(len(A)) if t>>i&1))
    return basis(out)
def generate(C):
    U=[basis(v for v,b in c) for c in C];m=len(C)
    E={(i,j):intersect(U[i],U[j]) for i,j in combinations(range(m),2)}
    par=list(range(m));adj=[[] for _ in C]
    def f(i):
        while par[i]!=i:i=par[i]
        return i
    weight=0
    for (i,j),I in sorted(E.items(),key=lambda z:(-len(z[1]),z[0])):
        a,b=f(i),f(j)
        if a!=b:par[a]=b;adj[i].append(j);adj[j].append(i);weight+=len(I)
    def node(i,p):
        z=i
        for j in sorted(adj[i]):
            if j!=p:z=(z,node(j,i))
        return z
    h=max(len(basis(v for j in adj[i] for v in E[min(i,j),max(i,j)])) for i in range(m))
    delta=sum(map(len,U))-weight-len(basis(v for u in U for v in u))
    return node(0,-1),U,h,delta
def solve(n,C,cap=4):
    A=ER(n,C);P=A.P
    if not C:return 'yes',A.extend(0,True),A,None,{'h':0,'defect':0,'width':0}
    root,U,h,delta=generate(C);w=0
    def plan(t):
        nonlocal w
        if isinstance(t,int):ids={t};parts=()
        else:L,R=map(plan,t);ids=L[0]|R[0];parts=(L,R)
        inside=basis(v for i,u in enumerate(U) if i in ids for v in u)
        outside=basis(v for i,u in enumerate(U) if i not in ids for v in u)
        I=tuple(sorted(intersect(inside,outside)));w=max(w,len(I))
        return ids,I,t,parts
    T=plan(root);assert w<=h+delta;st={'h':h,'defect':delta,'width':w}
    if w>cap:return 'unknown',None,A,None,st
    def run(T):
        ids,I,t,parts=T;reach={};dead={}
        if isinstance(t,int):
            for z,E in assignments(I):
                E=list(E.items())
                hit=next((l for l in C[t] if consistent(E+[l])),None)
                if hit is not None:reach[z]=E+[hit]
                else:dead[z]=A.dead_leaf(E,C[t],t)
            return reach,dead
        L,R=parts;RL,DL=run(L);RR,DR=run(R);IL,IR=L[1],R[1]
        J=tuple(sorted((set(IL)|set(IR))-set(I)))
        for z,a in assignments(I):
            rows={};found=None
            for u,b in assignments(J):
                eq=a|b;E=list(eq.items());zl=tuple(eq[v] for v in IL);zr=tuple(eq[v] for v in IR)
                if not consistent(E):r=A.dead_guard(E)
                elif zl in RL and zr in RR:
                    found=RL[zl]+RR[zr]+E
                    assert consistent(found);break
                else:r=DL[zl] if zl in DL else DR[zr]
                assert r is not None
                rows[u]=weak(P,r,{-lit(A.form(v),bv) for v,bv in E})
            if found is not None:reach[z]=found;continue
            for j in reversed(range(len(J))):
                rows={u:resolve(P,rows[u+(0,)],rows[u+(1,)],A.form(J[j])) for u,_ in assignments(J[:j])}
            dead[z]=rows[()]
            assert P.lines[dead[z]]==frozenset(-lit(A.form(v),b) for v,b in a.items())
        return reach,dead
    R,D=run(T);assert not T[1]
    st.update({'local':A.loc,'relations':len(A.rels),'extra_defs':len(P.defs)})
    if () in R:
        x=solution(R[()]);assert x is not None
        out=A.extend(x,True)
        assert all(any(out[abs(l)-1]==int(l>0) for l in c) for c in A.base)
        return 'yes',out,A,None,st
    r=D[()];assert not P.lines[r] and P.checked([frozenset()],[r])
    A.extend(0) # exact topological added-def legality diagnostic
    return 'no',None,A,r,st
