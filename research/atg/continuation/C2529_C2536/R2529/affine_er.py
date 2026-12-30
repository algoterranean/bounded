"""Actual affine-zero table -> literal CNF ER proof. Paid boundary states only."""
import sys,pathlib,itertools,json
HERE=pathlib.Path(__file__).resolve().parent; BASE=HERE.parents[1]
sys.path.insert(0,str(BASE/'recovery_20261230/R'))
sys.path.insert(0,str(BASE/'C2513_C2520/R2513'))
sys.path.insert(0,str(BASE/'C2521_C2528/D2522'))
from er_charge import ER
from ring_to_er import writeproof
import separator as S
from check_er import check

def bitlit(v,b):return v if b else -v
def width(F):return max((i+1 for c in F for i,b in c),default=0)
def signed(F):return [tuple(bitlit(i+1,b) for i,b in c) for c in F]
def raw(F):return bytes(S.ctx['Q'].mark(S.ctx['Q'].N.encode_formula(tuple(F))))
def formulas(C,rows,n,h):
    F=list(C);k=n+h;groups=[]
    for mask,rhs in rows:
        vs=[i for i in range(n+h) if mask>>i&1]
        if not vs:
            if rhs:F.append(())
            groups.append((mask,rhs,[]));continue
        a=vs[0];g=[]
        for b in vs[1:]:
            z=k;k+=1;g.append((z,a,b))
            for av,bv,zv in itertools.product((0,1),repeat=3):
                if zv!=(av^bv):F.append(((a,1-av),(b,1-bv),(z,1-zv)))
            a=z
        F.append(((a,rhs),));groups.append((mask,rhs,g))
    if k:F.append(((k-1,0),(k-1,1)))
    assert raw(F)==S.raw_compile(C,rows,n,h)[0]
    return F,groups

class Proof:
    def __init__(self,E,guard=()):
        self.E=E;self.guard=tuple(guard);self.memo={}
    def rup(self,c=(),ass=()):
        return self.E.rup(tuple(c)+tuple(-x for x in ass)+self.guard)
    def split(self,c,ass,bits):
        # split constant arity gate rules, or paid log boundary states
        if not bits:return self.rup(c,ass)
        a,*rest=bits
        self.split(c,tuple(ass)+(a,),rest)
        self.split(c,tuple(ass)+(-a,),rest)
        return self.rup(c,ass)
    def XOR(self,a,b):
        E=self.E
        if a==b:return E.false
        if a==-b:return E.true
        if a==E.false:return b
        if b==E.false:return a
        if a==E.true:return -b
        if b==E.true:return -a
        return E.Or(E.And(a,-b),E.And(-a,b))
    def eq(self,a,b,bs=()):
        if a==b:return
        for c in ((-a,b),(a,-b)):
            try:self.rup(c)
            except AssertionError:self.split(c,(),list(bs))
    def X(self,m):
        if not m:return self.E.false
        a=m.bit_length();return self.XOR(self.X(m^(1<<(a-1))),a)
    def combine(self,a,b):
        if a>b:a,b=b,a
        if (a,b) in self.memo:return self.memo[a,b]
        x,y,z=self.X(a),self.X(b),self.X(a^b)
        lhs=self.XOR(x,y)
        if not a or a==b:assert lhs==z
        else:
            u=1<<(b.bit_length()-1)
            if a&u:
                A=a^u;B=b^u
                j=self.combine(A,B)
                self.eq(lhs,j,[self.X(A),self.X(B),u.bit_length()])
            else:
                B=b^u;j=self.combine(a,B)
                self.eq(lhs,self.XOR(j,u.bit_length()),[x,self.X(B),u.bit_length()])
            self.eq(lhs,z)
        self.memo[a,b]=z
        return z
    def linear(self,eqs,target,rhs):
        # under assumptions eqs (mask,bit), derive consequence using explicit xor basis
        piv={};ts=[]
        for j,(m,b) in enumerate(eqs):
            r=m;v=b;which=1<<j
            while r:
                u=r&-r
                if u not in piv:piv[u]=(r,v,which);break
                R,V,W=piv[u];r^=R;v^=V;which^=W
            else:
                if v:
                    self.sum_eqs(eqs,which,0,1)
                    return
        r=target;v=rhs;which=0
        while r:
            u=r&-r
            assert u in piv,(eqs,target,rhs)
            R,V,W=piv[u];r^=R;v^=V;which^=W
        assert v==0
        self.sum_eqs(eqs,which,target,rhs)
    def sum_eqs(self,eqs,which,target,rhs):
        ass=[bitlit(self.X(m),b) for m,b in eqs]
        # Canonical sum parity under all assumptions.
        m=b=0
        for i,(q,v) in enumerate(eqs):
            if not which>>i&1:continue
            x=self.X(m);y=self.X(q);z=self.combine(m,q)
            self.rup((bitlit(z,b^v),),ass)
            m^=q;b^=v
        assert (m,b)==(target,rhs)
        self.rup((bitlit(self.X(target),rhs),),ass)
    def source(self,groups):
        for mask,rhs,gs in groups:
            if not mask:
                if rhs:self.rup()
                continue
            cur=mask&-mask;last=cur.bit_length()
            for z,a,b in gs:
                assert a+1==last
                native=z+1;combined=self.combine(cur,1<<b)
                # Actual source XOR truth table plus parity prefix implication.
                self.eq(native,self.XOR(a+1,b+1),[a+1,b+1])
                self.eq(native,combined,[a+1,b+1])
                cur^=1<<b;last=native
            assert cur==mask
            self.rup((bitlit(self.X(mask),rhs),))
    def map_core(self,rows,n,forms,free):
        # Each parametrized core literal expression proved from original affine rows.
        def lift(m):return sum(1<<free[i] for i in range(len(free)) if m>>i&1)
        for i,(m,b) in enumerate(forms):
            fm=lift(m);target=(1<<i)^fm
            self.linear(rows,target,b)
            self.rup((bitlit(self.X(target),b),))
            self.combine(1<<i,fm)
            self.eq(i+1,bitlit(self.X(fm),1^b),[i+1,self.X(fm)])
        return lift
    def table(self,root,lift,clause_of,forms):
        E=self.E
        def ass(W,s):return tuple(bitlit(self.X(lift(v)),b) for v,b in zip(W,s))
        def visit(N):
            if N.children:
                L,R=N.children;visit(L);visit(R)
            for s in N.states:
                if N.count[s]:continue
                a0=ass(N.W,s)
                if N.children is None:
                    # Every extension to U forbidden: raw clause's false literal equations
                    # are consequences of the interface boundary values.
                    c=clause_of[N.flat]
                    for i,sig in c:
                        m,b=forms[i];self.linear([(lift(v),a) for v,a in zip(N.W,s)],lift(m),b^1^sig)
                    self.rup((),a0)
                else:
                    W=L.W+R.W;bits=[self.X(lift(v)) for v in W]
                    for a,b in itertools.product(L.states,R.states):
                        aa=ass(L.W,a)+ass(R.W,b);eqs=[(lift(v),x) for v,x in zip(W,a+b)]
                        # direct RREF for compatibility, no model enumeration.
                        D=max((v.bit_length() for v,x in eqs),default=0)
                        rr,_=S.rref(eqs,D)
                        if rr is None:self.linear(eqs,0,1)
                        else:
                            mismatch=False
                            for v,x in zip(N.W,s):
                                # Evaluate parent by solving child boundary in ambient coordinate.
                                vv=lift(v);sol=S.evaluator(tuple(q for q,t in eqs),tuple(t for q,t in eqs),max(D,vv.bit_length()))
                                out=S.dot(vv,sol)
                                if out!=x:
                                    self.linear(eqs,vv,out);mismatch=True;break
                            if not mismatch:assert not L.count[a] or not R.count[b]
                        self.rup((),a0+aa)
                    self.split((),a0,bits)
        visit(root);assert root.count[()]==0
        return self.rup()

def fixture(m,dense=5,inconsistent=True):
    # Distinct copies at each edge make bare core CNF satisfiable. For
    # each edge only two local clauses constrain equal/opposite values.
    # Every copy = shared dense parity xor one cyclic private bit.
    n=2*m+dense+m;h=0
    H=sum(1<<(2*m+j) for j in range(dense))
    C=[];rows=[]
    for i in range(m):
        a=2*i;b=a+1
        rows.extend([((1<<a)|H|(1<<(2*m+dense+i)),0),
                     ((1<<b)|H|(1<<(2*m+dense+(i+1)%m)),0)])
        neq=bool(inconsistent and i==m-1)
        C.extend([((a,1),(b,1 if neq else 0)),((a,0),(b,0 if neq else 1))])
    return C,rows,n,h

def info(C,rows,n,h,cap=16):
    rr,piv=S.projection(rows,n,h)
    assert rr is not None
    d,forms=S.parametrize(rr,piv,n);free=[j for j in range(n) if j not in piv]
    flats=S.flats(C,forms,d);clause_of={}
    for c in C:
        F,_=S.rref([(forms[i][0],forms[i][1]^1^sig) for i,sig in c],d)
        if F in flats:clause_of[F]=c
    # Order sibling leaves by original edge. Balancing consecutive edge
    # ranges gives width 2 (or 3 if an odd cut splits a pair).
    ids=[]
    for c in C:
        F,_=S.rref([(forms[i][0],forms[i][1]^1^sig) for i,sig in c],d)
        if F in flats and flats.index(F) not in ids:ids.append(flats.index(F))
    t=S.balanced(ids);w=S.width(t,flats,d)
    if cap<1 or w>=cap.bit_length() or (1<<w)>cap:raise S.TooWide
    B=1<<w
    root=S.Node(t,flats,d,(),B)
    assert set(clause_of)==set(flats)
    return root,forms,free,clause_of,d,B

def prove(E,C,rows,n,h,guard=()):
    F,groups=formulas(C,rows,n,h)
    root,forms,free,clause_of,d,B=info(C,rows,n,h)
    assert root.count[()]==0
    P=Proof(E,guard);P.source(groups);lift=P.map_core(rows,n,forms,free)
    terminal=P.table(root,lift,clause_of,forms)
    print('proved separator',len(C),'core clauses',d,'free bits',B,'table cap',len(raw(F)),'literal raw bits',len(E.rec),'proof records',flush=True)
    return terminal

def family(fs):
    # Exact Selector.family recursion, with [[]] base and literal singleton handled by caller.
    if not fs:return [()],[],()
    left,*tail=fs
    right,gs,base=family(tail)
    j=max(width(left),width(right))
    F=[((j,1),)+c for c in left]+[((j,0),)+c for c in right]+[((j,1),(j,0))]
    guards=[(j+1,)]+[(-j-1,)+g for g in gs]
    return F,guards,(-j-1,)+base

def run(m,out):
    C,rows,n,h=fixture(m)
    F,_=formulas(C,rows,n,h)
    FE=signed(F);E=ER(FE,width(F))
    terminal=prove(E,C,rows,n,h)
    size=writeproof(E,out,terminal,(),{'raw':list(raw(F)),'m':m})
    print('row',len(F),width(F),size,E.stats,flush=True)
    check(out,out+'.expanded')

def multi(ms,out):
    specs=[fixture(m) for m in ms]
    fs=[formulas(*args)[0] for args in specs]
    F,guards,base=family(fs)
    E=ER(signed(F),width(F))
    for args,g in zip(specs,guards):prove(E,*args,g)
    E.rup(base)
    t=E.rup(())
    size=writeproof(E,out,t,(),{'raw':list(raw(F)),'ms':ms,'rows':[list(raw(f)) for f in fs]})
    print('residual',len(F),width(F),size,E.stats,flush=True)
    check(out,out+'.expanded')
if __name__=='__main__':
    if sys.argv[1]=='multi':multi([int(x) for x in sys.argv[3:]],sys.argv[2])
    else:run(int(sys.argv[1]),sys.argv[2])
