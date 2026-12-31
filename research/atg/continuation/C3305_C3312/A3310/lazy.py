"""Pay target ER proof records, not inaccessible unused dense target rows.
Exact historical D3218 binary gate-CNF indexing and A3270 pullback.
"""
from pathlib import Path
import sys,itertools
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C3297_C3304/A3302'))
from stream import *
class Dense:
    def __init__(self,T,d,k):
        assert k>0 and len(T)==d[0]*d[1]*d[2]
        self.T=T;self.d=d;self.k=k;self.H=len(T);self.stride=sum(d)
        self.NB=k*self.stride;self.G=3*k-1;self.Q=10*k-3
        self.n=self.NB+2+self.H*self.G
        self.q=2+self.H*self.Q+self.n
    def base(self,cell):return self.NB+2+cell*self.G
    def product(self,cell,l):return self.base(cell)+2*l+2
    def output(self,cell):return self.base(cell)+self.G
    def unit(self,cell):return 2+(cell+1)*self.Q-1
    def prime(self,cell,l):
        a,b,c=self.d;i=cell//(b*c);j=(cell//c)%b;h=cell%c
        return tuple(l*self.stride+u+1 for u in (i,a+j,a+b+h))
    def row(self,i):
        if not 0<=i<self.q:raise ValueError('initial occurrence')
        if i==0:return frozenset({-self.NB-1}),None
        if i==1:return frozenset({self.NB+2}),None
        if i>=2+self.H*self.Q:
            w=i-(2+self.H*self.Q)+1
            return frozenset({w,-w}),None
        cell,r=divmod(i-2,self.Q);base=self.base(cell)
        if r<6*self.k:
            l,t=divmod(r,6);a,b,c=self.prime(cell,l)
            w=base+2*l+1
            if t>=3:t-=3;a,b=w,c;w+=1
            C=(frozenset((-w,a)),frozenset((-w,b)),frozenset((w,-a,-b)))[t]
            return C,('a',w,a,b,cell)
        if r==self.Q-1:
            w=self.output(cell);return frozenset({w if self.T[cell]else -w}),('u',w,cell)
        l,t=divmod(r-6*self.k,4);l+=1
        w=base+2*self.k+l;a=self.product(cell,0)if l==1 else w-1;b=self.product(cell,l)
        C=tuple(map(frozenset,((a,b,-w),(a,-b,w),(-a,b,w),(-a,-b,-w))))[t]
        return C,('x',w,a,b,cell)
class LazyCheck:
    """Exact R2537 State rules on a lazy original initial occurrence list."""
    def __init__(self,O):self.O=O;self.n=O.n;self.db=[];self.used=set()
    def get(self,i):
        if not 0<=i<self.O.q+len(self.db):raise ValueError('occurrence')
        if i<self.O.q:self.used.add(i);return self.O.row(i)[0]
        return self.db[i-self.O.q]
    def emit(self,r):
        tag=r[0];i=self.O.q+len(self.db)
        if tag=='e':
            _,z,a,b=r
            if z!=self.n+1 or not all(0<abs(x)<=self.n for x in (a,b)):raise ValueError('fresh')
            self.db.extend(map(frozenset,((-z,a),(-z,b),(z,-a,-b))));self.n=z;return i
        if tag=='s':
            _,j,k,p,C=r;C=frozenset(C);a,b=self.get(j),self.get(k)
            if p not in a or -p not in b or C!=(a-{p})|(b-{-p}):raise ValueError('resolution')
        elif tag=='w':
            _,j,C=r;C=frozenset(C)
            if not self.get(j)<=C:raise ValueError('weakening')
        elif tag=='t':
            C=frozenset(r[1])
            if not any(-x in C for x in C):raise ValueError('tautology')
        else:raise ValueError('tag')
        if not all(0<abs(x)<=self.n for x in C):raise ValueError('bound')
        self.db.append(C);return i

class STLifting:
    def __init__(self,F):
        self.Fraw,self.R,self.P,self.M,self.s,self.proof,self.ss,self.C,_,_=setup(F)
        self.O=Dense(self.R.T,self.R.dim,self.R.k)
        self.map={};self.refs={};self.cells=set();self.units={}
    def factor(self,v):
        O=self.O;M=self.M;R=self.R;ss=self.ss
        l,u=divmod(v-1,O.stride);a,b,c=R.dim
        # Read actual ST factor value, not guessed from coordinate.
        if l<len(R.matrices):
            rs,cs=R.matrices[l]
            if u<a:return M.one if u in rs else M.zero
            if u<a+b:return M.one if u-a in cs else M.zero
            h=u-a-b;return M.one if h==l else ss[l] if h==c-1 else M.zero
        j,t=divmod(l-len(R.matrices),2)
        def bit(x):return ss[x[1]]if isinstance(x,tuple)else M.one if x else M.zero
        A=[[bit(x)for x in row]for row in R.blocks[j]]
        if u<a:return A[u-3*j][t] if 3*j<=u<3*j+3 else M.zero
        if u<a+b:
            x=u-a;return M.one if x==3*j+t else A[t][2] if x==3*j+2 else M.zero
        return M.one if u-a-b==c-1 else M.zero
    def literal(self,l):
        v=abs(l);O=self.O;M=self.M
        if not 0<v<=O.n:raise ValueError('initial literal')
        if v<=O.NB:z=self.factor(v)
        elif v==O.NB+1:z=M.zero
        elif v==O.NB+2:z=M.one
        else:
            cell=(v-O.NB-3)//O.G;self.ensure(cell);z=self.map[v]
        return z if l>0 else -z
    def ensure(self,cell):
        if cell in self.cells:return
        O=self.O;M=self.M;P=self.P;R=self.R
        T=triples(M,R,self.ss,cell)
        assert [(l,tr)for l,tr in enumerate(T)if M.zero not in tr]==self.C.get(cell,[])
        active=[];W=[];eqs=[];old=None;sp=M.zero;equiv=None
        for l,tr in enumerate(T):
            assert tr==tuple(self.factor(v)for v in O.prime(cell,l))
            p=O.product(cell,l);x=M.AND(tr[0],tr[1]);v=M.AND(x,tr[2]);self.map[p-1]=x;self.map[p]=v
            u,canon,ee=M.product(tr);assert u==v
            full=v if not l else M.XOR(old,v)
            if l:self.map[O.base(cell)+2*O.k+l]=full
            if M.zero in tr:
                assert canon==M.zero;pzero=rup(P,{-v},ee+[M.zz]);spnew=sp
                equiv=M.eq(full,spnew,([pzero,M.zz]if not l else equiv+[pzero]+defs(M,full)),[]if not l else [old,sp])
            else:
                active.append(v);W.append(canon);eqs.append(ee);spnew=M.XOR(sp,v)
                equiv=M.eq(full,spnew,defs(M,spnew)+[M.zz]if not l else equiv+defs(M,full)+defs(M,spnew),[v]if not l else [old,sp,v])
            old=full;sp=spnew
        x,y,e=M.congruence(active,W,eqs);assert x==sp
        norm,z,bc=M.normalize0(W);er=M.trans(x,y,z,e,bc)
        bit=R.T[cell];ref=row_cert(M,R,self.ss,self.s,self.proof,cell,norm,z,bit)
        au=rup(P,{sp if bit else -sp},er+[ref])
        self.units[cell]=rup(P,{full if bit else -full},equiv+[au])
        assert self.map[O.output(cell)]==full
        self.cells.add(cell)
    def ref(self,i):
        if i in self.refs:return self.refs[i]
        C,g=self.O.row(i);M=self.M;P=self.P;I=frozenset(self.literal(l)for l in C)
        if g is None:
            ref=P.emit(('t',I))if any(-l in I for l in I)else M.zz
        elif g[0]=='u':ref=self.units[g[2]]
        else:
            op,w,a,b,cell=g
            ref=M.prove(I,defs(M,self.literal(w)),[self.literal(a),self.literal(b)])
        assert P.db[ref]==I;self.refs[i]=ref;return ref

def convert(O,L,word,require_empty=True):
    """Literal A3270 alias-safe proof substitution with demand initial refs.
    If prefix testing, require_empty=False is explicit; no soundness claim
    of nonempty terminal as a refutation."""
    T=LazyCheck(O);P=L.P;mp={};ind=[];collision=0
    def lit(l):
        v=abs(l);z=L.literal(v)if v<=O.n else mp[v]
        return z if l>0 else -z
    def clause(C):return frozenset(lit(l)for l in C)
    def ref(i):return L.ref(i)if i<O.q else ind[i-O.q]
    try:
        rows,term=decode(word)
        for r in rows:
            i=T.emit(r);tag=r[0]
            if tag=='e':
                _,z,a,b=r;a1,b1=lit(a),lit(b);z1=P.n+1;p=P.emit(('e',z1,a1,b1));mp[z]=z1
                ind.extend([p,p+1,p+2])
                assert all(P.db[p+j]==clause(T.get(i+j))for j in range(3));continue
            C=clause(T.get(i))
            if tag=='t':p=P.emit(('t',C))
            elif tag=='w':p=P.emit(('w',ref(r[1]),C))
            else:
                _,a,b,v,_=r;ar,br,w=ref(a),ref(b),lit(v)
                V=(P.db[ar]-{w})|(P.db[br]-{-w});assert V<=C
                p=P.emit(('s',ar,br,w,V))
                if V!=C:p=P.emit(('w',p,C));collision+=1
            ind.append(p);assert P.db[p]==C
        C=T.get(term)
        if require_empty and C:raise ValueError('not refutation')
        terminal=ref(term);assert P.db[terminal]==clause(C)
        output=encode_proof(P.records,terminal)
        return output,T,terminal,collision
    except (ValueError,IndexError,TypeError,KeyError):return None
