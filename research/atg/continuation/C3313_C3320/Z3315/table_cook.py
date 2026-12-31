"""Literal native CNF for the actual 19-tag normalized PA calculus.
Fixed paid tables of canonical syntax nodes, local substitution certificates,
and proof instructions; no PA proof soundness accepted as an oracle.
"""
from pathlib import Path
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3217_C3224/D3218'))
from rank_sat import CNF,N
from trees import *
from functools import lru_cache
TAGS={'z':0,'v':1,'s':2,'a':3,'m':4,'eq':5,'imp':6,'neg':7,'all':8,'ex':9}
def code(x):
    if x[0]=='z':return (0,0,0)
    if x[0]=='v':return (1,x[1],0)
    raise ValueError
class Compiler:
    def __init__(self,n,t,p,target=EQ(S(Z),Z),fixed=None):
        assert n>=1 and t>=0 and p>=1
        self.n=n;self.t=t;self.p=p;self.q=max(5,(max(n,t,p)+2).bit_length());q=self.q
        self.total=(n*3+t*7+p*8)*q+n+t+p;self.fixed=fixed or {};self.C=CNF(self.total-len(self.fixed));self.off=0;self.wireoff=0
        self.ns=[self.row(3)for _ in range(n)]
        # transform fields mode, in,out,depth,param,child1,child2
        self.ts=[self.row(7)for _ in range(t)]
        # proof fields tag,a,b,c,out,tr1,tr2,unused
        self.ps=[self.row(8)for _ in range(p)]
        for i,row in enumerate(self.ns):self.need(self.imp(row[0],self.node_rule(i,row)))
        for i,row in enumerate(self.ts):self.need(self.imp(row[0],self.trans_rule(i,row)))
        for i,row in enumerate(self.ps):self.need(self.imp(row[0],self.proof_rule(i,row)))
        # Any active accepted line with the target suffices: truncate after it.
        self.need(self.OR([self.AND(r[0],self.pat(r[5],self.static(target)))for r in self.ps]))
        # Retain exact width including unused paid fields.
        self.C.clauses.extend([[(i,True),(i,False)]for i in range(self.C.next)])
    def wire(self):
        i=self.off;self.off+=1
        if i in self.fixed:return self.C.one if self.fixed[i] else self.C.zero
        w=self.wireoff;self.wireoff+=1;return w
    def row(self,k):
        r=[self.wire()]
        for _ in range(k):r.append(tuple(self.wire() for _ in range(self.q)))
        return tuple(r)
    def c(self,n):return tuple(self.C.one if n>>i&1 else self.C.zero for i in range(self.q))
    def NOT(self,a):return self.C.XOR(a,self.C.one)
    @lru_cache(None)
    def and2(self,a,b):return a if a==b else self.C.AND(a,b)
    def AND(self,*xs):
        z=self.C.one
        for a in xs:z=self.and2(*sorted((z,a)))
        return z
    def OR(self,xs):
        z=self.C.zero
        for a in xs:z=self.NOT(self.AND(self.NOT(z),self.NOT(a)))
        return z
    def imp(self,a,b):return self.OR((self.NOT(a),b))
    def eq(self,a,b):
        if type(b)is int:b=self.c(b)
        return self.AND(*(self.NOT(self.C.XOR(x,y))for x,y in zip(a,b)))
    def oneof(self,a,L):return self.OR(self.eq(a,i)for i in L)
    def lt(self,a,b):
        if type(b)is int:b=self.c(b)
        z=self.C.zero
        for x,y in zip(a,b):z=self.OR((self.AND(self.NOT(x),y),self.AND(self.NOT(self.C.XOR(x,y)),z)))
        return z
    def adds(self,a,b,c):
        carry=self.C.zero;tests=[]
        for x,y,z in zip(a,b,c):
            q=self.C.XOR(x,y);tests.append(self.NOT(self.C.XOR(z,self.C.XOR(q,carry))))
            carry=self.OR((self.AND(x,y),self.AND(q,carry)))
        return self.AND(*tests,self.NOT(carry))
    def need(self,a):self.C.clauses.append([(a,True)])
    @lru_cache(None)
    def lookup(self,kind,ref):
        rows={'n':self.ns,'t':self.ts,'p':self.ps}[kind]
        hits=[self.AND(r[0],self.eq(ref,i))for i,r in enumerate(rows)]
        fields={'n':3,'t':7,'p':8}[kind]
        return (self.OR(hits),)+tuple(tuple(self.OR(self.AND(h,r[j][b])for h,r in zip(hits,rows))for b in range(self.q))for j in range(1,fields+1))
    def node(self,z):return self.lookup('n',z)
    def has(self,z,tag):a,g,x,y=self.node(z);return self.AND(a,self.eq(g,tag))
    def typ(self,z,form):a,g,x,y=self.node(z);return self.AND(a,self.oneof(g,range(5,10)if form else range(5)))
    def pat(self,z,pat):
        if isinstance(pat,list):return self.eq(z,tuple(pat))
        if isinstance(pat,tuple)and pat and isinstance(pat[0],str):
            a,g,x,y=self.node(z);tag=pat[0];q=self.AND(a,self.eq(g,TAGS[tag]))
            if tag=='v':return self.AND(q,self.eq(x,pat[1]))
            return self.AND(q,*(self.pat(r,c)for r,c in zip((x,y),pat[1:])))
        # actual dynamic node ref vector
        return self.eq(z,pat)
    def static(self,x):return x
    def node_rule(self,i,r):
        a,g,x,y=r;forms=[]
        forms += [self.AND(self.eq(g,0),self.eq(x,0),self.eq(y,0)),
                  self.AND(self.eq(g,1),self.lt(x,self.n+1),self.eq(y,0))]
        for tag in range(2,10):
            arity=2 if tag in (3,4,5,6)else 1
            typ=tag>=6
            req=[self.eq(g,tag),self.typ(x,typ),self.lt(x,i)]
            req+= [self.typ(y,typ),self.lt(y,i)]if arity==2 else [self.eq(y,0)]
            forms.append(self.AND(*req))
        unique=[self.imp(old[0],self.NOT(self.AND(self.eq(g,old[1]),self.eq(x,old[2]),self.eq(y,old[3]))))for old in self.ns[:i]]
        return self.AND(self.OR(forms),*unique)
    def trmatch(self,ref,i,mode,x,y,d,param):
        a,m,X,Y,D,P,c1,c2=self.lookup('t',ref)
        return self.AND(a,self.lt(ref,i),self.eq(m,mode),self.eq(x,X),self.eq(y,Y),self.eq(d,D),self.eq(param,P))
    def trans_rule(self,i,r):
        a,m,x,y,d,param,c1,c2=r;ax,g,u,v=self.node(x);ay,h,U,Vv=self.node(y)
        z0=self.AND(self.eq(g,0),self.eq(x,y))
        # variable transformations
        equal=self.eq(x,y);dltu=self.lt(d,u);ultd=self.lt(u,d);ud=self.eq(u,d)
        shift=self.AND(self.eq(m,0),self.eq(h,1),self.adds(u,d,U))
        inst=self.AND(self.eq(m,1),self.OR((self.AND(ultd,equal),self.AND(ud,self.trmatch(c1,i,self.c(0),param,y,d,self.c(0))),self.AND(dltu,self.eq(h,1),self.adds(U,self.c(1),u)))))
        lifting=self.AND(self.eq(m,2),self.OR((self.AND(ultd,equal),self.AND(self.NOT(ultd),self.eq(h,1),self.adds(u,self.c(1),U)))))
        nxt=self.AND(self.eq(m,3),self.OR((self.AND(ud,self.eq(h,2),self.eq(U,x)),self.AND(self.NOT(ud),equal))))
        variable=self.AND(self.eq(g,1),self.OR((shift,inst,lifting,nxt)))
        # same constructors, children carry same or increased binder depth.
        rest=[]
        for tag in range(2,10):
            if tag in (8,9):
                d1=self.lookup('t',c1)[4]
                req=self.AND(self.adds(d,self.c(1),d1),self.trmatch(c1,i,m,u,U,d1,param))
            else:req=self.trmatch(c1,i,m,u,U,d,param)
            if tag in (3,4,5,6):req=self.AND(req,self.trmatch(c2,i,m,v,Vv,d,param))
            rest.append(self.AND(self.eq(g,tag),self.eq(h,tag),req))
        return self.AND(ax,ay,self.oneof(m,range(4)),self.imp(self.eq(m,0),self.typ(x,False)),self.imp(self.eq(m,1),self.typ(param,False)),self.OR([z0,variable]+rest))
    def proof_rule(self,i,r):
        _,tag,a,b,c,out,t1,t2,_=r
        F=lambda z:self.typ(z,True);T=lambda z:self.typ(z,False)
        def B(n,cond):return self.AND(self.eq(tag,n),cond)
        def prev(z):
            R=self.lookup('p',z);return self.AND(R[0],self.lt(z,i)),R[5]
        def tr(z,mode,x,param):
            R=self.lookup('t',z);y=R[3]
            return self.AND(R[0],self.eq(R[1],mode),self.eq(R[2],x),self.eq(R[4],0),self.eq(R[5],param)),y
        checks=[]
        checks += [B(0,self.AND(F(a),self.pat(out,('imp',a,a)))),
 B(1,self.AND(F(a),F(b),self.pat(out,('imp',a,('imp',b,a))))),
 B(2,self.AND(F(a),F(b),F(c),self.pat(out,('imp',('imp',a,('imp',b,c)),('imp',('imp',a,b),('imp',a,c)))))),
 B(3,self.AND(F(a),self.pat(out,('imp',('neg',('neg',a)),a)))),
 B(4,self.AND(F(a),self.pat(out,('imp',a,('neg',('neg',a))))))]
        ha,pa=prev(a);hb,pb=prev(b);_,g,x,y=self.node(pa)
        checks += [B(5,self.AND(ha,self.eq(g,6),self.pat(out,('imp',('neg',y),('neg',x))))),
 B(6,self.AND(ha,hb,self.eq(g,6),self.eq(x,pb),self.eq(out,y))),
 B(7,self.AND(T(a),self.pat(out,('eq',a,a))))]
        h1,x=tr(t1,1,a,b);h2,y=tr(t2,1,a,c)
        checks += [B(8,self.AND(F(a),T(b),T(c),h1,h2,self.pat(out,('imp',('eq',b,c),('imp',x,y))))),
 B(9,self.OR(self.AND(self.eq(a,j),self.pat(out,f))for j,f in enumerate(PA)))]
        # induction: inst f zero; next-map f
        R=self.lookup('t',t1);zero=R[5]
        h1,x=tr(t1,1,a,zero);h2,y=tr(t2,3,a,self.c(0))
        checks += [B(10,self.AND(F(a),self.has(zero,0),h1,h2,self.pat(out,('imp',('neg',('imp',x,('neg',('all',('imp',a,y))))),('all',a))))),
 B(11,self.AND(ha,self.pat(out,('all',pa))))]
        ht,x=tr(t1,1,a,b)
        checks += [B(12,self.AND(F(a),T(b),ht,self.pat(out,('imp',('all',a),x)))),
 B(13,self.AND(F(a),F(b),self.pat(out,('imp',('all',('imp',a,b)),('imp',('all',a),('all',b))))))]
        hl,y=tr(t1,2,a,self.c(0))
        checks.append(B(14,self.AND(F(a),F(b),hl,self.pat(out,('imp',('all',('imp',y,b)),('imp',a,('all',b)))))))
        checks.append(B(15,self.AND(F(a),T(b),ht,self.pat(out,('imp',x,('ex',a))))))
        checks.append(B(16,self.AND(F(a),self.pat(out,('imp',('neg',('all',('neg',a))),('ex',a))))))
        checks.append(B(17,self.AND(F(a),self.pat(out,('imp',('ex',a),('neg',('all',('neg',a))))))))
        checks.append(B(18,self.AND(F(a),F(b),self.pat(out,('imp',('imp',('neg',b),('neg',a)),('imp',a,b))))))
        return self.AND(F(out),self.OR(checks))

class Receipt:
    def __init__(self):
        self.nodes=[];self.dct={};self.ts=[];self.ps=[]
    def intern(self,f):
        if f in self.dct:return self.dct[f]
        tag=f[0]
        if tag=='v':row=(TAGS[tag],f[1],0)
        elif tag=='z':row=(TAGS[tag],0,0)
        else:
            vals=[self.intern(a)for a in f[1:]]
            row=(TAGS[tag],vals[0],vals[1]if len(vals)==2 else 0)
        i=len(self.nodes);self.nodes.append(row);self.dct[f]=i;return i
    def trans(self,f,mode,d=0,t=None):
        modeid={'shift':0,'inst':1,'lift':2,'next':3}[mode];kids=[]
        if f[0]=='v' and mode=='inst' and f[1]==d:kids=[self.trans(t,'shift',d)]
        elif f[0]not in ('z','v'):
            kids=[self.trans(k,mode,d+int(f[0]in ('all','ex')),t)for k in f[1:]]
        f1=tree_map(f,mode,d,t)
        a=self.intern(f);b=self.intern(f1);par=self.intern(t)if mode=='inst'else 0
        idx=len(self.ts);self.ts.append((modeid,a,b,d,par,*(kids+[0,0])[:2]));return idx
    def add(self,tag,args,out):
        a=[]
        for x,k in zip(args,SPEC[tag]):
            a.append(self.intern(x)if k in ('F','T')else len(self.ps)-1-x if k=='I'else x)
        a=(a+[0,0,0])[:3];t1=t2=0
        if tag==8:t1=self.trans(args[0],'inst',0,args[1]);t2=self.trans(args[0],'inst',0,args[2])
        elif tag==10:t1=self.trans(args[0],'inst',0,Z);t2=self.trans(args[0],'next')
        elif tag in (12,15):t1=self.trans(args[0],'inst',0,args[1])
        elif tag==14:t1=self.trans(args[0],'lift')
        o=self.intern(out);self.ps.append((tag,*a,o,t1,t2,0))
    def bits(self,C):
        q=C.q;out=[]
        for rows,cap,width in [(self.nodes,C.n,3),(self.ts,C.t,7),(self.ps,C.p,8)]:
            assert len(rows)<=cap
            for i in range(cap):
                out.append(int(i<len(rows)));row=rows[i]if i<len(rows)else (0,)*width
                for v in row:
                    assert v<1<<q;out.extend((v>>j)&1 for j in range(q))
        assert len(out)==C.total
        return tuple(out)

def decode_receipt(C,bits,target=EQ(S(Z),Z)):
    """Independent explicit syntax projection. Transform lanes are a
    paid local certificate; direct expanded proof validation rechecks output.
    For arbitrary DAG size this projection can be enormous; use expanded tree
    only for mathematical conversion/finite controls, NOT as the FP checker.
    """
    if len(bits)!=C.total or any(v not in (0,1)for v in bits):return None
    off=0
    def rows(n,k):
        nonlocal off
        ans=[]
        for _ in range(n):
            a=bits[off];off+=1;row=[]
            for j in range(k):
                row.append(sum(v<<i for i,v in enumerate(bits[off:off+C.q])));off+=C.q
            ans.append((a,*row))
        return ans
    nodes=rows(C.n,3);trans=rows(C.t,7);ps=rows(C.p,8)
    rev={v:k for k,v in TAGS.items()};table={};prev={};lines=[]
    try:
        for i,(a,tag,x,y) in enumerate(nodes):
            if not a:continue
            name=rev[tag]
            f=(name,)if tag==0 else (name,x)if tag==1 else (name,table[x],table[y])if tag in (3,4,5,6)else (name,table[x])
            if not(term(f)or form(f)):return None
            table[i]=f
        for i,(a,tag,x,y,z,o,t1,t2,u) in enumerate(ps):
            if not a:continue
            args=tuple(table[v]if k in ('F','T')else len(lines)-1-prev[v]if k=='I'else v for v,k in zip((x,y,z),SPEC[tag]))
            prev[i]=len(lines);line=(tag,args,table[o]);lines.append(line)
            if table[o]==target and verify(lines,target):return tuple(lines)
    except (KeyError,IndexError,ValueError):return None
    return None

def family(N0):
    """Actual canonical native raw generator, all three paid tables size N.
    Literal unary native variable names make this costly but polynomial.
    """
    assert type(N0)is int and N0>=1
    C=Compiler(N0,N0,N0)
    return C,N.encode_formula(C.C.clauses)
def witness_from_receipt(C,r):
    assert not C.fixed
    return C.C.eval(r.bits(C))
def receipt_from_valid(C,raw,assignment):
    # Polynomial paid bit-vectors: no expanded tree or numeric Gödel code.
    assert not C.fixed
    if not N.raw_verify(raw,assignment) or not C.C.literal_gate_check(assignment):return None
    return tuple(assignment[:C.total])
def repad_bits(C,bits,D):
    """Ordinary paid table-padding and bit-width enlargement."""
    assert C.n<=D.n and C.t<=D.t and C.p<=D.p and C.q<=D.q
    assert len(bits)==C.total
    out=[];i=0
    for n,m,k in [(C.n,D.n,3),(C.t,D.t,7),(C.p,D.p,8)]:
        for row in range(n):
            out.append(bits[i]);i+=1
            for q in range(k):
                out+=bits[i:i+C.q];i+=C.q;out += [0]*(D.q-C.q)
        out += [0]*((m-n)*(1+k*D.q))
    assert i==C.total and len(out)==D.total
    return tuple(out)
