"""Fixed syntactic Extended Frege-style checker and actual ER->EF compiler.
Finite sound inference schemata; no semantic tautology oracle. Formulas have
an acyclic arena, checked ordinary tree expansion bound, fresh extension axioms.
This is a chosen p-equivalent EF verifier, not an archived EF proof numbering."""
from pathlib import Path
import sys,itertools,gzip,json
base=Path(__file__).resolve().parents[1]/'R2537'
sys.path.insert(0,str(base))
import native_prefix as N
# Formula opcodes: 0 false,1 true,2 var,3 neg,4 or,5 and,6 imp,7 iff.
arity={0:0,1:0,2:1,3:1,4:2,5:2,6:2,7:2}
# Fixed schemata use strings as metavariables; N is genuine negation.
def o(x,y):return (4,x,y)
def a(x,y):return (5,x,y)
def imp(x,y):return (6,x,y)
def neg(x):return (3,x)
def iff(x,y):return (7,x,y)
F=(0,);T=(1,)
# The premises and conclusion of each fixed substitution rule.
X,Y,Z,P,Q='X','Y','Z','P','Q'
RULES=[
 ([],imp(X,X)), # 0 identity
 ([],imp(a(X,Y),X)), #1 projection
 ([],imp(a(X,Y),Y)), #2 projection
 ([],imp(X,o(X,Y))), #3 injection
 ([],imp(Y,o(X,Y))), #4 injection
 ([],imp(F,X)), #5 false elimination
 ([imp(X,Y),imp(Y,Z)],imp(X,Z)), #6 trans
 ([imp(X,Z),imp(Y,Z)],imp(o(X,Y),Z)), #7 disj elimination
 ([X,imp(X,Y)],Y), #8 MP
 ([Y],imp(X,Y)), #9 antecedent weakening
 ([imp(X,o(P,Y)),imp(X,o(neg(P),Y))],imp(X,Y)), #10 conditional resolution
 ([],o(P,neg(P))), #11 EM
 ([],imp(neg(neg(X)),X)), #12 DNE
 ([iff(Z,a(P,Q))],o(neg(Z),o(P,F))), #13 extension clause left
 ([iff(Z,a(P,Q))],o(neg(Z),o(Q,F))), #14 extension clause right
 ([iff(Z,a(P,Q))],o(Z,o(neg(P),o(neg(Q),F)))), #15 extension clause back
 ([imp(X,F)],neg(X)), #16 final negation
 ([],imp(X,neg(neg(X)))), #17 DN introduction
 # Standard complete implicational/negation Hilbert basis and definitional
 # bridge for the remaining fixed connectives. All are finite tautology schemas.
 ([],imp(X,imp(Y,X))), #18 Hilbert K
 ([],imp(imp(X,imp(Y,Z)),imp(imp(X,Y),imp(X,Z)))), #19 Hilbert S
 ([],imp(imp(neg(Y),neg(X)),imp(X,Y))), #20 classical
 ([],imp(o(X,Y),imp(neg(X),Y))),
 ([],imp(imp(neg(X),Y),o(X,Y))),
 ([],imp(a(X,Y),neg(imp(X,neg(Y))))),
 ([],imp(neg(imp(X,neg(Y))),a(X,Y))),
 ([],imp(iff(X,Y),a(imp(X,Y),imp(Y,X)))),
 ([],imp(a(imp(X,Y),imp(Y,X)),iff(X,Y))),
 ([],imp(T,imp(X,X))), ([],imp(imp(X,X),T)),
 ([],imp(F,neg(imp(X,X)))), ([],imp(neg(imp(X,X)),F))
]

class Aren:
    def __init__(self):
        self.nodes=[];self.idx={}
        self.false=self.node(0);self.true=self.node(1)
    def node(self,*args):
        if args not in self.idx:self.idx[args]=len(self.nodes);self.nodes.append(args)
        return self.idx[args]
    def var(self,n):return self.node(2,n)
    def not_(self,p):return self.node(3,p)
    def or_(self,p,q):return self.node(4,p,q)
    def and_(self,p,q):return self.node(5,p,q)
    def imp(self,p,q):return self.node(6,p,q)
    def iff(self,p,q):return self.node(7,p,q)
    def lit(self,l):return self.var(l) if l>0 else self.not_(self.var(-l))
    def clause(self,lits):
        out=self.false
        for p in reversed(tuple(lits)):out=self.or_(p,out)
        return out
    def forms(self,C):
        return tuple(self.lit(l) for l in sorted(C))
    def conjoin(self,cs):
        out=self.true
        for c in reversed(tuple(cs)):out=self.and_(c,out)
        return out
    def inst(self,pat,env):
        return env[pat] if isinstance(pat,str) else self.node(pat[0],*(self.inst(p,env) for p in pat[1:]))

def vars_rule(rule):
    a,b=RULES[rule]
    def walk(p):
        if isinstance(p,str):return {p}
        return set().union(*(walk(q) for q in p[1:]))
    return sorted(set().union(*(walk(p) for p in a+[b])))

class Builder:
    def __init__(self,raw):
        self.raw=raw;self.A=Aren();self.cnf=N.parse_raw(raw)
        self.n=max((abs(l) for c in self.cnf for l in c),default=0)
        self.forms=[self.A.clause(self.A.forms(c)) for c in self.cnf]
        self.F=self.A.conjoin(self.forms);self.lines=[]
        self.db=[]
        ptr=self.F;pr=self.rule(0,X=self.F)
        for c in self.forms:
            assert self.A.nodes[ptr][0]==5
            _,head,tail=self.A.nodes[ptr];assert head==c
            self.db.append(self.rule(6,pr,self.rule(1,X=head,Y=tail),X=self.F,Y=ptr,Z=head))
            pr=self.rule(6,pr,self.rule(2,X=head,Y=tail),X=self.F,Y=ptr,Z=tail);ptr=tail
    def rule(self,r,*prem,**env):
        a,b=RULES[r]
        assert sorted(env)==vars_rule(r) and len(prem)==len(a)
        for i,p in zip(prem,a):assert self.lines[i][0]==self.A.inst(p,env)
        out=self.A.inst(b,env)
        i=len(self.lines);self.lines.append((out,r,tuple(prem),tuple(env[k] for k in vars_rule(r))))
        return i
    def extension(self,z,p,q):
        A=self.A
        assert z==self.n+1 and max(abs(p),abs(q))<=self.n
        self.n=z;v=A.var(z);x=A.lit(p);y=A.lit(q)
        k=len(self.lines);self.lines.append((A.iff(v,A.and_(x,y)),100,(),(z,p,q)))
        # Fixed extension clauses; reorder and normalize the potentially
        # double-negated signed literals by ordinary Frege rule macros.
        for r,src,lits in [
            (13,(A.not_(v),x),(-z,p)),
            (14,(A.not_(v),y),(-z,q)),
            (15,(v,A.not_(x),A.not_(y)),(z,-p,-q))]:
            h=self.rule(r,k,Z=v,P=x,Q=y) if r==15 else self.rule(r,k,Z=v,P=x,Q=y)
            out=A.clause(A.forms(set(lits)))
            j=self.clause_imp(src,A.forms(set(lits)))
            hh=self.rule(8,h,j,X=A.clause(src),Y=out)
            self.db.append(self.rule(9,hh,X=self.F,Y=out))
    def injection(self,l,ls):
        A=self.A;target=A.clause(ls)
        k=ls.index(l)
        # literal -> suffix containing literal, then build earlier disjunctions.
        suffix=A.clause(ls[k+1:]);p=self.rule(3,X=l,Y=suffix)
        tail=A.or_(l,suffix)
        for x in reversed(ls[:k]):
            h=self.rule(4,X=x,Y=tail);p=self.rule(6,p,h,X=l,Y=tail,Z=A.or_(x,tail));tail=A.or_(x,tail)
        assert tail==target
        return p
    def literal_to(self,l,target):
        if l in target:return self.injection(l,target)
        A=self.A
        if A.nodes[l][0]==3 and A.nodes[A.nodes[l][1]][0]==3:
            q=A.nodes[A.nodes[l][1]][1]
            if q in target:
                p=self.rule(12,X=q);h=self.injection(q,target)
                return self.rule(6,p,h,X=l,Y=q,Z=A.clause(target))
        # Opposite polarity pivot may be represented as a double negation.
        q=A.not_(A.not_(l))
        if q in target:
            p=self.rule(17,X=l);h=self.injection(q,target)
            return self.rule(6,p,h,X=l,Y=q,Z=A.clause(target))
        raise AssertionError(('literal mapping',l,target))
    def clause_imp(self,src,dst):
        A=self.A;t=A.clause(dst);rest=A.false;p=self.rule(5,X=t)
        for l in reversed(src):
            q=self.literal_to(l,dst)
            p=self.rule(7,q,p,X=l,Y=rest,Z=t);rest=A.or_(l,rest)
        return p
    def from_clause(self,idx,src,dst):
        A=self.A;s=A.clause(src);t=A.clause(dst)
        z=self.clause_imp(src,dst)
        return self.rule(6,self.db[idx],z,X=self.F,Y=s,Z=t)
    def weaken(self,i,C,new):
        A=self.A;self.db.append(self.from_clause(i,A.forms(C),A.forms(new)))
    def taut(self,C):
        A=self.A;l=next(l for l in C if l>0 and -l in C);p=A.var(l);neg=A.not_(p);dst=A.forms(C);t=A.clause(dst)
        u=self.rule(11,P=p);v=self.literal_to(p,dst);w=self.literal_to(neg,dst)
        h=self.rule(7,v,w,X=p,Y=neg,Z=t);j=self.rule(8,u,h,X=A.or_(p,neg),Y=t)
        self.db.append(self.rule(9,j,X=self.F,Y=t))
    def resolve(self,i,j,p,C,D,out):
        A=self.A;tar=A.forms(out);T=A.clause(tar);P=A.lit(p)
        h=self.from_clause(i,A.forms(C),(P,)+tar)
        # Negation of a negative literal is syntactic double negation; the
        # canonical opposite literal maps to it by explicit DN introduction.
        k=self.from_clause(j,A.forms(D),(A.not_(P),)+tar)
        self.db.append(self.rule(10,h,k,X=self.F,P=P,Y=T))
    def finish(self,t):
        k=self.rule(16,self.db[t],X=self.F)
        return self.A.nodes,self.lines,k

def decode_er(raw,proof):
    assert N.check_er_native(raw,proof)
    D=N.Decode(proof);rec=[]
    for _ in range(D.nat()):
        t=D.nat()
        if t==0:rec.append(('e',D.nat(),D.lit(),D.lit()))
        elif t==1:rec.append(('t',D.clause()))
        elif t==2:rec.append(('s',D.nat(),D.nat(),D.lit(),D.clause()))
        else:
            assert t==3;rec.append(('w',D.nat(),D.clause()))
    end=D.nat();assert D.done()
    return rec,end

def encode_ef(nodes,lines,end):
    w=bytearray(N.encnat(len(nodes)))
    for node in nodes:w.extend(N.encnat(node[0])+[b for x in node[1:] for b in N.encnat(x)])
    w.extend(N.encnat(len(lines)))
    for f,r,p,env in lines:
        w.extend(N.encnat(f)+N.encnat(r)+N.encnat(len(p))+[b for x in p for b in N.encnat(x)])
        if r==100:
            z,a,b=env;w.extend(N.encnat(z)+N.enclit(a)+N.enclit(b))
        else:w.extend(b for x in env for b in N.encnat(x))
    w.extend(N.encnat(end)+[1]);return bytes(w)

def convert(raw,er):
    rec,end=decode_er(raw,er);b=Builder(raw);db=b.cnf.copy()
    for r in rec:
        t,*x=r
        if t=='e':
            z,p,q=x;b.extension(z,p,q);db.extend(map(frozenset,((-z,p),(-z,q),(z,-p,-q))))
        elif t=='t':
            C,=x;b.taut(C);db.append(C)
        elif t=='w':
            i,C=x;b.weaken(i,db[i],C);db.append(C)
        else:
            i,j,p,C=x;b.resolve(i,j,p,db[i],db[j],C);db.append(C)
    assert not db[end]
    return encode_ef(*b.finish(end))

def check_ef(raw,proof):
    """Independent literal formula/rule checker; never calls Builder or ER.
    Formula arena is acyclic, canonical and paid to ordinary tree size."""
    try:
        D=N.Decode(proof);nodes=[];idx={};sizes=[];maxvars=[]
        cap=(len(raw)+len(proof)+1)**3
        def node(*args):return idx[args]
        def valid_id(j):return 0<=j<len(nodes)
        for _ in range(D.nat()): # cap record count before loop
            if D.i>=D.N:return False
            op=D.nat();args=tuple(D.nat() for _ in range(arity[op]));r=(op,)+args
            if r in idx:return False
            if op==2:
                if args[0]<1:return False
                sz=1+args[0].bit_length();mv=args[0]
            else:
                if not all(valid_id(j) for j in args):return False
                sz=1+sum(sizes[j] for j in args);mv=max((maxvars[j] for j in args),default=0)
            if sz>cap:return False
            idx[r]=len(nodes);nodes.append(r);sizes.append(sz);maxvars.append(mv)
        def lit(l):
            v=node(2,abs(l))
            return v if l>0 else node(3,v)
        def clause(C):
            q=node(0)
            for l in reversed(sorted(C)):q=node(4,lit(l),q)
            return q
        cnf=N.parse_raw(raw);n=max((abs(l) for C in cnf for l in C),default=0)
        f=node(1)
        for C in reversed(cnf):f=node(5,clause(C),f)
        def inst(p,env):
            if isinstance(p,str):return env[p]
            return node(p[0],*(inst(q,env) for q in p[1:]))
        lines=[];total=0;count=D.nat()
        if count>D.N-D.i:return False
        for _ in range(count):
            k=D.nat();r=D.nat();prem=D.counted(D.nat)
            if not valid_id(k) or not all(j<len(lines) for j in prem):return False
            if r==100:
                if prem:return False
                z=D.nat();x=D.lit();y=D.lit()
                if z!=n+1 or max(abs(x),abs(y))>n:return False
                if k!=node(7,node(2,z),node(5,lit(x),lit(y))):return False
                n=z
            else:
                if not 0<=r<len(RULES):return False
                pats,concl=RULES[r];vs=vars_rule(r)
                if len(prem)!=len(pats):return False
                env={v:D.nat() for v in vs}
                if not all(valid_id(j) and maxvars[j]<=n for j in env.values()):return False
                if any(lines[j]!=inst(p,env) for j,p in zip(prem,pats)):return False
                if k!=inst(concl,env):return False
            if maxvars[k]>n:return False
            total+=sizes[k]
            if total>cap:return False
            lines.append(k)
        end=D.nat()
        return end<len(lines) and lines[end]==node(3,f) and D.done()
    except (ValueError,KeyError,TypeError,IndexError,AssertionError,OverflowError):return False

def source_ok(C,rows,n,h,t,i,B):
    """Source metadata is required paid: unary n,h,B in the wire interface.
    This Python argument form is only for explicit already-paid descriptors."""
    S=N.S
    try:
        if any(type(x)!=int for x in (n,h,i,B)) or min(n,h)<0 or B<1 or not 0<=i<=len(C):return False
        if not C or sorted(S.leaves(t))!=list(range(len(C))):return False
        if not all(type(j)==int and 0<=j<n and b in (0,1) for c in C for j,b in c):return False
        if not all(type(m)==int and 0<=m and m.bit_length()<=n+h and b in (0,1) for m,b in rows):return False
        rr,piv=S.projection(rows,n,h)
        if rr is None:return False
        d,forms=S.parametrize(rr,piv,n);flat=N.SP.flats_literal(C,forms)
        w=S.width(t,flat,d)
        return (1<<w)<=B
    except (TypeError,ValueError,IndexError,AssertionError,RecursionError):return False

def signed(C,rows,n,h,t,i,B):
    if not source_ok(C,rows,n,h,t,i,B):return None
    raw,tag,w=N.prefix_er(C,rows,n,h,t,i,B)
    if not tag:return raw,0,w
    ef=convert(raw,w)
    assert check_ef(raw,ef)
    return raw,1,ef

def good(C,rows,n,h,t,i,B,out):
    if out is None or not source_ok(C,rows,n,h,t,i,B):return False
    raw,tag,w=out
    if raw!=N.S.raw_compile(C[:i],rows,n,h)[0]:return False
    if tag==0:return N.S.ctx['Q'].val(raw,w)
    return tag==1 and check_ef(raw,w)

def encode_source(C,rows,n,h,t,i,B):
    # All dimensions and table caps genuinely unary; mask length paid.
    w=[1]*n+[0]+[1]*h+[0]+[1]*B+[0]+N.encnat(len(C))
    for c in C:
        w+=N.encnat(len(c))
        for j,b in c:w+=N.encnat(j)+[b]
    w+=N.encnat(len(rows))
    for m,b in rows:w += [(m>>j)&1 for j in range(n+h)]+[b]
    todo=[t]
    while todo:
        u=todo.pop()
        if isinstance(u,int):w += [0]+N.encnat(u)
        else:w.append(1);todo.extend(reversed(u))
    return bytes(w+N.encnat(i)+[1])

def decode_source(w):
    D=N.Decode(w)
    def unary():
        k=0
        while D.bit():k+=1
        return k
    n,h,B=unary(),unary(),unary()
    C=D.counted(lambda:tuple(D.counted(lambda:(D.nat(),D.bit()))))
    rows=[]
    for _ in range(D.nat()):
        if D.N-D.i<n+h+1:raise ValueError('unpaid affine row')
        mask=sum(D.bit()<<j for j in range(n+h));rows.append((mask,D.bit()))
    # Iterative full binary tree parser with reduction of completed frames.
    frames=[];t=None
    while t is None:
        if D.bit():frames.append([])
        else:
            u=D.nat()
            while frames:
                frames[-1].append(u)
                if len(frames[-1])==1:break
                u=tuple(frames.pop())
            else:t=u
    i=D.nat()
    if not D.done():raise ValueError('trailing data')
    return C,rows,n,h,t,i,B

def source_word_ok(w):
    try:
        args=decode_source(w)
        sys.setrecursionlimit(max(sys.getrecursionlimit(),4*len(w)+1000))
        return source_ok(*args)
    except (ValueError,IndexError,TypeError,RecursionError,OverflowError):return False

def reindex(w,i):
    if type(i)!=int or i<0 or not source_word_ok(w):return b"\x01"
    C,rows,n,h,t,old,B=decode_source(w)
    if i>len(C):return b"\x01"
    return encode_source(C,rows,n,h,t,i,B)

def literal_prefix(w):
    if not source_word_ok(w):return b"\x01"
    C,rows,n,h,t,i,B=decode_source(w)
    return N.S.raw_compile(C[:i],rows,n,h)[0]

def pack_result(r):
    raw,tag,proof=r
    return bytes([tag])+bytes(N.encnat(len(raw)))+raw+bytes(N.encnat(len(proof)))+proof+b"\x01"

def unpack_result(w):
    D=N.Decode(w);tag=D.bit()
    raw=bytes(D.counted(D.bit));p=bytes(D.counted(D.bit))
    if not D.done():raise ValueError('trailing result')
    return raw,tag,p

def produce_word(w):
    if not source_word_ok(w):return b'\x01' # invalid result, fixed fallback
    return pack_result(signed(*decode_source(w)))

def good_word(w,r):
    if not source_word_ok(w):return False
    try:return good(*decode_source(w),unpack_result(r))
    except (ValueError,TypeError,IndexError):return False

def eval_pat(p,env):
    if isinstance(p,str):return env[p]
    op,*xs=p
    if op==0:return False
    if op==1:return True
    ys=[eval_pat(x,env) for x in xs]
    if op==3:return not ys[0]
    if op==4:return ys[0] or ys[1]
    if op==5:return ys[0] and ys[1]
    if op==6:return not ys[0] or ys[1]
    if op==7:return ys[0]==ys[1]
    raise AssertionError(op)

if __name__=='__main__':
    checks=0
    for j,(pre,post) in enumerate(RULES):
        vs=vars_rule(j)
        for vals in itertools.product((False,True),repeat=len(vs)):
            env=dict(zip(vs,vals));assert not all(eval_pat(p,env) for p in pre) or eval_pat(post,env);checks+=1
    print('Every fixed inference schema checked',len(RULES),'rules,',checks,'Boolean meta-assignments',flush=True)
    # Actual R2537 native prefix compiler -> explicit ordinary Frege schemata.
    C,rows,n,h=N.fixture(3)
    t=N.S.balanced(list(range(len(C))));B=16
    base=encode_source(C,rows,n,h,t,0,B)
    assert source_word_ok(base) and not source_word_ok(reindex(base,len(C)+1))
    for i in (0,3,5,6):
        src=reindex(base,i)
        assert source_word_ok(src) and not source_word_ok(src[:-1])
        outword=produce_word(src);assert good_word(src,outword)
        r=unpack_result(outword)
        assert r[0]==literal_prefix(src)
        assert good(C,rows,n,h,t,i,B,r)
        assert r[1]==int(i==6)
        print('signed actual prefix',i,'raw bits',len(r[0]),'tag',r[1],'proof/witness bits',len(r[2]),flush=True)
        if r[1]:
            out=Path(__file__).resolve().parent
            (out/'m3-full.raw.gz').write_bytes(gzip.compress(r[0],compresslevel=3,mtime=0))
            (out/'m3-full.ef.gz').write_bytes(gzip.compress(r[2],compresslevel=3,mtime=0))
            assert not check_ef(r[0],r[2][:-1])
            assert not check_ef(N.S.raw_compile(C[:i-1],rows,n,h)[0],r[2])
