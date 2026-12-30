"""Actual ordered DAG checks on pinned raw CNFs and parity/preimage guards."""
from pathlib import Path
import importlib.util,sys,itertools,random,struct
from functools import lru_cache
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=random.Random(1948);sk=Ed25519PrivateKey.from_private_bytes(rng.randbytes(32));pk=sk.public_key()
def msg(F):return b'G1948'+struct.pack('>I',len(F))+bytes(F)
def val(F,x):return P.verify(F,P.mark(tuple(x)))
def bits(n,j):return tuple((j>>(n-1-i))&1 for i in range(n))
def satcl(cl,x):return any(x[i]==b for i,b in cl)
def less(F,w):
    C=list(P.parse(F));b=P.unmark(w);n=len(b);C.append(tuple((n+i,1) for i in range(n)))
    for i in range(n):
        s=n+i
        if not b[i]:C.append(((s,0),));continue
        C.append(((s,0),(i,0)))
        for j in range(i):C.append(((s,0),(j,b[j])))
    return P.encode(tuple(C))
def lift_less(F,w,z):
    x=P.unmark(z);y=P.unmark(w);i=next(i for i,(a,b) in enumerate(zip(x,y)) if a!=b)
    assert x[:i]==y[:i] and x[i]==0 and y[i]==1
    v=P.mark(x+tuple(int(j==i) for j in range(len(x))))
    assert P.verify(less(F,w),v);return v
class DAG:
    def __init__(self,m):self.m=m;self.nodes=[];self.memo={}
    def add(self,node):
        if node not in self.memo:self.memo[node]=len(self.nodes);self.nodes.append(node)
        return self.memo[node]
    def terminal(self,tag,k=-1):return self.add((tag,k))
    def node(self,j,lo,hi):return self.add(('v',j,lo,hi))
    def valid(self,root):
        if not 0<=root<len(self.nodes):return False
        for n in self.nodes:
            if n[0]=='v':
                _,j,l,h=n
                if not 0<=j<self.m or not all(0<=i<len(self.nodes) for i in (l,h)):return False
                for i in (l,h):
                    if self.nodes[i][0]=='v' and self.nodes[i][1]<=j:return False
            elif n[0] not in ('A','C','H'):return False
        return True
    def reach(self,root,targets,pins):
        @lru_cache(None)
        def rec(i):
            n=self.nodes[i]
            if n[0]!='v':return i in targets
            _,j,l,h=n
            if j in pins:return rec((l,h)[pins[j]])
            return rec(l) or rec(h)
        return rec(root)
    def eval(self,root,x):
        while self.nodes[root][0]=='v':
            _,j,l,h=self.nodes[root];root=(l,h)[x[j]]
        return root
    def minword(self,root):
        acc={i for i,n in enumerate(self.nodes) if n[0]=='A'}
        @lru_cache(None)
        def good(i):
            n=self.nodes[i]
            return i in acc if n[0]!='v' else good(n[2]) or good(n[3])
        if not good(root):return None
        out=[0]*self.m
        while self.nodes[root][0]=='v':
            _,j,l,h=self.nodes[root]
            if good(l):root=l
            else:assert good(h);out[j]=1;root=h
        assert root in acc;return tuple(out)

def false_pins(cl):
    p={}
    for j,b in cl:
        if j in p and p[j]!=1-b:return None
        p[j]=1-b
    return p

def certify(D,root,F,guards):
    if not D.valid(root):return False
    C=P.parse(F);acc={i for i,n in enumerate(D.nodes) if n[0]=='A'}
    for c in C:
        pins=false_pins(c)
        if pins is not None and D.reach(root,acc,pins):return False
    for i,n in enumerate(D.nodes):
        if n[0]=='C':
            if not 0<=n[1]<len(C):return False
            if any(D.reach(root,{i},{j:b}) for j,b in C[n[1]]):return False
        if n[0]=='H':
            if n[1] not in guards:return False
            for c in guards[n[1]]:
                pins=false_pins(c)
                if pins is not None and D.reach(root,{i},pins):return False
    return True

def parity_fixture(s,b,t):
    perm=list(range(2**b));rng.shuffle(perm);X=rng.randrange(2**b);Y=perm[X]
    C=P.encode(tuple(tuple((j,1-z) for j,z in enumerate(bits(b,a))) for a in range(2**b) if perm[a]!=Y))
    clauses=[];bad={}
    for i in range(s):
        ix=(2*i,2*i+1) if i==0 else (2*i-1,2*i,2*i+1)
        for row in itertools.product((0,1),repeat=len(ix)):
            x,y=row[-2:]; prev=row[0] if i else 0
            if y!=prev^x:
                bad[(i,prev,x,y)]=len(clauses);clauses.append(tuple((j,1-z) for j,z in zip(ix,row)))
    for clause in P.parse(C):clauses.append(((2*s-1,1),)+tuple((j+2*s,z) for j,z in clause))
    for j in range(t):clauses.append(((2*s+b+j,0),(2*s+b+j,1)))
    F=P.encode(tuple(clauses));m=2*s+b+t;assert P.width(P.parse(F))==m
    return F,C,X,perm,Y,bad

def construct(s,b,t,bad,C,X,exposed=False):
    D=DAG(2*s+b+t);A=D.terminal('A');H=D.terminal('H',0)
    if exposed:
        # Toy explicit wrong preimage guard label: Val(C,w) implies unique actual X.
        # These labels use independently audited unique toy preimages, not generic SAT.
        low=A
        for j,v in reversed(list(enumerate(bits(b,X)))):
            badleaf=D.terminal('H',j+1)
            low=D.node(2*s+j,low if v==0 else badleaf,low if v==1 else badleaf)
    else:low=H
    @lru_cache(None)
    def step(i,prev):
        if i==s:return A if prev else low
        children=[]
        for x in (0,1):
            good=prev^x;nxt=step(i+1,good);false=D.terminal('C',bad[(i,prev,x,1-good)])
            children.append(D.node(2*i+1,nxt if good==0 else false,nxt if good==1 else false))
        return D.node(2*i,*children)
    root=step(0,0);guards={0:[((2*s-1,0),)]}
    if exposed:
        for j,v in enumerate(bits(b,X)):guards[j+1]=[((2*s-1,0),),((2*s+j,1-v),)]
    return D,root,guards

fixtures=nodes=accepted=projections=exposed_conflicts=signatures=invalid=0
for s,b,t in [(2,2,1),(3,2,2),(4,3,1),(5,3,2),(30,4,4)]:
    F,C,X,perm,Y,bad=parity_fixture(s,b,t)
    D,r,g=construct(s,b,t,bad,C,X);assert certify(D,r,F,g);w=D.minword(r);assert w and val(F,w)
    E,rr,gg=construct(s,b,t,bad,C,X,True);assert certify(E,rr,F,gg);z=E.minword(rr);assert z and val(F,z) and z<w
    L=less(F,P.mark(w));sig=sk.sign(msg(L));pk.verify(sig,msg(L));signatures+=1
    earlier=lift_less(F,P.mark(w),P.mark(z));assert P.verify(L,earlier);exposed_conflicts+=1
    assert val(C,z[2*s:2*s+b]);projections+=1
    if s<=5:
        for sel in itertools.product((0,1),repeat=s):
            trace=[];p=0
            for x in sel:p^=x;trace.extend([x,p])
            for tail in itertools.product((0,1),repeat=b+t):
                raw=tuple(trace)+tail;leaf=D.nodes[D.eval(r,raw)]
                if leaf[0]=='A':assert val(F,raw);accepted+=1
                elif val(F,raw):assert leaf==('H',0) and val(C,raw[2*s:2*s+b]);projections+=1
        assert all(not val(F,raw) or E.nodes[E.eval(rr,raw)][0]=='A' for raw in [z,w])
    # Deliberately fake unrestricted accepting leaf and incorrect hidden guard.
    wrong=D.terminal('A');assert not certify(D,wrong,F,g);invalid+=1
    wrong_clause=D.terminal('C',0);assert not certify(D,wrong_clause,F,g);invalid+=1
    badg={0:[((2*s-1,1),)]};assert not certify(D,r,F,badg);invalid+=1
    fixtures+=1;nodes+=len(D.nodes)+len(E.nodes)
# Independent arbitrary small formulas: exact full decision tree with shared suffixes,
# path proof checks verify raw clauses and lex result against brute oracle.
raw_cases=raw_words=0
for _ in range(70):
    m=5;C=[]
    for j in range(rng.randrange(1,6)):
        vs=rng.sample(range(m),rng.randrange(1,4));C.append(tuple((i,rng.randrange(2)) for i in vs))
    C.append(((m-1,0),(m-1,1)));F=P.encode(tuple(C));D=DAG(m);A=D.terminal('A')
    def build(p):
        if len(p)==m:
            for j,c in enumerate(C):
                if not satcl(c,p):return D.terminal('C',j)
            return A
        return D.node(len(p),build(p+(0,)),build(p+(1,)))
    r=build(());assert certify(D,r,F,{})
    sat=[x for x in itertools.product((0,1),repeat=m) if val(F,x)];got=D.minword(r)
    assert got==(min(sat) if sat else None);raw_cases+=1;raw_words+=len(sat)
print(f'{fixtures} guarded parity/preimage actual DAG families, {nodes} combined hidden/exposed nodes, {accepted} actual dense ACCEPT words in small fibers, {projections} genuine hidden preimage projections, {exposed_conflicts} exposed earlier Less witnesses and {signatures} real comparator signatures, {invalid} rejected invalid DAG claims')
print(f'{raw_cases} arbitrary raw clause-certificate decision DAGs, {raw_words} brute-oracle true words, exact lex-min matches in every case')
print('Toy permutation public table and finite graphs; actual raw path/certificate logic, not OWF or full model/native compiler.')
