"""Actual shared-affine literal prefix producer; marked native ER words.
No file I/O or JSON in the producer/checker API.
"""
from pathlib import Path
import sys,itertools
HERE=Path(__file__).resolve().parent;BASE=HERE.parents[1]
sys.path.insert(0,str(BASE/'C2529_C2536/R2529'))
sys.path.insert(0,str(BASE/'C2529_C2536/D2530'))
from affine_er import *
import signed_prefix as SP
from functools import reduce

# Natural codes: unary bit-length k followed by 0 and exactly k binary bits
# (little endian), minimal representation. Zero is just 0. Signed literal
# = positive variable number followed by sign bit. Stream terminator = marker.
def encnat(x):
    assert type(x)==int and x>=0
    n=x.bit_length();return [1]*n+[0]+[(x>>j)&1 for j in range(n)]
def enclit(l):
    assert type(l)==int and l!=0
    return encnat(abs(l))+[int(l>0)]
def encclause(c):
    return encnat(len(c))+[b for l in c for b in enclit(l)]
class Decode:
    def __init__(self,word):
        if not word or word[-1]!=1 or not all(type(x)==int and x in (0,1) for x in word):raise ValueError('mark')
        self.w=word;self.i=0;self.N=len(word)-1
    def bit(self):
        if self.i>=self.N:raise ValueError('eof')
        x=self.w[self.i];self.i+=1;return x
    def nat(self):
        k=0
        while self.bit():k+=1
        x=0
        for j in range(k):x|=self.bit()<<j
        if x.bit_length()!=k:raise ValueError('nat minimality')
        return x
    def lit(self):
        x=self.nat()
        if not x:raise ValueError('zero literal')
        return x if self.bit() else -x
    def counted(self,reader):
        n=self.nat()
        if n>self.N-self.i:raise ValueError('unpaid count')
        return [reader() for _ in range(n)]
    def clause(self):
        c=self.counted(self.lit)
        if len(set(c))!=len(c):raise ValueError('duplicate input literal')
        return frozenset(c)
    def done(self):return self.i==self.N

# RUP-to-explicit expansion; actual unit sequence rechecked on every record.
# E input clauses already canonical, and all additions preserve literal syntax.
def expand(E,terminal):
    db=list(map(frozenset,E.cnf));ex=db.copy();mp=list(range(len(db)));out=[]
    def add(c,r):
        out.append(r);ex.append(c);return len(ex)-1
    for rec in E.rec:
        tag=rec[0]
        if tag=='e':
            _,z,a,b=rec;out.append(rec)
            for c in ((-z,a),(-z,b),(z,-a,-b)):
                c=frozenset(c);db.append(c);ex.append(c);mp.append(len(ex)-1)
        elif tag=='t':
            c=frozenset(rec[1]);assert any(-x in c for x in c)
            db.append(c);mp.append(add(c,['t',list(c)]))
        else:
            assert tag=='r'
            c=frozenset(rec[1]);hints=rec[2];assert hints
            env={abs(x):x<0 for x in c};forced=[]
            def status(x):return None if abs(x) not in env else env[abs(x)]==(x>0)
            for j,h in enumerate(hints):
                D=db[h];assert not any(status(x) is True for x in D)
                un=[x for x in D if status(x) is None]
                if j==len(hints)-1:assert not un;ci=mp[h];cur=ex[ci]
                else:
                    assert len(un)==1;v=un[0];env[abs(v)]=v>0;forced.append((v,mp[h]))
            for v,r in reversed(forced):
                if -v in cur:
                    assert v in ex[r]
                    cur=(cur-{-v})|(ex[r]-{v});ci=add(cur,['s',ci,r,-v,sorted(cur)])
            assert cur<=c
            if cur!=c:ci=add(c,['w',ci,sorted(c)])
            db.append(c);mp.append(ci)
    assert db[terminal]==frozenset()
    return out,mp[terminal]

def encode_proof(proof,terminal):
    w=encnat(len(proof))
    for r in proof:
        tag=r[0];w+=encnat({'e':0,'t':1,'s':2,'w':3}[tag])
        if tag=='e':w+=encnat(r[1])+enclit(r[2])+enclit(r[3])
        elif tag=='t':w+=encclause(sorted(r[1]))
        elif tag=='s':w+=encnat(r[1])+encnat(r[2])+enclit(r[3])+encclause(sorted(r[4]))
        else:w+=encnat(r[1])+encclause(sorted(r[2]))
    return bytes(w+encnat(terminal)+[1])

# Independent exact literal historical raw parser.
def parse_raw(raw_word):
    if not raw_word or raw_word[-1]!=1 or any(x not in (0,1) for x in raw_word):raise ValueError('raw marked')
    w=raw_word[:-1]
    if len(w)%3:raise ValueError('token')
    ts=[4*w[i]+2*w[i+1]+w[i+2] for i in range(0,len(w),3)];i=0;F=[]
    while i<len(ts):
        if ts[i]!=0:raise ValueError('clause')
        i+=1;c=[]
        while i<len(ts) and ts[i]!=1:
            if ts[i] not in (2,3):raise ValueError('sign')
            s=1 if ts[i]==2 else -1;i+=1;j=i
            while i<len(ts) and ts[i]==4:i+=1
            if i==j or i>=len(ts) or ts[i]!=5:raise ValueError('name')
            c.append(s*(i-j));i+=1
        if i>=len(ts):raise ValueError('close')
        i+=1;F.append(frozenset(c))
    return F

def check_er_native(raw_word,proof_word):
    try:
        F=parse_raw(raw_word);D=Decode(proof_word);n=max((abs(x) for c in F for x in c),default=0)
        def at(i):
            if i>=len(F):raise ValueError('future reference')
            return F[i]
        count=D.nat()
        if count>D.N-D.i:raise ValueError('record count')
        for _ in range(count):
            t=D.nat()
            if t==0:
                z=D.nat();a=D.lit();b=D.lit()
                if z!=n+1 or max(abs(a),abs(b))>n:raise ValueError('extension freshness')
                F.extend([frozenset((-z,a)),frozenset((-z,b)),frozenset((z,-a,-b))]);n=z
                continue
            if t==1:
                C=D.clause()
                if not any(-x in C for x in C):raise ValueError('tautology')
            elif t==2:
                A=at(D.nat());B=at(D.nat());p=D.lit();C=D.clause()
                if p not in A or -p not in B or (A-{p})|(B-{-p})!=C:raise ValueError('resolution')
            elif t==3:
                A=at(D.nat());C=D.clause()
                if not A<=C:raise ValueError('weakening')
            else:raise ValueError('tag')
            if any(abs(x)>n for x in C):raise ValueError('literal range')
            F.append(C)
        t=D.nat()
        return not at(t) and D.done()
    except (ValueError,IndexError,TypeError):return False

# This table variant uses exact clause OCCURRENCES, independent of later flats.
# Handle zero-original-variable edge by a separate trivial empty proof.
def prefix_er(C,rows,n,h,t,i,B):
    assert type(i)==int and 0<=i<=len(C) and type(B)==int and B>=1
    assert sorted(S.leaves(t))==list(range(len(C)))
    rr,piv=S.projection(rows,n,h)
    assert rr is not None
    d,forms=S.parametrize(rr,piv,n);free=[j for j in range(n) if j not in piv]
    F,groups=formulas(C[:i],rows,n,h);raw_word=raw(F)
    flat=SP.flats_literal(C,forms);tr=SP.prune(t,i)
    w=S.width(t,flat,d)
    if w>=B.bit_length() or (1<<w)>B:raise S.TooWide
    if tr is None:
        full,actual,k=S.lift(C[:i],rows,n,h,rr,piv,0)
        assert raw_word==actual
        witness=bytes(S.ctx['Q'].mark(tuple((full>>j)&1 for j in range(k))))
        return raw_word,0,witness
    node=S.Node(tr,flat,d,(),B)
    if node.count[()]:
        eq=node.witness_eq((),d);z=S.evaluator(tuple(v for v,b in eq),tuple(b for v,b in eq),d)
        full,actual,k=S.lift(C[:i],rows,n,h,rr,piv,z);assert raw_word==actual
        witness=bytes(S.ctx['Q'].mark(tuple((full>>j)&1 for j in range(k))))
        return raw_word,0,witness
    if width(F)==0:
        j=F.index(());proof_word=encode_proof([],j)
        assert check_er_native(raw_word,proof_word)
        return raw_word,1,proof_word
    # Associate actual leaves by indexed occurrence, not equal flat key.
    def attach(N,tt):
        if isinstance(tt,int):N.clause=C[tt]
        else:
            for u,v in zip(N.children,tt):attach(u,v)
    attach(node,tr)
    E=ER(signed(F),width(F));P=OccurrenceProof(E)
    P.source(groups);lift=P.map_core(rows,n,forms,free)
    terminal=P.table(node,lift,None,forms)
    proof,idx=expand(E,terminal);proof_word=encode_proof(proof,idx)
    assert check_er_native(raw_word,proof_word)
    return raw_word,1,proof_word

class OccurrenceProof(Proof):
    # Duplicate flats have identical false equations, but preserve each
    # occurrence identity in source tracking via per-leaf annotation.
    def table(self,root,lift,clause_of,forms):
        # The older engine accepts a map from flat tuple to an actual clause;
        # any equal flat is enough for semantic proof. Here build the map
        # ONLY from surviving indexed leaves in this actual prefix.
        D={}
        def scan(N):
            if N.children:
                for child in N.children:scan(child)
            else:D[N.flat]=N.clause
        scan(root)
        return super().table(root,lift,D,forms)
