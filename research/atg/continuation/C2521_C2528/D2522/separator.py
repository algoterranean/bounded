"""Exact linear-span interface counting, with literal historical raw Val.
The D2514 source functions are loaded without rerunning their top-level controls."""
from pathlib import Path
from itertools import product
import random,sys
old=Path(__file__).resolve().parents[2]/'C2513_C2520/D2514/affine_controls.py'
ctx={'__file__':str(old)}
exec(compile(old.read_text().split('rng=random.Random(2514)')[0],str(old),'exec'),ctx)
for name in ('rref','projection','solve','parametrize','flats','raw_compile','lift','dot','eval_cnf'):
    globals()[name]=ctx[name]

def basis(vs,d):
    R,_=rref([(v,0) for v in vs],d)
    return tuple(v for v,b in R)

def span_inter(A,B,d):
    # Left then right insertion. Keep the component from A in each residual.
    # Every dependency during right insertion gives an intersection generator.
    piv={};out=[]
    for side,vs in [(0,A),(1,B)]:
        for v in vs:
            m=v;l=v if side==0 else 0
            while m:
                p=m&-m
                if p not in piv:piv[p]=(m,l);break
                mm,ll=piv[p];m^=mm;l^=ll
            else:
                if l:out.append(l)
    return basis(out,d)

def evaluator(U,bits,d):
    R,piv=rref(list(zip(U,bits)),d)
    if R is None:return None
    return solve(R,piv,d)

def evaluate(U,z):return tuple(dot(v,z) for v in U)
def rules_count(rows,dim,d):
    R,_=rref(rows,d)
    return 0 if R is None else 1<<(dim-len(R))

def balanced(ids):
    if len(ids)==1:return ids[0]
    j=len(ids)//2;return balanced(ids[:j]),balanced(ids[j:])

class TooWide(Exception):pass
class Node:
    def __init__(self,t,S,d,outside,B):
        if isinstance(t,int):
            self.flat=S[t];self.children=None
            self.U=basis((v for v,b in self.flat),d)
        else:
            self.flat=None
            # Compute spans without computing tables to obtain actual outside.
            l,r=t
            Lu=tree_span(l,S,d);Ru=tree_span(r,S,d)
            self.U=basis(Lu+Ru,d)
        self.W=span_inter(self.U,outside,d)
        if len(self.W)>=B.bit_length() or 1<<len(self.W)>B:raise TooWide
        self.states=list(product((0,1),repeat=len(self.W)))
        self.count={s:0 for s in self.states};self.back={}
        if self.flat is not None:
            for s in self.states:
                eq=list(zip(self.W,s));base=rules_count(eq,len(self.U),d)
                self.count[s]=base-rules_count(eq+list(self.flat),len(self.U),d)
                assert self.count[s]>=0
                if self.count[s]:
                    # Construct one allowed functional by selecting a flat
                    # equation to violate; no exponential enumeration of U.
                    for v,b in self.flat:
                        z=evaluator(tuple(x for x,y in eq)+ (v,),tuple(y for x,y in eq)+(1-b,),d)
                        if z is not None:
                            self.back[s]=z;break
                    else:raise AssertionError('positive leaf without violated equation')
            return
        self.children=(Node(l,S,d,basis(outside+Ru,d),B),Node(r,S,d,basis(outside+Lu,d),B))
        L,R=self.children
        J=span_inter(L.U,R.U,d)
        C=basis(L.W+R.W,d)
        # W_parent subset W_left+W_right; J subset of each child W.
        assert len(basis(C+self.W,d))==len(C)
        assert len(basis(L.W+J,d))==len(L.W)
        assert len(basis(R.W+J,d))==len(R.W)
        for a in L.states:
            if not L.count[a]:continue
            for b in R.states:
                if not R.count[b]:continue
                z=evaluator(L.W+R.W,a+b,d)
                if z is None:continue
                s=evaluate(self.W,z)
                self.count[s]+=L.count[a]*R.count[b]
                self.back.setdefault(s,(a,b))
    def witness_eq(self,s,d):
        assert self.count[s]>0
        if self.children is None:return list(zip(self.U,evaluate(self.U,self.back[s])))
        a,b=self.back[s];L,R=self.children
        return L.witness_eq(a,d)+R.witness_eq(b,d)

def tree_span(t,S,d):
    if isinstance(t,int):return basis((v for v,b in S[t]),d)
    l,r=t;return basis(tree_span(l,S,d)+tree_span(r,S,d),d)

def leaves(t):
    if isinstance(t,int):return [t]
    return leaves(t[0])+leaves(t[1])

def count_select(S,d,t=None,B=256):
    if not S:return 1<<d,0
    t=balanced(list(range(len(S)))) if t is None else t
    assert sorted(leaves(t))==list(range(len(S)))
    root=Node(t,S,d,(),B)
    c=root.count[()]<<(d-len(root.U))
    if not c:return 0,None
    eq=root.witness_eq((),d)
    z=evaluator(tuple(v for v,b in eq),tuple(b for v,b in eq),d)
    assert z is not None
    assert all(any(dot(v,z)!=b for v,b in F) for F in S)
    return c,z

def width(t,S,d,outside=()):
    U=tree_span(t,S,d)
    w=len(span_inter(U,outside,d))
    if isinstance(t,int):return w
    l,r=t
    return max(w,width(l,S,d,basis(outside+tree_span(r,S,d),d)),width(r,S,d,basis(outside+tree_span(l,S,d),d)))

def check_negative(raw,C,rows,n,h,t,B):
    """A single paid unary B, explicit source and tree; reject overbudget."""
    if B<1 or raw_compile(C,rows,n,h)[0]!=raw:return False
    rr,piv=projection(rows,n,h)
    if rr is None:return True
    d,forms=parametrize(rr,piv,n);S=flats(C,forms,d)
    if not S:return False
    if sorted(leaves(t))!=list(range(len(S))):return False
    try:return count_select(S,d,t,B)[0]==0
    except TooWide:return False

if __name__=='__main__':
    rng=random.Random(2522);inter=counts=wits=raws=negative=0
    for _ in range(300):
        d=rng.randrange(1,8);A=basis([rng.randrange(1<<d) for _ in range(rng.randrange(8))],d);B=basis([rng.randrange(1<<d) for _ in range(rng.randrange(8))],d)
        W=span_inter(A,B,d)
        def enum(U):
            return {z for bits in product((0,1),repeat=len(U)) for z in [sum([]) if not U else __import__('functools').reduce(int.__xor__,(x for x,b in zip(U,bits) if b),0)]}
        assert enum(W)==enum(A)&enum(B);inter+=1
        C=[tuple((j,rng.getrandbits(1)) for j in rng.sample(range(d),rng.randrange(0,d+1))) for _ in range(rng.randrange(1,12))]
        rows=[];h=0
        rr,piv=projection(rows,d,h);dd,forms=parametrize(rr,piv,d);S=flats(C,forms,dd)
        cc,z=count_select(S,d)
        wanted=[x for x in range(1<<d) if eval_cnf(C,x)]
        assert cc==len(wanted) and ((z is None)==(not wanted));counts+=1
        if z is not None:lift(C,rows,d,h,rr,piv,z);wits+=1;raws+=1
        elif S:
            raw=raw_compile(C,rows,d,h)[0];t=balanced(list(range(len(S))))
            assert check_negative(raw,C,rows,d,h,t,256);negative+=1
            assert not check_negative(raw+b'\x00',C,rows,d,h,t,256)
    # Dense complete overlap graph of distinct nonempty codim-2 flats.
    # Shared common form c and private form x_i. No contained flats.
    # Avoiding all is 'c=1' OR 'c=0 and every x_i=1'; exact count 2^(d-1)+1.
    d=129;C=[((0,1),(i,1)) for i in range(1,d)]
    rr,piv=projection([],d,0);dd,forms=parametrize(rr,piv,d);S=flats(C,forms,d)
    t=balanced(list(range(len(S))));assert width(t,S,d)==1
    cc,z=count_select(S,d,t,2);assert cc==(1<<(d-1))+1
    _,raw,kbits=lift(C,[],d,0,rr,piv,z)
    assert not check_negative(raw,C,[],d,0,t,2)
    try:count_select(S,d,t,1)
    except TooWide:pass
    else:raise AssertionError('unpaid rank accepted')
    # Same highly dense overlap graph plus forcing c=0 and x_1=0,
    # both conflicting with one existing clause. Distinct unsatisfiable
    # structured CNF, exact sound raw receipt (canonical flat pruning may
    # remove redundant flats; still test on literal raw row).
    C2=C+[((0,0),),((1,0),)]
    S2=flats(C2,forms,d);t2=balanced(list(range(len(S2))))
    raw2=raw_compile(C2,[],d,0)[0]
    assert check_negative(raw2,C2,[],d,0,t2,4)
    print(f'PASS {inter} actual subspace-intersection controls, {counts} exhaustive small count comparisons, {raws} literal marked Val witnesses, {negative} actual raw negative checker receipts; dense K128 overlap with separator width 1, d={d}, raw bytes={len(raw)}, witness bits={kbits}; literal negative receipt and unpaid interface rejection.')
    # Higher-rank leaves and dense shared parity, not 2-CNF in the raw input.
    blocks=12;q=8;d=16+blocks*q;copies=1+blocks*q;n=copies+d
    cform=sum(1<<(copies+i) for i in range(16))
    rows=[((1<<0)|cform,0)]
    for j in range(blocks*q):
        rows.append(((1<<(1+j))|cform|(1<<(copies+16+j)),j&1))
    C=[tuple([(0,1)]+[(1+i*q+j,1) for j in range(q)]) for i in range(blocks)]
    rr,piv=projection(rows,n,0);dd,forms=parametrize(rr,piv,n);assert dd==d
    S=flats(C,forms,d);t=balanced(list(range(len(S))))
    assert len(S)==blocks and width(t,S,d)==1 and all(len(F)==q+1 for F in S)
    assert all(span_inter(tuple(v for v,b in S[i]),tuple(v for v,b in S[j]),d) for i in range(blocks) for j in range(i))
    c,z=count_select(S,d,t,2)
    assert c==(1<<(d-1))+(1<<15)*((1<<q)-1)**blocks
    _,raw,kbits=lift(C,rows,n,0,rr,piv,z)
    print(f'PASS dense shared parity affine raw source: {blocks} pairwise overlapping forbidden rank-{q+1} flats, separator width 1, {d} free bits, {len(raw)} literal raw bytes, {kbits} witness bits; exact integer factor count.')
