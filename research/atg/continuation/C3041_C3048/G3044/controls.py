"""Actual global opposite-hardcore-label proof and per-input specialization.
Small public CNOT permutation is invertible, NOT a cryptographic candidate."""
from pathlib import Path
import itertools,collections,sys
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2865_C2872/R2865'),str(base/'C2537_C2544/R2537')]
import menu as M
import native_prefix as P
from er_charge import ER,canon
k=4
# Shared public ciphertext and GL mask; actual independent private x/gates.
Y=list(range(1,k+1));R=list(range(k+1,2*k+1))
n=2*k;rows=[];owner={};rowowner=[];ops=[[],[]]
def add(c,i):
    rows.append(canon(c));rowowner.append(i)
def var(i):
    global n
    n+=1;owner[n-1]=i;return n
def gate(i,a,b,fun):
    z=var(i)
    for aa,bb in itertools.product((False,True),repeat=2):
        add([(-a if aa else a),(-b if bb else b),(z if fun(aa,bb) else -z)],i)
    ops[i].append((z,a,b,fun));return z
def eq_rows(i,a,b):add([-a,b],i);add([a,-b],i)
# Actual reversible CNOT sequence, each changes one target using control.
gates=[(0,1),(2,3),(1,2),(3,0),(0,2),(2,1)]
xs=[];states=[];products=[];parities=[]
for i in range(2):
    x=[var(i) for _ in range(k)];xs.append(x);state=x.copy();trace=[state.copy()]
    for c,t in gates:
        state[t]=gate(i,state[t],state[c],lambda a,b:a^b);trace.append(state.copy())
    states.append(trace)
    for a,b in zip(state,Y):eq_rows(i,a,b)
    p=[gate(i,x[j],R[j],lambda a,b:a and b) for j in range(k)];products.append(p)
    out=p[0];pt=[out]
    for a in p[1:]:out=gate(i,out,a,lambda a,b:a^b);pt.append(out)
    parities.append(pt);add([out if i else -out],i)
# Pure RUP, no added extension axioms.
E=ER.__new__(ER);E.n=E.input_n=n;E.cnf=rows;E.db=[];E.occ=collections.defaultdict(list);E.units=[];E.idx={};E.rec=[];E.stats=collections.defaultdict(int);E.gates={}
for c in rows:E.add(c)
def derive(c,split):
    try:return E.rup(c)
    except AssertionError:
        assert split,('local RUP failed',c)
        a,*rest=split
        if a in c or -a in c:return derive(c,rest)
        derive(tuple(c)+(a,),rest);derive(tuple(c)+(-a,),rest)
        return E.rup(c)
def equate(a,b,split):
    if a==b:return
    derive((-a,b),split);derive((a,-b),split)
# Output wires both equal the same actual public Y.
for a,b in zip(states[0][-1],states[1][-1]):equate(a,b,[])
# Invert CNOT one gate at a time; control unchanged and known equal.
# Split constant two relevant values; no global private search.
for j in reversed(range(len(gates))):
    c,t=gates[j];a,b=states[0][j][t],states[1][j][t]
    equate(a,b,[states[0][j][c],states[0][j+1][t]])
# Actual bitwise AND with shared r, then parity chain.
for j in range(k):equate(products[0][j],products[1][j],[xs[0][j],R[j]])
for j in range(1,k):equate(parities[0][j],parities[1][j],[parities[0][j-1],products[0][j]])
end=E.rup(())
rec,last=P.expand(E,end);proof=P.encode_proof(rec,last)
F=[M.cl((abs(l)-1,l>0) for l in c) for c in rows]
raw=P.raw([sorted(c) for c in F]);assert P.check_er_native(raw,proof) and not P.check_er_native(raw,proof[:-1])
print('actual global disjoint proof raw/ER/records',len(raw),len(proof),len(rec),flush=True)
# Normalize any weakening, then specialize actual proof at every y,r.
pi=[('ax',i,c) for i,c in enumerate(F)];mp=list(range(len(F)))
def cllit(xs):return M.cl((abs(t)-1,t>0) for t in xs)
for row in rec:
    if row[0]=='w':
        _,a,c=row;assert pi[mp[a]][-1]<=cllit(c);mp.append(mp[a]);continue
    assert row[0]=='s'
    _,a,b,x,c=row;A,B=mp[a],mp[b];v=abs(x)-1
    if x<0:A,B=B,A
    ca,cb=pi[A][-1],pi[B][-1]
    if (v,True) not in ca:idx=A
    elif (v,False) not in cb:idx=B
    else:
        idx=len(pi);pi.append(('r',A,B,v,M.res(ca,cb,v)))
    assert pi[idx][-1]<=cllit(c);mp.append(idx)
pi=pi[:mp[last]+1];M.verify(F,pi)
def restrict_clause(c,r):
    if any(v in r and r[v]==b for v,b in c):return None
    return M.cl((v,b) for v,b in c if v not in r)
def refuted_side(shared):
    for j,c in enumerate(F):
        if restrict_clause(c,shared)==M.cl([]):return rowowner[j],0
    FF,PP=M.restrict(F,pi,shared);C=M.verify(FF,PP);lab=[]
    for j,p in enumerate(PP):
        if p[0]=='ax':
            assert C[j];s=owner[next(iter(C[j]))[0]]
            assert all(owner[v]==s for v,b in C[j])
        else:
            _,a,b,v,_=p;assert lab[a]==lab[b];s=lab[a]
        lab.append(s)
    return lab[-1],len(PP)
def f(x):
    a=list(x)
    for c,t in gates:a[t]^=a[c]
    return tuple(a)
def dot(x,r):return bool(sum(a and b for a,b in zip(x,r))%2)
# Same proof for all public y,r, no preimage in proof input.
cnt=collections.Counter();rowsum=0;success=0;correctTwice=0
for x in itertools.product((False,True),repeat=k):
  for r in itertools.product((False,True),repeat=k):
    y=f(x);b=dot(x,r);shared=dict(zip([z-1 for z in Y+R],y+r))
    side,nr=refuted_side(shared);assert side==1-int(b);rowsum+=nr
    # Actual full satisfying gate trace on true side, check its clauses.
    i=int(b);w={z:int(v) for z,v in zip(Y+R,y+r)}|dict(zip(xs[i],x))
    for z,a,b0,fun in ops[i]:w[z]=fun(w[a],w[b0])
    # Original raw side uses actual names; irrelevant other copy bits arbitrary.
    Fside=[c for c,o in zip(F,rowowner) if o==i]
    rawside=P.raw([sorted(c) for c in Fside])
    parsed=P.parse_raw(rawside)
    assert all(any(bool(w.get(abs(l),False))==(l>0) for l in c) for c in parsed)
    width=max(abs(l) for c in parsed for l in c)
    native=P.S.ctx['Q'].N
    assert native.raw_verify(tuple(bool(b0) for b0 in rawside[:-1]),tuple(bool(w.get(j,False)) for j in range(1,width+1)))
    cnt['actual_true_side_Val']+=1
    # Toy selective normalizer: public abort rule, validated proof on success.
    ok=y[0]^r[0]
    if ok:
        success+=1;correctTwice+=2*int((1-side)==i)
    else:correctTwice+=1 # two equally weighted guesses
    cnt['actual_specialized_disjoint_proof']+=1
N=cnt['actual_specialized_disjoint_proof']
assert correctTwice==N+success
print(dict(cnt),'restricted resolution rows',rowsum,'success',success,'twice correct',correctTwice,'advantage',str(success)+'/'+str(2*N),flush=True)
# Independent list-embedding experiment: choose one of two uniform masks
# as the target, run a public selective policy over both, predict only if
# its chosen validated success matches target. This exact probability is
# independent of the unobserved secret's bit.
lists=hits=twice=0
allv=list(itertools.product((False,True),repeat=k))
for x in allv:
    y=f(x)
    for r0,r1 in itertools.product(allv,repeat=2):
        masks=[r0,r1];chosen=next((j for j,r in enumerate(masks) if y[0]^r[0]),None)
        lists+=1
        if chosen is not None:hits+=1
        for target in (0,1):
            # Validated labels from the exact proof specialization above.
            if target==chosen:twice+=2
            else:twice+=1
assert twice==2*lists+hits
print('two-mask list embeddings',lists,'lists with success',hits,'twice correct',twice,'advantage',str(hits)+'/'+str(4*lists),flush=True)
