"""Checked bag-local PC refutations on actual projected nonlinear graphs."""
from pathlib import Path
from itertools import product
import random
C=Path(__file__).resolve().parents[2]
p=C/'C2225_C2232/G2228/check.py';env={'__file__':str(p)}
exec(p.read_text().split('for n in (2,3,4,8,16,32,48):')[0],env)
edge,data,selector,identity,encode,val,N,yes,packet,rawlabels,Proof,V,ONE,ZERO,mul,ev,table_anf=(
 env[k] for k in ('edge','data','selector','identity','encode','val','N','yes','packet','rawlabels','Proof','V','ONE','ZERO','mul','ev','table_anf'))
def maskof(xs):return sum(1<<x for x in xs)
def support(P):
    u=0
    for x in P:u|=x
    return {i for i in range(u.bit_length()) if u>>i&1}
def assignments(B):
    B=sorted(B)
    return [sum(a<<i for i,a in zip(B,b)) for b in product((0,1),repeat=len(B))]
def chi(B,a):
    P=ONE
    for x in B:P=mul(P,V(x) if a>>x&1 else ONE^V(x))
    return P
def check_decomp(eq,bags,parents,places):
    assert len(bags)==len(parents) and parents[0] is None
    children=[[] for _ in bags]
    for j,p in enumerate(parents):
        if j:assert 0<=p<j;children[p].append(j)
    assert len(places)==len(eq)
    for p,E in zip(places,eq):assert support(E)<=bags[p]
    # Occurrences of each coordinate form a connected subtree.
    for v in set.union(*bags):
        occ={i for i,B in enumerate(bags) if v in B}
        todo=[next(iter(occ))];seen=set(todo)
        while todo:
            i=todo.pop()
            for j in children[i]+([] if parents[i] is None else [parents[i]]):
                if j in occ and j not in seen:seen.add(j);todo.append(j)
        assert seen==occ
    return children

def derive(eq,bags,parents,places):
    children=check_decomp(eq,bags,parents,places)
    w=max(map(len,bags));n=max(set.union(*bags))+1
    local=[[] for _ in bags]
    for i,j in enumerate(places):local[j].append(i)
    P=Proof(n,eq,w);refs={}
    def initial(i):
        if i not in refs:refs[i]=P.add(('input',i))
        return refs[i]
    def extend(z,B,a):
        for v in sorted(B):
            old=z
            z=P.add(('mul',(old,v)))
            if not a>>v&1:z=P.add(('xor',(old,z)))
        return z
    excluded={}
    for i in reversed(range(len(bags))):
        B=bags[i];S=set() if parents[i] is None else B&bags[parents[i]]
        sep_mask=maskof(S);groups={s:[] for s in assignments(S)}
        for a in assignments(B):
            bad=next((g for g in local[i] if ev(eq[g],a)),None)
            if bad is not None:
                z=extend(initial(bad),B,a)
            else:
                child=next((j for j in children[i] if a&maskof(B&bags[j]) in excluded[j]),None)
                if child is None:continue
                cross=B&bags[child];z=extend(excluded[child][a&maskof(cross)],B-cross,a)
            assert P.rows[z]==chi(B,a)
            groups[a&sep_mask].append(z)
        excluded[i]={}
        for a,zs in groups.items():
            if len(zs)==1<<(len(B)-len(S)):
                z=P.add(('xor',tuple(zs)))
                assert P.rows[z]==chi(S,a)
                excluded[i][a]=z
    if 0 in excluded[0]:
        assert P.check()
        return P,w
    return None,w

def family(k,b):
    q=b*((1<<k)-1);h=2*k*b;m=1+h+q
    E=[edge(0,1,m)];fs=[];idxs=[]
    for block in range(b):
        for mask in range(1,1<<k):
            idx=1+h+len(fs);idxs.append(idx)
            I=[k*block+j for j in range(k) if mask>>j&1]
            A=list(identity(m)[0]);A[0]^=1<<idx;B=(1,)+(0,)*(m-1)
            L=[1<<(1+2*i+j) for i in I for j in (0,1)]
            tab=tuple(sum(((a>>(2*j))&1)*((a>>(2*j+1))&1) for j in range(len(I)))%2 for a in range(1<<len(L)))
            E.append(edge(1,0,m,A,B=B,L=L,table=tab))
            fs.append(frozenset((1<<(2*i))|(1<<(2*i+1)) for i in I))
    return m,E,h,fs,idxs

def gauge_family(k,b):
    m,E,h,fs,idxs=family(k,b);q=len(fs)
    D,P,eq,ctrl=data(m,2,E)
    assert {a for a,z in eq if a or z}=={(1<<idxs[i])|(1<<(m+i)) for i in range(q)}
    assert all(not z for a,z in eq)
    assert len(selector(eq,ctrl))==h
    # Verify actual ANF from actual table and actual gauge masks.
    actual=[]
    for i,(L,c,o,k0,table) in enumerate(ctrl[1:]):
        assert c==0 and k0==1 and o==m+i
        assert all(a and not a&(a-1) and 1<=a.bit_length()-1<=h for a in L)
        P=frozenset()
        for mask in table_anf(table,len(L),0):
            x=0
            for t,a in enumerate(L):
                if mask>>t&1:x|=a>>1
            P^=frozenset((x,))
        actual.append(P)
    assert actual==fs
    return m,E,h,actual,idxs

def transition(old,new,bit):
    W=len(old);scope=[bit]+list(old)+list(new)
    vals=[]
    for t in range(1<<len(scope)):
        s=t&1;o=(t>>1)&((1<<W)-1);z=t>>(W+1)
        vals.append(int(z!=(o+s)%(1<<W)))
    P=frozenset()
    for t in table_anf(vals,len(scope),0):
        P^=frozenset((sum(1<<v for i,v in enumerate(scope) if t>>i&1),))
    return P

def bags_family(k,b,d,build=True):
    m,E,h,fs,idxs=gauge_family(k,b);q=len(fs);W=q.bit_length()
    eq=[];bags=[];places=[]
    for i,F in enumerate(fs):
        old=list(range(h+q+i*W,h+q+(i+1)*W))
        new=list(range(h+q+(i+1)*W,h+q+(i+2)*W))
        controls=set(range(2*k*(i//((1<<k)-1)),2*k*(i//((1<<k)-1)+1)))
        bags.append(controls|{h+i}|set(old+new))
        if build:
            eq.extend((F^V(h+i),transition(old,new,h+i)));places.extend((i,i))
    if build:
        for j in range(W):
            eq.append(V(h+q+j));places.append(0)
            eq.append(V(h+q+q*W+j)^(ONE if d>>j&1 else ZERO));places.append(q-1)
        check_decomp(eq,bags,[None]+list(range(q-1)),places)
    else:
        # All factor scopes are explicitly checked without constructing
        # exponentially many full proof rows or large transition tables.
        for i,F in enumerate(fs):
            assert support(F)|{h+i}<=bags[i]
            assert len(bags[i])==2*k+1+2*W
        for v in set.union(*bags):
            loc=[i for i,B in enumerate(bags) if v in B]
            assert loc==list(range(loc[0],loc[-1]+1))
    return eq,bags,[None]+list(range(q-1)),places,(m,E,h,fs,idxs)
for k,b in ((2,1),(3,2),(4,4),(5,8)):
    d=1<<(k-2);eq,bags,parents,places,dat=bags_family(k,b,d,False)
    m,E,h,fs,idxs=dat;q=len(fs)
    print('actual projected simplex graph k,b,q,h,width',k,b,q,h,max(map(len,bags)), 'target',d)
# Full bounded bag PC DAG on real projected k=2, b=1 graph with exact
# counter transition polynomial (deterministic carry projection).
for d in (1,2):
    eq,bags,parents,places,dat=bags_family(2,1,d)
    P,w=derive(eq,bags,parents,places)
    assert (P is not None)==(d==1)
    print('exact status bag-PC target',d,'width',w,'proof nodes',0 if P is None else len(P.ops))
# Independent random small chain CSPs: all constraints are actual literal
# Boolean polynomials on path bags; compare exact DP to brute force truth.
rng=random.Random(2233);cases=neg=0
for _ in range(45):
    n=5;bags=[{i,i+1} for i in range(n-1)];parents=[None,0,1,2]
    eq=[];places=[]
    for j,B in enumerate(bags):
        xs=sorted(B);table=[rng.randrange(2) for _ in range(4)]
        p=frozenset(sum(1<<x for i,x in enumerate(xs) if z>>i&1) for z in table_anf(table,2,0))
        eq.append(p);places.append(j)
    P,w=derive(eq,bags,parents,places)
    truth=any(all(not ev(p,x) for p in eq) for x in range(1<<n))
    assert (P is None)==truth
    cases+=1;neg+=P is not None
print('random bag-PC exact cases',cases,'negative',neg)

def raw_count(m,E,idxs,d):
    c=encode(m,2,E)
    W=len(idxs).bit_length();z=c.gate((),lambda:0);reg=[z]*W
    for f in idxs:
        carry=f;out=[]
        for a in reg:
            out.append(c.gate((a,carry),lambda x,y:x^y))
            carry=c.gate((a,carry),lambda x,y:x&y)
        reg=out
    c.C.extend(((a,d>>j&1),) for j,a in enumerate(reg))
    return c
E0,ep=yes();rawtests=positive=0;maxraw=0
for k in (2,3):
    m,E,h,fs,idxs=gauge_family(k,1)
    for d in (1<<(k-2),1<<(k-1)):
        c=raw_count(m,E,idxs,d);F=c.raw();maxraw=max(maxraw,len(F));got=False
        # Genuine controlled root tuples (sampled, not full vertex cube).
        for a in range(1<<h):
            x=a<<1;x+=sum(ev(f,a)<<s for f,s in zip(fs,idxs))
            assert val(E,[x,x])
            for y in (x,x^(1<<idxs[0])):
                z=c.assignment(rawlabels(m,(y,y)))
                truth=val(E,[y,y]) and sum(y>>i&1 for i in idxs)==d
                assert N.raw_verify(F,z)==truth;rawtests+=1
                if truth and not got:packet(E0,ep,F,z);positive+=1;got=True
        assert got==(d==1<<(k-1))
print('actual historical raw status-level checks',rawtests,'positive complete Q',positive,'max raw bits',maxraw)
