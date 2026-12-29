"""Exact raw first-query solver: SCC, non-growing resolution, affine hull,
intrinsic independent clause spans, paid lattice/bag chart completion."""
from pathlib import Path
import sys,itertools
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'C2089_C2096/Z2091'))
from lattice import norm,union,union_mass,bag_compile,recover,eqs,forest,mass

def clean(C):
    return sorted({tuple(sorted(set(c))) for c in C if not any(-x in c for x in c)})

def vars_of(C):return sorted({abs(x) for c in C for x in c})
def yes(C,a):return all(any(a[abs(x)]==int(x>0) for x in c) for c in C)

def scc(C):
    nodes=[s*v for v in vars_of(C) for s in (1,-1)]
    g={x:set() for x in nodes};r={x:set() for x in nodes}
    for c in C:
        if len(c)==2:
            x,y=c;g[-x].add(y);g[-y].add(x);r[y].add(-x);r[x].add(-y)
    seen=set();order=[]
    # iterative DFS postorder
    for v in nodes:
        if v in seen:continue
        st=[(v,False)]
        while st:
            x,done=st.pop()
            if done:order.append(x);continue
            if x in seen:continue
            seen.add(x);st.append((x,True))
            for y in sorted(g[x],reverse=True):
                if y not in seen:st.append((y,False))
    K={};groups=[]
    for v in reversed(order):
        if v in K:continue
        j=len(groups);group=[];st=[v];K[v]=j
        while st:
            x=st.pop();group.append(x)
            for y in sorted(r[x]):
                if y not in K:K[y]=j;st.append(y)
        groups.append(group)
    if any(K[x]==K[-x] for x in nodes):return None
    f={}
    for group in groups:
        rr=min((abs(x) for x in group))
        representative=rr if rr in group else -rr
        for x in group:f[x]=representative
    assert all(f[-x]==-f[x] for x in nodes)
    return f

def prep(C):
    C=clean(C);history=[];stats={'scc_merges':0,'dp_steps':0}
    while C and () not in C:
        f=scc(C)
        if f is None:return 'no',[],history,stats
        if any(f[v]!=v for v in vars_of(C)):
            old=vars_of(C);C=clean([tuple(f[x] for x in c) for c in C])
            history.append(('scc',old,f))
            stats['scc_merges']+=len(old)-len({abs(f[v]) for v in old})
            continue
        # Deterministic non-growing DP: a pure variable, or one occurrence
        # in each polarity. Resolvent count and total literal size never grow.
        chosen=None
        for v in vars_of(C):
            P=[c for c in C if v in c];N=[c for c in C if -v in c]
            if not P or not N or (len(P)==len(N)==1):
                chosen=v,P,N;break
        if chosen is None:break
        v,P,N=chosen
        remain=[c for c in C if v not in c and -v not in c]
        rs=[tuple(x for x in a if x!=v)+tuple(x for x in b if x!=-v) for a in P for b in N]
        before=sum(map(len,C));C=clean(remain+rs)
        assert sum(map(len,C))<=before
        history.append(('dp',v,P,N));stats['dp_steps']+=1
    return ('no' if () in C else 'open'),C,history,stats

def reverse_lift(history,a,n):
    a=dict(a)
    for op,*data in reversed(history):
        if op=='dp':
            v,P,N=data
            # v=1 precisely if some former positive clause has all other literals false.
            for c in P+N:
                for x in c:
                    if abs(x)!=v:a.setdefault(abs(x),0)
            a[v]=int(any(not any(a[abs(x)]==int(x>0) for x in c if x!=v) for c in P))
            assert yes(P+N,a)
        else:
            old,f=data
            b={}
            for v in old:
                z=f[v];b[v]=a.get(abs(z),0)^int(z<0)
            a.update(b)
    return tuple(a.get(v,0) for v in range(1,n+1))

def basis(xs):
    D={}
    for x in xs:
        while x:
            j=x.bit_length()-1
            if j not in D:D[j]=x;break
            x^=D[j]
    return tuple(D.values())

def nullspace(n,rows):
    R=norm(n,[(x,0) for x in rows]);assert R is not None
    piv={x.bit_length()-1:x for x,b in R}
    out=[]
    for j in range(n):
        if j in piv:continue
        v=1<<j
        for k,row in piv.items():
            if row>>j&1:v|=1<<k
        out.append(v)
    return out

def chart(n,E):
    R=norm(n,E)
    if R is None:return None
    piv={x.bit_length()-1:(x,b) for x,b in R}
    fs=[j for j in range(n) if j not in piv]
    ans=[(0,0)]*n
    for i,j in enumerate(fs):ans[j]=(1<<i,0)
    for k,(row,b) in piv.items():
        ans[k]=(sum(1<<i for i,j in enumerate(fs) if row>>j&1),b)
    return len(fs),ans

def hull_equations(C,vs,k0):
    idx={v:i for i,v in enumerate(vs)};groups={}
    for c in C:groups.setdefault(tuple(sorted({abs(x) for x in c})),[]).append(c)
    E=[]
    for I,cs in sorted(groups.items()):
        if len(I)>k0:continue
        good=[z for z in range(1<<len(I)) if all(any(((z>>I.index(abs(x)))&1)==int(x>0) for x in c) for c in cs)]
        if not good:return None
        H=basis(z^good[0] for z in good)
        for t in nullspace(len(I),H):
            E.append((sum(1<<idx[v] for i,v in enumerate(I) if t>>i&1),(t&good[0]).bit_count()%2))
    return E

def direct_components(C,forms):
    # Independent basis subset of actual clause rows, plus expressions.
    bb=basis(forms[abs(x)][0] for c in C for x in c)
    # echelon basis returned as actual reduced combinations, not necessarily
    # original rows: replace with greedy subset of original independent rows.
    actual=[];D={}
    for x in sorted({forms[abs(l)][0] for c in C for l in c}):
        y=x
        while y:
            k=y.bit_length()-1
            if k not in D:
                D[k]=(y,1<<len(actual))
                # elimination-coordinate coefficient includes already used rows
                z=x;t=0
                while z.bit_length()-1!=k:
                    q,u=D[z.bit_length()-1];z^=q;t^=u
                assert z==y
                D[k]=(y,t^(1<<len(actual)));actual.append(x);break
            y^=D[k][0]
    assert len(actual)==len(bb)
    def expr(x):
        t=0
        while x:
            y,u=D[x.bit_length()-1];x^=y;t^=u
        return t
    rows={v:(expr(x),b) for v,(x,b) in forms.items() if any(abs(l)==v for c in C for l in c)}
    P=list(range(len(actual)))
    def find(i):
        while P[i]!=i:i=P[i]
        return i
    def support(c):return sorted({j for l in c for j in range(len(actual)) if rows[abs(l)][0]>>j&1})
    for c in C:
        I=support(c)
        for j in I[1:]:P[find(j)]=find(I[0])
    comp={}
    for c in C:
        I=support(c)
        if not I:
            if not any(rows[abs(l)][1]==int(l>0) for l in c):return None,actual,rows
            continue
        k=find(I[0]);comp.setdefault(k,[]).append(c)
    out=[]
    for k,cs in comp.items():
        I=sorted(j for j in range(len(actual)) if find(j)==k)
        vs=vars_of(cs);idx={v:i+1 for i,v in enumerate(vs)}
        lc=[[idx[abs(l)] if l>0 else -idx[abs(l)] for l in c] for c in cs]
        chart2=[(sum(1<<k for k,i in enumerate(I) if rows[v][0]>>i&1),rows[v][1]) for v in vs]
        out.append((I,vs,lc,chart2))
    return out,actual,rows

def solve_component(q,cs,forms,cap):
    Q=[eqs(c,forms) for c in cs]
    U,peak=union(q,Q,cap)
    if U is not None:
        M=union_mass(q,U)
        assert 0<=M<=1<<q
        if M==1<<q:return 'no',None,'exact-union'
        w,_=recover(q,cs,forms,U)
        assert w is not None
        return 'yes',w,'exact-union'
    # Raw-observable deterministic bags: sort clauses by their affine forms,
    # use blocks of four without optimization claim.
    bags=[set(range(i,min(i+4,len(Q)))) for i in range(0,len(Q),4)]
    D,peak=bag_compile(q,Q,bags,[],cap)
    if D is not None:
        w,M=recover(q,cs,forms,D)
        if w is not None:return 'yes',w,'bag'
    # bounded full image enumeration (here q coordinates independent).
    if (1<<q)<=cap:
        for u in range(1<<q):
            w=tuple(((r&u).bit_count()%2)^b for r,b in forms)
            if all(any(w[abs(l)-1]==int(l>0) for l in c) for c in cs):return 'yes',w,'enumerate'
        return 'no',None,'enumerate'
    return 'unknown',None,'cap'

def solve(C,n,cap=128,k0=6):
    status,C0,H,st=prep(C)
    if status=='no':return 'no',None,st
    vs=vars_of(C0);E=hull_equations(C0,vs,k0)
    if E is None:return 'no',None,st
    ch=chart(len(vs),E)
    if ch is None:return 'no',None,st
    r,rows0=ch
    forms=dict(zip(vs,rows0))
    components,B,rows=direct_components(C0,forms)
    st.update({'residual_vars':len(vs),'affine_rank':r,'row_rank':len(B),'components':len(components or []),'max_component':max((len(x[0]) for x in components or []),default=0),'methods':[]})
    if components is None:return 'no',None,st
    # A component's actual candidate yields a consistent independent
    # basis functional by Gaussian equations; then global glue.
    glue=[];unknown=False
    for I,V,Ci,ci in components:
        z,w,tag=solve_component(len(I),Ci,ci,cap);st['methods'].append(tag)
        if z=='no':return 'no',None,st
        if z=='unknown':unknown=True;continue
        for v,b in zip(V,w):
            # This row only uses the component's basis coordinates; actual
            # global coefficient vector can be used directly for final glue.
            row,aff=forms[v];glue.append((row,b^aff))
    if unknown:return 'unknown',None,st
    ch2=chart(r,glue);assert ch2 is not None
    _,par=ch2;u=sum(b<<i for i,(row,b) in enumerate(par)) # free bits 0
    a={v:((mask&u).bit_count()%2)^b for v,(mask,b) in forms.items()}
    assert yes(C0,a)
    w=reverse_lift(H,a,n)
    assert yes(C,{i+1:b for i,b in enumerate(w)})
    return 'yes',w,st
