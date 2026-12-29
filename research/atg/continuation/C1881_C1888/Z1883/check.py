"""Exact marked-CNF Less and lex-aware affine quotient composition.
Diagnostic leaf records are checked exhaustively only at tiny atom width.
No claim of a general feasible UNSAT/checker compiler.
"""
from pathlib import Path
import importlib.util,sys,itertools,random
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('raw1883',p)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1883)
S=dict(fixtures=0,rawbits=0,quotient_classes=0,affine_lex_checks=0,atom_keys=0,
       actual_min=0,actual_neg=0,dp_nodes=0,less_raw=0,less_project=0,
       false_child_neg=0,false_child_min=0,wrong_rep_improvement=0)
def clauses_for(ids,b):
    return tuple(tuple((i,1-c) for i,c in zip(ids,w)) for w in itertools.product((0,1),repeat=len(ids)) if sum(w)%2!=b)
def aff(eqs,n):
    B={}
    for mask,b in eqs:
        while mask:
            j=mask.bit_length()-1
            if j in B:x,y=B[j];mask^=x;b^=y
            else:B[j]=(mask,b);break
        else:
            if b:return None
    x=0
    for j,(mask,b) in sorted(B.items()):
        if (x&mask).bit_count()%2!=b:x^=1<<j
    return x
def bits(x,n):return tuple((x>>j)&1 for j in range(n))
def less(F,w):
    n=len(w);C=list(a.parse(F));sel=tuple(range(n,2*n));C.append(tuple((j,1) for j in sel))
    for i,j in enumerate(sel):
        if not w[i]:C.append(((j,0),));continue
        C.append(((j,0),(i,0)))
        C.extend(((j,0),(k,w[k])) for k in range(i))
    if n:C.append(((2*n-1,0),(2*n-1,1)))
    return a.encode(tuple(C))
def lesslift(F,w,z):
    assert a.verify(F,a.mark(z)) and z<w
    q=next(i for i,(b,c) in enumerate(zip(z,w)) if b!=c)
    L=less(F,w);u=a.mark(z+tuple(int(i==q) for i in range(len(w))))
    assert a.verify(L,u);S['less_project']+=1;return L,u
def lexkey(d):return tuple(d[j] for j in sorted(d))
def fixture(m,w,negall=False):
    # Actual structural geometry from L1878: shared mode; each factor has
    # wide locally confined noise and deterministic prefix-parity gates.
    # Guarded independent private atoms. Random raw variable order exercises
    # interleaving and priority-preserving normalization.
    W=4;N=1+m*(2*w-1)+m*2*W
    perm=list(range(N));rng.shuffle(perm)
    mode=perm[0];off=1;Xs=[];Ys=[];P=[];sc=[];owners=[]
    for i in range(m):
        X=tuple(perm[off:off+w]);off+=w
        Y=tuple(perm[off:off+w-1]);off+=w-1
        Xs.append(X);Ys.append(Y);sc.append((mode,)+X+Y)
        owners.append(set(X+Y+((mode,) if i==0 else ())))
    for i in range(m):
        p=(tuple(perm[off:off+W]),tuple(perm[off+W:off+2*W]));off+=2*W;P.append(p)
        owners[i].update(p[0]+p[1])
    assert off==N and set.union(*owners)==set(range(N)) and sum(map(len,owners))==N
    hc={}
    for tag,b in itertools.product((0,1),repeat=2):
        C=(((0,tag),),((1,b),))+clauses_for((2,3,1),0)
        if (negall and tag==0) or (tag==1 and b==0 and rng.randrange(2)):C+=((),)
        hc[tag,b]=C
    phis=[];eqs=[]
    for i in range(m):
        X,Y=Xs[i],Ys[i];V=sc[i]
        r=[];C=[];prev=X[0]
        for j in range(1,w):
            g=(prev,X[j],Y[j-1]);C.extend(clauses_for(g,0));r.append((sum(1<<V.index(v) for v in g),0));prev=Y[j-1]
        eqs.append(r)
        for tag,v in ((0,mode),(1,Y[-1])):
            for b in (0,1):
                C.extend(((v,1-b),)+tuple((P[i][tag][j],s) for j,s in c) for c in hc[tag,b])
        phis.append(tuple(C))
    F=a.encode(tuple(c for C in phis for c in C));assert a.width(a.parse(F))==N
    S['rawbits']+=len(F);S['fixtures']+=1
    # Row quotient class q=(mode,parity). Affine lex least representative
    # uses raw increasing variable order on owned shared coordinates.
    def rows(i,q):
        V=sc[i];eq=eqs[i]+[(1,q[0]),(1<<(len(V)-1),q[1])]
        e=list(eq)
        for v in sorted(owners[i]&set(V)):
            j=V.index(v);pin=(1<<j,0)
            e.append(pin if aff(e+[pin],len(V)) is not None else (1<<j,1))
        x=aff(e,len(V));assert x is not None
        r=dict(zip(V,bits(x,len(V))))
        # Audit with tiny local exhaustive raw-equation solutions only.
        feasible=[dict(zip(V,bits(y,len(V)))) for y in range(1<<len(V)) if all((y&t).bit_count()%2==b for t,b in eq)]
        assert lexkey({v:r[v] for v in owners[i]&set(V)})==min(lexkey({v:z[v] for v in owners[i]&set(V)}) for z in feasible)
        S['affine_lex_checks']+=1
        return r
    reps={(i,q):rows(i,q) for i in range(m) for q in itertools.product((0,1),repeat=2)}
    S['quotient_classes']+=len(reps)
    # Source atom order is the inherited raw priority; exact raw local
    # formula key embodies this, so different permutations need not share.
    def local_atom(i,tag,b):
        order=tuple(sorted(P[i][tag]));loc={v:j for j,v in enumerate(order)}
        C=tuple(tuple((loc[P[i][tag][j]],s) for j,s in c) for c in hc[tag,b])
        return a.encode(C),order
    keys={}
    for (i,q),r in reps.items():
        order=tuple(sorted(P[i][0]+P[i][1]));loc={v:j for j,v in enumerate(order)}
        residual=tuple(tuple((loc[v],b) for v,b in c if v not in r)
                       for c in phis[i] if not any(v in r and r[v]==b for v,b in c))
        blocks=[]
        for tag,b in enumerate(q):
            H,o=local_atom(i,tag,b);blocks.append((H,o))
            C=tuple(tuple((loc[o[j]],s) for j,s in c) for c in a.parse(H))
            if tag==0:expected=C
            else:expected+=C
        assert residual==expected
        keys[i,q]=tuple(blocks)
    K={H:None for bb in keys.values() for H,o in bb}
    models={H:[z for z in itertools.product((0,1),repeat=W) if a.verify(H,a.mark(z))] for H in K}
    true={H:(zz[0] if zz else None) for H,zz in models.items()}
    S['atom_keys']+=len(K)
    # Explicit binary factor tree. Leaf syndrome equality for shared mode.
    col=[(1<<(m-1))-1]+[1<<(i-1) for i in range(1,m)]
    def build(ids):
        if len(ids)==1:return ids,None,None
        h=len(ids)//2;return ids,build(ids[:h]),build(ids[h:])
    T=build(tuple(range(m)))
    def span(V):
        B={}
        for x in V:
            while x:
                j=x.bit_length()-1
                if j in B:x^=B[j]
                else:B[j]=x;break
        return B
    def member(B,x):
        while x:
            j=x.bit_length()-1
            if j not in B:return False
            x^=B[j]
        return True
    def solve(records):
        def node(t):
            ids,L,R=t;D={}
            O=span(col[i] for i in range(m) if i not in ids)
            U=span(col[i] for i in ids)
            lam=len(O)+len(U)-len(span(col));assert lam<=1
            if not L:
                i=ids[0]
                for q in itertools.product((0,1),repeat=2):
                    r=reps[i,q];bb=keys[i,q]
                    if any(records[H] is None for H,o in bb):continue
                    word={v:r[v] for v in r if v in owners[i]}
                    for H,o in bb:
                        z=records[H];assert a.verify(H,a.mark(z))
                        word.update(zip(o,z))
                    y=col[i]*q[0]
                    cand=(word,{i:q})
                    if member(O,y) and (y not in D or lexkey(word)<lexkey(D[y][0])):D[y]=cand
            else:
                DL,DR=node(L),node(R)
                for x,(u,p) in DL.items():
                    for y,(v,q) in DR.items():
                        sy=x^y;w0={**u,**v};cand=w0,{**p,**q}
                        if member(O,sy) and (sy not in D or lexkey(w0)<lexkey(D[sy][0])):D[sy]=cand
            assert len(D)<=1<<lam
            S['dp_nodes']+=1
            return D
        D=node(T)
        if 0 not in D:return None
        u,p=D[0];z=lexkey(u);assert len(z)==N and a.verify(F,a.mark(z));return z
    # Independent exact check on all 2*2^m compatible profile tuples;
    # tiny local atom minima are known, not a global exponential witness search.
    expected=[]
    for modebit in (0,1):
        for parity in itertools.product((0,1),repeat=m):
            out={};ok=True
            for i,b in enumerate(parity):
                q=(modebit,b);r=reps[i,q]
                out.update({v:r[v] for v in r if v in owners[i]})
                for H,o in keys[i,q]:
                    if true[H] is None:ok=False;break
                    out.update(zip(o,true[H]))
                if not ok:break
            if ok:expected.append(lexkey(out))
    z=solve(true);assert z==(min(expected) if expected else None)
    if z is None:S['actual_neg']+=1;return
    S['actual_min']+=1;Less=less(F,z);S['less_raw']+=len(Less)
    # Deliberately corrupt a leaf record. The checked compositional*local*
    # projector must expose a genuine violating child, independent of
    # whether the diagnostic leaf checker would have accepted that child.
    def counter(parent,records,actual):
        assert a.verify(F,a.mark(actual)) and (parent is None or actual<parent)
        if parent is not None:lesslift(F,parent,actual)
        for i in range(m):
            q=(actual[mode],actual[Ys[i][-1]])
            for H,o in keys[i,q]:
                v=tuple(actual[j] for j in o);assert a.verify(H,a.mark(v))
                if records[H] is None:S['false_child_neg']+=1;return H,a.mark(v)
                if v<records[H]:
                    S['false_child_min']+=1;return lesslift(H,records[H],v)
        raise AssertionError('actual DP comparison would contradict counterexample')
    used=[]
    for i in range(m):
        q=(z[mode],z[Ys[i][-1]]);used.extend(H for H,o in keys[i,q])
    for H in set(used):
        wrong=dict(true);wrong[H]=None
        parent=solve(wrong);assert parent is None or z<parent
        bad,v=counter(parent,wrong,z);assert a.verify(bad,v)
        if len(models[H])>1:
            wrong=dict(true);wrong[H]=models[H][-1]
            parent=solve(wrong);assert z<=parent
            if z<parent:
                bad,v=counter(parent,wrong,z);assert a.verify(bad,v)
    # Genuine raw witness differing in discarded affine bits can be
    # lex-smaller than arbitrary right inverse; selected lex rep prevents it.
    for (i,q),r in reps.items():
        V=sc[i];eq=eqs[i]+[(1,q[0]),(1<<(len(V)-1),q[1])]
        naive=dict(zip(V,bits(aff(eq,len(V)),len(V))))
        if lexkey({v:r[v] for v in owners[i]&set(V)})<lexkey({v:naive[v] for v in owners[i]&set(V)}):
            S['wrong_rep_improvement']+=1
for m,w in [(2,2),(3,3),(4,3),(4,4),(5,4),(3,2)]:
    fixture(m,w,negall=(m==3 and w==2))
print(S)
