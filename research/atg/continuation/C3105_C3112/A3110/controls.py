"""Actual generator-paid closure guard for nonlinear circuit transactions.
All coset inputs evaluated, including unvisited alternative states."""
from pathlib import Path
from itertools import product
base=Path(__file__).resolve().parents[2]
src=(base/'C3097_C3104/A3102/controls.py').read_text()
exec(compile(src[:src.index('def scan(')],'affine3102','exec'),globals())

def gate_eval(n,x,vals,g):
    op,*args=g
    if op=='in':
        return (x>>args[0])&1 if 0<=args[0]<n else None
    if op=='con':return args[0]
    if any(not 0<=i<len(vals) for i in args):return None
    ys=[vals[i] for i in args]
    if op=='not':return 1-ys[0]
    if op=='xor':return ys[0]^ys[1]
    if op=='and':return ys[0]&ys[1]
    return None

def trace(C,x):
    n,G,o=C;vals=[]
    if len(o)!=n:return None
    for g in G:
        a=gate_eval(n,x,vals,g)
        if a is None:return None
        vals.append(a)
    if any(not 0<=i<len(vals) for i in o):return None
    y=sum(vals[j]<<i for i,j in enumerate(o))
    return y,vals

def evalC(C,x):
    r=trace(C,x);return None if r is None else r[0]

def txn(cs,x):
    for C in cs:
        if x is None:return None
        x=evalC(C,x)
    return x

def guard(cs,image):
    return all(txn(cs,x) in image for x in image)

def buildTxn(m,flip):
    n=2*m+5;h=m+1
    G=[('in',i) for i in range(n)]
    andi=len(G);G.append(('and',0,h))
    if flip:andi=len(G);G.append(('not',andi-1))
    xori=len(G);G.append(('xor',0,h))
    inv=len(G);G.append(('not',n-1))
    out=[andi]*h+[xori]*h+list(range(2*h,n-1))+[inv]
    assert len(out)==n
    G2=[('in',i) for i in range(n)]+[('not',n-1)]
    return [(n,G,out),(n,G2,list(range(n-1))+[n])]

def gate_native(C,x):
    # Literal historical raw CNF for circuit's actual gate values, input
    # gate values fixed, output asserted by complete verified gate tableau.
    out,vals=trace(C,x);n,G,o=C;clauses=[]
    for z,g in enumerate(G):
        op,*args=g
        if op in ('in','con'):
            clauses.append([(z,bool(vals[z]))]);continue
        for ys in product(range(2),repeat=len(args)):
            if op=='not':v=1-ys[0]
            elif op=='and':v=ys[0]&ys[1]
            elif op=='xor':v=ys[0]^ys[1]
            else:raise ValueError(op)
            clauses.append([(i,not bool(b)) for i,b in zip(args,ys)]+[(z,bool(v))])
    # Ensure last unused gate still accounted for in exact width.
    clauses.append([(len(vals)-1,True),(len(vals)-1,False)])
    raw=N.encode_formula(clauses)
    assert N.raw_verify(raw,vals)
    bad=vals[:];bad[-1]^=1;assert not N.raw_verify(raw,bad)
    return out

first=N.encode_formula([[(0,True)]])
qs=checks=evals=transactions=guardpoints=intermediate=rejects=gatechecks=0
maxraw=0;hits=[];miss=[];descs=set()
for m in (1,2):
    # rank2 affine image, exact nonlinear truth table in both variants.
    C,n,basis,off,_=family(m,False);image=[off^a for a in xor_span(basis)]
    for flip in (0,1):
        ts=buildTxn(m,flip)
        assert guard(ts,image)
        assert not guard(ts[:1],image) and not guard(ts[1:],image)
        assert all(evalC(ts[0],x) not in image for x in image)
        # Non-affine on the affine subspace: xor of all four images nonzero.
        y=0
        for x in image:y^=txn(ts,x)
        assert y!=0
        for x in image:
            z=gate_native(ts[0],x);y=gate_native(ts[1],z);assert y==txn(ts,x);gatechecks+=4
    assert not guard([(n,[('not',0)],[0]*n)],image)
    for q,sgn in ((1,True),(2,False),(3,True)):
        E=code(q,sgn);p=N.parse(E,5);z=packet(E,p,first,m,[1],sgn)
        assert Q.check_q(E,Q.mark(first),Q.mark([1]*m),Q.mark([0]),z,p);qs+=1
        D=descriptor(m,z);descs.add(D)
        C,n,basis,off,_=family(m,q!=1);B,G,W,ok=block(m,D,C);F=graft(B,C)
        maxraw=max(maxraw,len(F));image=[off^a for a in xor_span(basis)]
        menu=[G+bits(x,n) for x in image]
        flags=[N.raw_verify(F,a) for a in menu];evals+=len(flags)
        assert any(flags)==(q==1)
        (hits if any(flags) else miss).append((m,q))
        H=list(z.trace)+list(z.clock)+list(z.assignment);x=off;full=None
        if not sgn:
            bad=buildTxn(m,0)[:1]
            assert not guard(bad,image);rejects+=1
        else:
            for i,b in enumerate(H):
                prev=H[i-1] if i else 0
                ts=buildTxn(m,int(b and prev))
                assert guard(ts,image);guardpoints+=len(image)
                temp=evalC(ts[0],x);assert temp not in image;intermediate+=1
                x=txn(ts,x);assert x in image;transactions+=1
            full=G+bits(x,n);assert full in menu
        a=[1]*n;a[-1]=int(q!=1)
        assert N.raw_verify(F,G+a);checks+=1
        assert N.raw_verify(F,W+a)==ok;checks+=1
        submitted=full if full is not None else W+a
        hv=N.raw_verify(F,submitted);checks+=1
        z2=packet(E,p,F,m,G+a,sgn)
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*m),Q.mark(submitted),z2,p)==(sgn or not hv);qs+=1
print('native menu checks',evals,'checked nonlinear transactions',transactions,'all-coset guard evaluations',guardpoints,
      'temporary out-of-coset states',intermediate,'rejected transactions',rejects,
      'literal gate tableau Val checks',gatechecks,'actual Q',qs,'raw Val checks',checks,
      'actual descriptors',len(descs),'max raw',maxraw,'positive',hits,'SAT/no affine hit',miss)
