"""Proof-conditioned output palette cover from actual nonlinear source circuit."""
from pathlib import Path
import itertools,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1985_C1992/Z1987/check.py'
ns={'__file__':str(p),'__name__':'z1987_support'}
exec(p.read_text().rsplit('for _ in range(100):',1)[0],ns)
a=ns['a'];make=ns['make'];analyze=ns['analyze'];restrict=ns['restrict'];affine_intersect=ns['affine_intersect'];basis=ns['basis'];dot=ns['dot'];raw_eval=ns['raw_eval'];rng=random.Random(2067)
q=here.parents[1]/'C2033_C2040/Z2035/check.py'
nd={'__file__':str(q),'__name__':'z2035_support'}
exec(q.read_text().rsplit('for _ in range(75):',1)[0],nd)
symmetry=nd['symmetry'];make_quotient=nd['make_quotient'];gatecl=nd['gatecl'];null=nd['null'];lin=nd['lin']
count_words=nd['count_words'];wt=nd['wt'];shell=nd['shell'];section=nd['section'];tidy=nd['tidy']
S=dict(cases=0,cover_checks=0,labels=0,pops=0,partial_cells=0,affine_shrinks=0,
       dead=0,splits=0,unknown=0,proof_gain=0,actual_chart=0,
       source_coverage=0,opposite_sign=0,high_image_escape=0)
def expressions(n,gates,out):
    N=n+sum(op=='and' for op,i,j in gates);E=[1<<i for i in range(n)];z=n
    for op,i,j in gates:
        if op=='xor':E.append(E[i]^E[j])
        elif op=='not':E.append(E[i]^(1<<N))
        else:E.append(1<<z);z+=1
    assert z==N
    return N,tuple(E[i] for i in out)
def image(o,B,forms,N):
    rows,org=restrict(o,B,forms,N);k=len(B)
    O=sum(v<<j for j,v in enumerate(org))
    V=basis(sum((r>>i&1)<<j for j,r in enumerate(rows)) for i in range(k))
    return O,V
def cover(n,gates,out,F,k,cellcap,labelcap,proof=False):
    N,fac=make(n,gates,tuple(range(n)),F,proof)
    # Actual same-support clause groups checked as conjunctions.
    groups={}
    for cl in a.parse(F):
        I=tuple(sorted({v for v,b in cl}));groups.setdefault(I,[]).append(cl)
    for I,C in groups.items():
        assert len(I)<=3
        D={x for x in range(1<<len(I)) if all(any((x>>I.index(v)&1)==b for v,b in cl) for cl in C)}
        fac.append((tuple(1<<v for v in I),D,'clause'))
    NN,forms=expressions(n,gates,out);assert N==NN
    stack=[(0,tuple(1<<i for i in range(N)))];labels=set();vis=0
    while stack:
        o,B=stack.pop();vis+=1;S['pops']+=1
        if vis>cellcap:S['unknown']+=1;return None,vis
        while True:
            chosen=None;changed=False;dead=False
            for f in fac:
                mode,data=analyze(o,B,f,N)
                if mode=='dead':dead=True;break
                if mode=='shrink':o,B=data;S['affine_shrinks']+=1;changed=True;break
                if mode=='branch' and chosen is None:chosen=data
            if dead:S['dead']+=1;break
            if changed:continue
            O,V=image(o,B,forms,N)
            if len(V)<=k:
                labels.update(O^lin(V,x) for x in range(1<<len(V)))
                if len(labels)>labelcap:S['unknown']+=1;return None,vis
                if chosen is not None:S['partial_cells']+=1
                break
            if chosen is None:
                rows,org=restrict(o,B,forms,N)
                r,c=next((r,c) for r,c in zip(rows,org) if r)
                chosen=(affine_intersect(o,B,[r],[c]),affine_intersect(o,B,[r],[c^1]))
                assert all(chosen)
            stack.extend(chosen);S['splits']+=1;break
    return labels,vis
for _ in range(80):
    n=rng.randrange(2,6);g=[];m=n
    for j in range(rng.randrange(1,8)):
        g.append((rng.choice(('xor','and','not')),rng.randrange(m),rng.randrange(m)));m+=1
    out=tuple(rng.randrange(m) for _ in range(rng.randrange(1,6)))
    C=[]
    for j in range(rng.randrange(1,5)):
        C.append(tuple((v,rng.randrange(2)) for v in rng.sample(range(n),rng.randrange(1,min(n,3)+1))))
    C.append(((n-1,0),(n-1,1)));F=a.encode(tuple(C))
    r,v=cover(n,g,out,F,1,10000,1<<len(out))
    assert r is not None
    expected={sum(b<<i for i,b in enumerate(raw_eval(n,g,out,x))) for x in range(1<<n) if a.verify(F,wt(x,n))}
    assert expected<=r
    S['cases']+=1;S['cover_checks']+=1;S['labels']+=len(r)
# Proof-derived actual first raw: 3 shared AND outputs forced by
# two guarded clauses each (no original unit). Actual W2 uses
# full first witness to construct many raw private proof shells.
n=14;C=[];unit_rows=[];g=[]
g.append(('and',0,1));d0=n
cores=[]
for j in range(3):
    u=2+4*j;v=u+1;t=u+2;a0=u+3
    C.extend(gatecl((u,v,t),lambda x:x[2]==(x[0]&x[1])))
    i=len(C);C.extend((((t,1),(a0,0)),((t,1),(a0,1),(u,0)),((t,1),(a0,1),(u,1))))
    unit_rows.append((i,i+1,i+2,a0,u,t))
    cores.append(n+len(g));g.append(('and',u,v))
# Genuine private-shell choice uses nonlinear/phase bits, not semantic key.
private=n+len(g);g.append(('and',5,9))
private2=n+len(g);g.append(('and',9,13))
raw_b_out=(d0,d0)+tuple(cores)+(private,)
F1=a.encode(tuple(C)+(((n-1,0),(n-1,1)),))
# Actual checked source proof consequences are exactly t=1 by one
# resolution step each; packed formed replay done by receipt.py.
for i,j,k,p,u,t in unit_rows:
    P=set(C[j]);Q=set(C[k]);assert (u,0) in P and (u,1) in Q
    R=(P-{(u,0)})|(Q-{(u,1)});assert R=={(t,1),(p,1)}
    P=set(C[i]);assert (P-{(p,0)})|(R-{(p,1)})=={(t,1)}
F1plus=a.encode(tuple(a.parse(F1))+tuple(((t,1),) for _,_,_,_,_,t in unit_rows))
# Terminal G nonlinear on x,y,z plus 3 true root checks and slack parity pair.
T=[((0,1),(1,1)),((0,1),(2,1))]
T.extend(((3+j,1),) for j in range(3));T.extend((((6,0),(7,1)),((6,1),(7,0))))
G=a.encode(tuple(T));H,B=symmetry(G);assert H==(192,)
A=(1,2,8,16,32,64)
AHcols=[sum(dot(r,h)<<i for i,r in enumerate(A)) for h in H];L=null(AHcols,len(A))
assert L==tuple(1<<j for j in range(5))
# Actual chart descriptor is effective RHS; slack guard and nonlinear
# private code vanish because the actual G symmetry/section is checked.
out=raw_b_out[:5]
labels,v=cover(n,g,out,F1,1,1,2);assert labels is None
labels,v=cover(n,g,out,F1plus,1,1,2);assert labels=={28,31} and v==1
S['proof_gain']+=1
# Build actual quotient palette from EFFECTIVE labels only, with a
# canonical arbitrary slack phase (zero), not a satisfying F1 witness.
palette={}
for label in labels:
    b=tuple((label>>i)&1 for i in range(5))+(0,)
    Q,enc,lift,fw,eqs=make_quotient(G,H,B,A,b)
    palette[label]=bool(count_words(Q))
assert set(palette.values())=={False,True};S['opposite_sign']+=1
# Actual W2 raw construction from public source term and first witness.
# Verify semantic descriptor matches genuine proof-derived chart on all
# real first witnesses; raw private details use nonlinear full bits.
for x in count_words(F1):
    b=raw_eval(n,g,raw_b_out,x);label=sum(b[i]<<i for i in range(5))
    assert label in labels
    C=list(a.parse(G));C.extend(((r.bit_length()-1,v),) for r,v in zip(A,b))
    base=a.encode(tidy(C));tag=raw_eval(n,g,(private2,),x)[0]
    d=shell(base,tag,1+(x.bit_count()&1));F=d[0]
    Q,enc,lift,fw,eqs=make_quotient(G,H,B,A,b)
    assert bool(count_words(Q))==palette[label]
    if palette[label]:
        z=count_words(Q)[0];v=lift(wt(z,a.width(a.parse(Q))))
        w=section(d,wt(v,a.width(a.parse(G))));assert a.verify(F,w)
    S['actual_chart']+=1;S['source_coverage']+=1
# High-image literal descriptor: free 8-bit witness, identity label
# maps to 256 distinct unit-formula raw keys (all SAT). Tiny cover
# can fail even though a different sign compression would suffice.
F=a.encode(tuple(((j,0),(j,1)) for j in range(8)))
r,v=cover(8,[],tuple(range(8)),F,1,4,2)
assert r is None;S['high_image_escape']+=1
print(S)
