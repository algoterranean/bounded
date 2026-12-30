"""Actual non-deterministic label transition via degree-PC/Horn witness menu."""
from pathlib import Path
import itertools,collections,contextlib,io
base=Path(__file__).resolve().parents[2]
p=base/'C2953_C2960/R2953/frontier.py'
ns={'__file__':str(p)}
with contextlib.redirect_stdout(io.StringIO()) as oldlog:
    exec(p.read_text().split('total=[0]*7')[0],ns)
# Prior imported controls not counted, only new local PC computations below.
backdoor,menu,horn=(ns[k] for k in ('backdoor','menu','horn'))
p=base/'C2929_C2936/G2932/controls.py'
ctx={'__file__':str(p)}
exec(p.read_text().split('# Two-copy actual source relation')[0],ctx)
N,Q,packet,legal,raw=(ctx[k] for k in ('N','Q','packet','legal','raw'))
ctx['code'],ctx['parsed']=ctx['literal_code']((0,0,0))
counts=collections.Counter()
for r in (2,4,6,8):
    # A actual source relation whose input label is constant; hidden
    # one-hot z is a valid output label of B. Two Horn tag bits.
    one=[[(i,True) for i in range(r)]]+[[(i,False),(j,False)] for i,j in itertools.combinations(range(r),2)]
    rowA=[[(0,True),(0,False)]]+one+[[(i,False),(r+(i%2),True)] for i in range(r)]
    rowA += [[(r,True),(r,False)],[(r+1,True),(r+1,False)]]
    # B actual target with same z and new free tag, C exact last label.
    rowB=[[(0,True),(0,False)]]+one+[[(r,True),(r,False)]]
    rowC=[[(0,True),(0,False)]]+[( [(i,i==r-1)] ) for i in range(r)]
    # D shared-z conjunction B and C, B tag retained, no duplicated z.
    rowD=rowB+rowC
    F=[N.encode_formula(t) for t in (rowA,rowB,rowC,rowD)]
    assert len(set(F))==4
    B=backdoor(rowA);assert B==list(range(r))
    P,steps,tests,prunes=menu(rowA,B,{},r,2)
    labels={}
    for ass in P:
        w=horn(rowA,ass,r+2)
        if w is None:continue
        z=tuple(w[:r]);b=z+(False,)
        assert N.raw_verify(F[0],w) and N.raw_verify(F[1],b)
        labels[z]=(tuple(w),b)
    assert len(labels)==r
    # Every genuine A witness produces one of these output labels. Hidden
    # free tag multiplicity irrelevant; projection label is frozen by PC.
    validA=[]
    for w in itertools.product((False,True),repeat=r+2):
        if N.raw_verify(F[0],w):
            validA.append(w);z=w[:r]
            assert z in labels and N.raw_verify(F[1],z+(False,))
        counts['Val_A']+=1
    first=tuple(i==0 for i in range(r));last=tuple(i==r-1 for i in range(r))
    chosenA=labels[first][0];chosenB=labels[first][1]
    assert N.raw_verify(F[0],chosenA) and N.raw_verify(F[1],chosenB)
    # Naively propagating only one representative from the constant input
    # label cannot reach the required C label. Nondet relation menu can.
    c=last;assert not N.raw_verify(F[3],chosenB) and N.raw_verify(F[2],c)
    d=labels[last][1];assert N.raw_verify(F[3],d)
    Qs=[packet(f,w) for f,w in zip(F,(chosenA,chosenB,c,d))]
    assert all(q.yes and q.t==7 and legal(f,q,()) for f,q in zip(F,Qs))
    # Every source witness's raw projection passes actual target Q
    # independently of chosen packet assignment; all compatible labels
    # have a retained Val lift.
    for w in validA:
        z=w[:r];b=z+(False,)
        assert legal(F[1],Qs[1],b);counts['actual_transported_Q']+=1
        if z==c:
            assert legal(F[3],Qs[3],b);counts['join_Q']+=1
    counts['label_lifts']+=len(labels);counts['PC_rows']+=steps
    counts['PC_tests']+=tests;counts['PC_prunes']+=prunes
    counts['physical_Q']+=4
    print('raw one-hot source r',r,'actual valid A',len(validA),'constant input label',
          'output labels',len(labels),'PC rows',steps,'required join reached')
print(dict(counts))
