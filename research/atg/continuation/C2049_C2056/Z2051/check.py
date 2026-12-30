"""Actual guarded-orbit semantic colors and delayed-sign finite source controls."""
from pathlib import Path
import itertools,math
here=Path(__file__).resolve().parent
p=here.parents[1]/'C2033_C2040/Z2035/check.py'
ns={'__file__':str(p),'__name__':'z2035_support'}
exec(p.read_text().rsplit('for _ in range(75):',1)[0],ns)
a=ns['a'];symmetry=ns['symmetry'];make_quotient=ns['make_quotient'];solve=ns['solve']
basis=ns['basis'];dot=ns['dot'];lin=ns['lin'];canonical=ns['canonical'];wt=ns['wt']
count_words=ns['count_words'];shell=ns['shell'];section=ns['section'];project=ns['project'];tidy=ns['tidy']
S=dict(chart_keys=0,chart_infer=0,semantic_pairs=0,actual_lifts=0,
       distinct_raw_same_color=0,strict_colors=0,good_populations=0,
       ideal_dialogues=0,passing_dialogues=0,full_witness_queries=0,
       fallback_truths=0,non_nested_stale=0,scale_checks=0)
def parity_cl(mask,b,m):
    ids=[j for j in range(m) if mask>>j&1]
    return tuple(tuple((v,1-((x>>j)&1)) for j,v in enumerate(ids))
                 for x in range(1<<len(ids)) if x.bit_count()%2!=b)
def env_key(rows,k):
    R=tuple(r for r,b in rows);d=tuple(b for r,b in rows)
    z=solve(R,d,k)
    if z is None:return None
    o,V=z;V=basis(V);o=canonical(o,V)
    return (o,V)
def affine_points(E):
    if E is None:return set()
    o,V=E;return {o^lin(V,i) for i in range(1<<len(V))}
# Actual nonlinear leaf allows (x xor y) OR z. H flips x,y, and
# canonical quotient coordinates have three satisfying possibilities.
G=a.encode((((0,1),(1,1),(2,1)),((0,0),(1,0),(2,1))))
H,B=symmetry(G);assert len(H)==1 and len(B)==2
guards=[((1,),(0,)),((1,),(1,)),((1,3),(1,0)),((1,3,4),(1,0,0))]
charts={}
# All literal keys in this real finite source family; chart compiler
# recognizes actual clause shell and checked A1981 proof, not transcript.
for k,(A,b) in enumerate(guards):
    C=list(a.parse(G))
    for r,v in zip(A,b):C.extend(parity_cl(r,v,3))
    base=a.encode(tidy(C));Q,enc,lift,fw,eqs=make_quotient(G,H,B,A,b)
    E=env_key(eqs,len(B));assert E is not None
    rank=len(B)-len(E[1]);actual=[]
    for x in range(1<<len(B)):
        w=enc(x)
        if a.verify(Q,w):actual.append(lift(w))
    for tag in (0,1):
        for extra in (1,2):
            d=shell(base,tag,extra);F=d[0]
            charts[F]=(d,E,rank,A,b,actual,k);S['chart_keys']+=1
# Exact quotient and SAT equality for separate literal shells with same E.
for F,p in charts.items():
    for T,q in charts.items():
        if p[1]==q[1]:
            assert bool(p[5])==bool(q[5]);S['semantic_pairs']+=1
def color(F):
    d=charts.get(F)
    if d is None:return 3 # public fallback class
    S['chart_infer']+=1
    return d[2]
def choose(k,tag,extra):
    return next(F for F,d in charts.items() if d[6]==k and d[0][3]==tag and len(d[0][2])==extra)
def truth(F):
    if F in charts:return bool(charts[F][5])
    return bool(count_words(F))
def ext_w(F):
    if F in charts:
        d,E,r,A,b,actual,k=charts[F];x=actual[0]
        z=wt(x,3);assert a.verify(d[5],z)
        w=section(d,z);assert a.verify(F,w);S['actual_lifts']+=1;return w
    x=count_words(F)[0];w=wt(x,a.width(a.parse(F)));assert a.verify(F,w);return w
def source(stage,prior,pub):
    # Actual source-style ordinary terms inspect all bits of previous YES
    # witness (not just leaf fields) and public seed bits, generating
    # different literal private shells while retaining nested quotient.
    tag=(sum(sum(w) for yes,w,F in prior if yes)+sum(pub)+stage)&1
    extra=1+(sum(sum(w) for yes,w,F in prior if yes)&1)
    if stage<4:
        if stage:S['full_witness_queries']+=1
        return choose(stage,tag,extra)
    S['full_witness_queries']+=1
    x=(sum(sum(w) for yes,w,F in prior if yes)+pub[0])&1
    return a.encode((((0,1),),)) if x else a.encode((((0,1),),((0,0),)))
good=0;fallback_set=set()
for pub in itertools.product((0,1),repeat=4):
    for signs in itertools.product((0,1),repeat=4):
        prior=[];last=None;seen={};goodpath=True
        for stage in range(5):
            F=source(stage,prior,pub);c=color(F);t=truth(F)
            if F in charts:
                E=charts[F][1]
                if E not in seen:
                    if last is not None:
                        assert affine_points(E)<affine_points(last)
                        S['strict_colors']+=1
                    last=E;seen[E]=c
                elif F not in [f for y,w,f in prior]:S['distinct_raw_same_color']+=1
            else:fallback_set.add(t)
            yes=bool(signs[c])
            if yes!=t:goodpath=False;break
            w=ext_w(F) if yes else ()
            if yes:assert a.verify(F,w)
            prior.append((yes,w,F))
        S['ideal_dialogues']+=1
        if goodpath:
            good+=1
            # all five legal raw replies have ambient-correct sign and
            # genuine separate assignment, regardless of challenge.
            assert len(prior)==5
    S['good_populations']+=1
assert good==16 and fallback_set=={False,True}
S['passing_dialogues']=good;S['fallback_truths']=len(fallback_set)
# Same rank without nested/identical envelope is not safe: actual raw
# G=(x OR y) AND (x OR z) has full affine hull, guard x=y=0
# is UNSAT while x=1,y=0 is SAT, both rank two.
F=a.encode((((0,1),(1,1)),((0,1),(2,1))))
h,basis0=symmetry(F);assert not h
P=[]
for bb in ((0,0),(1,0)):
    Q,enc,lift,fw,eqs=make_quotient(F,h,basis0,(1,2),bb)
    E=env_key(eqs,len(basis0));assert E is not None
    P.append((len(basis0)-len(E[1]),E,bool(count_words(Q))))
assert P[0][0]==P[1][0]==2 and P[0][1]!=P[1][1] and P[0][2]!=P[1][2]
S['non_nested_stale']+=1
# Geometric color scale: fixed multiplication beats a fixed earlier
# replay exponent while keeping max seed/evaluation scale sublinear.
# Illustrative finite arithmetic, not hardness test.
C=32
for logn in (64,128,256,512):
    n=1<<logn;m0=1<<(logn//4);K=logn//16
    ms=[m0*C**c for c in range(K+2)]
    assert all(ms[i+1]>=32*ms[i] for i in range(len(ms)-1))
    assert ms[-1]<n
    # earlier predictor exponent 4m_prev <= (1/4)m_current
    assert all(4*ms[i] < ms[i+1]//4 for i in range(len(ms)-1))
    S['scale_checks']+=1
print(S)
