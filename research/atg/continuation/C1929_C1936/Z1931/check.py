"""Actual raw key strengthened mixed-field decoder:
adaptive implicant advice, residual primal matching cover, component budget.
Finite exhaustive oracle audits genuine words; not full native interpreter.
"""
from pathlib import Path
import importlib.util,sys,itertools,random
# Reuse actual Z1923 extraction/elimination functions, without running its
# finite replay (read its source up to the invocation tail).
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1921_C1928/Z1923/check.py'
# The source's paths locate the pinned codec relative to its own file.
ns={'__file__':str(p),'__name__':'z1923_import'}
exec(p.read_text().split('for n in (6,8,12,20,32,48):fixture')[0],ns)
a=ns['a'];extract=ns['extract'];affine=ns['affine'];forces=ns['forces'];schedule=ns['schedule'];decode=ns['decode']
rng=random.Random(1931)
S=dict(arbitrary_raw=0,rawbits=0,genuine_witnesses=0,implicant_paths=0,
    implicant_bits=0,weighted_bound_checks=0,matching_cover_checks=0,
    vertex_cover_exact_checks=0,initial_forced=0,component_checks=0,
    component_free_cases=0,taut_padding_gap=0,component_seed_gap=0,
    raw_width_bound_checks=0)
def clean(F):
    C=[]
    for cl in a.parse(F):
        c=set(cl)
        if any((v,1-b) in c for v,b in c):continue
        d=tuple(sorted(c))
        if d not in C:C.append(d)
    return tuple(C)
def context(F):
    vs,sys=extract(F)
    if sys is None:return None
    loc={v:i for i,v in enumerate(vs)}
    return vs,sys,loc,tuple(tuple((loc[v],b) for v,b in cl) for cl in clean(F))
def propagate(sys,n,known):
    known=dict(known)
    while True:
        changed=False
        for p,(H,b) in sys.items():
            ks=sorted(known);extra=[[int(i==j) for j in range(n)] for i in ks]
            z=affine(H+extra,b+[known[i] for i in ks],n,p)
            if z is None:return None
            v,K=z
            for i in range(n):
                if i not in known and all(k[i]==0 for k in K):
                    if v[i] not in (0,1):return None
                    known[i]=v[i];changed=True
        if not changed:return known
def unresolved(C,known):
    R=[]
    for cl in C:
        if any(known.get(i)==b for i,b in cl if i in known):continue
        R.append(tuple((i,b) for i,b in cl if i not in known))
    return R
def rawword(F,vs,known):
    w=[0]*a.width(a.parse(F))
    for i,b in known.items():w[vs[i]]=b
    W=a.mark(w);return W if a.verify(F,W) else None
def encode_path(F,W,H=None):
    c=context(F)
    if c is None:return None
    vs,sys,loc,C=c;n=len(vs);known={};bits=[]
    actual={i:W[v] for i,v in enumerate(vs)}
    while True:
        known=propagate(sys,n,known);assert known is not None
        assert all(actual[i]==b for i,b in known.items())
        R=unresolved(C,known)
        if not R:
            assert rawword(F,vs,known) is not None
            return tuple(bits)
        cl=R[0];opts=[j for j,(i,b) in enumerate(cl) if actual[i]==b and (H is None or (i,b) in H)]
        assert opts
        j=opts[0];k=(len(cl)-1).bit_length()
        bits.extend((j>>t)&1 for t in reversed(range(k)))
        i,v=cl[j];known[i]=v
def decode_path(F,bits):
    c=context(F)
    if c is None:return None
    vs,sys,loc,C=c;n=len(vs);known={};t=0
    while True:
        known=propagate(sys,n,known)
        if known is None:return None
        R=unresolved(C,known)
        if not R:return rawword(F,vs,known)
        cl=R[0]
        if not cl:return None
        k=(len(cl)-1).bit_length()
        if t+k>len(bits):return None
        j=0
        for b in bits[t:t+k]:j=2*j+b
        t+=k
        if j>=len(cl):return None
        i,v=cl[j];known[i]=v
def matching_data(F):
    c=context(F)
    if c is None:return None
    vs,sys,loc,C=c;known=propagate(sys,len(vs),{})
    if known is None:return None
    R=unresolved(C,known)
    if any(not cl for cl in R):return None
    E=set()
    for cl in R:E.update(tuple(sorted(z)) for z in itertools.combinations({i for i,b in cl},2))
    cover=set()
    for i,j in sorted(E):
        if i not in cover and j not in cover:cover.update((i,j))
    assert all(i in cover or j in cover for i,j in E)
    return vs,sys,C,known,R,tuple(sorted(cover)),E
def decode_cover(F,d,bits):
    vs,sys,C,known,R,CV,E=d;known=dict(known)
    assert len(CV)==len(bits);known.update(zip(CV,bits))
    R=unresolved(C,known)
    for cl in R:
        if not cl:return None
        assert len({i for i,b in cl})<=1
        i,v=cl[0]
        if i in known and known[i]!=v:return None
        known[i]=v
    return rawword(F,vs,known)
def component_data(F):
    c=context(F)
    if c is None:return None
    vs,sys,loc,C=c;known=propagate(sys,len(vs),{})
    if known is None:return None
    R=unresolved(C,known)
    if any(not cl for cl in R):return None
    left=set(i for cl in R for i,v in cl);blocks=[]
    while left:
        B={min(left)}
        while True:
            U=set(B)
            for cl in R:
                I={i for i,v in cl}
                if I&B:U.update(I)
            if U==B:break
            B=U
        left-=B;order=tuple(sorted(B));idx={v:i for i,v in enumerate(order)}
        C0=[tuple((idx[i],v) for i,v in cl) for cl in R if cl[0][0] in B]
        G=a.encode(tuple(C0));vv,sy=extract(G)
        if sy is None:return None
        seeds,steps=schedule(sy,len(vv));blocks.append((order,G,vv,sy,seeds,steps))
    return vs,known,blocks
def decode_components(F,data,advice,budget):
    vs,known,blocks=data;known=dict(known);t=0
    for order,G,vv,sy,seeds,steps in blocks:
        if len(seeds)<=budget:
            W=next((w for b in itertools.product((0,1),repeat=len(seeds)) if (w:=decode(G,vv,sy,seeds,steps,b)) is not None),None)
        else:
            k=len(seeds)
            if t+k>len(advice):return None
            W=decode(G,vv,sy,seeds,steps,advice[t:t+k]);t+=k
        if W is None:return None
        known.update(zip(order,W[:-1]))
    return rawword(F,vs,known)
def audit(F):
    n=a.width(a.parse(F));S['rawbits']+=len(F);S['arbitrary_raw']+=1
    vs0={i for cl in a.parse(F) for i,b in cl};m=len(vs0)
    assert len(F)>=sum(3*(i+3) for i in range(m))
    S['raw_width_bound_checks']+=1
    models=[a.mark(x) for x in itertools.product((0,1),repeat=n) if a.verify(F,a.mark(x))]
    c=context(F)
    if c is None:assert not models;return
    vs,sys,loc,C=c;d=matching_data(F);comp=component_data(F)
    if d is None or comp is None:assert not models;return
    _,_,_,known,R,CV,E=d;S['initial_forced']+=len(known)
    minvc=min((len(z) for k in range(len(vs)+1) for z in itertools.combinations(range(len(vs)),k)
               if all(i in z or j in z for i,j in E)),default=0)
    assert len(CV)<=2*minvc;S['vertex_cover_exact_checks']+=1
    for W in models:
        S['genuine_witnesses']+=1
        truth={(i,W[v]) for i,v in enumerate(vs)}
        # Finite oracle computes a minimum genuine implicant only to check
        # the bound; actual decoder does not solve this optimization task.
        truth=sorted(truth)
        H=next(set(z) for k in range(len(truth)+1) for z in itertools.combinations(truth,k)
               if all(any(lit in z for lit in cl) for cl in R))
        bits=encode_path(F,W,H)
        width=max((len(cl) for cl in R),default=1)
        assert len(bits)<=len(H)*(width-1).bit_length()
        v=decode_path(F,bits);assert v is not None and a.verify(F,v)
        S['implicant_paths']+=1;S['implicant_bits']+=len(bits);S['weighted_bound_checks']+=1
        assert decode_cover(F,d,tuple(W[vs[i]] for i in CV)) is not None
        S['matching_cover_checks']+=1
        # Actual late-witness advice for expensive disconnected blocks only.
        vv,_,blocks=comp;adv=[]
        for order,G,ids,sy,seeds,steps in blocks:
            if len(seeds)>1:adv.extend(W[vv[order[ids[i]]]] for i in seeds)
        out=decode_components(F,comp,tuple(adv),1)
        assert out is not None and a.verify(F,out);S['component_checks']+=1
        if not adv:S['component_free_cases']+=1
for _ in range(150):
    n=rng.randrange(1,7);C=[]
    for j in range(rng.randrange(1,12)):
        V=rng.sample(range(n),rng.randrange(1,min(4,n)+1))
        C.append(tuple((i if isinstance(i,int) else i,rng.randrange(2)) for i in V))
    C.extend(((i,0),(i,1)) for i in range(n))
    audit(a.encode(tuple(C)))
# Exact obstruction to bare mixed-seed rank: arbitrary free tautological
# vars and separated nontrivial components are real raw syntax but have
# zero aggregate implicant or cheap per-component search, respectively.
F=a.encode(tuple(((i,0),(i,1)) for i in range(40)))
vs,sy=extract(F);se,st=schedule(sy,len(vs));assert len(se)==40 and decode_path(F,()) is not None
S['taut_padding_gap']+=len(se)
F=a.encode(tuple(((2*j,1),(2*j+1,1)) for j in range(20)))
vs,sy=extract(F);se,st=schedule(sy,len(vs));comp=component_data(F)
assert len(se)==40 and max(len(b[-2]) for b in comp[2])==2
assert decode_components(F,comp,(),2) is not None
S['component_seed_gap']+=len(se)
print(S)
