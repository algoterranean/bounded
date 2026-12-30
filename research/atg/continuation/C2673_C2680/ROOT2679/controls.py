"""Adaptive anchor scales, one proof for mixed literal selector residual.
The fixture anchor is deliberately easy. No hardness empirically asserted."""
from pathlib import Path
from itertools import product
from math import isqrt
P=Path(__file__).resolve().parents[2]/'C2665_C2672/ROOT2671/controls.py'
ctx={"__file__":str(P)}
s=P.read_text()
# Reuse only already checked native compiler/ER definitions and family helpers,
# not prior control loops.
exec(s[:s.index('rng=random.Random')],ctx)
exec(s[s.index('def disj('):s.index('mixbits=')],ctx)
globals().update({k:ctx[k] for k in ('Q','raw','parse_literal','width','sat','shift','decode','source','RUP','check_er_native','family','paths','lift_row')})
def min_scale(m):return (m+1).bit_length()**2
def allowed(m,n):return min_scale(m)<=n<=m
def anchor(n):
    bits=list(map(int,bin(n)[2:]))
    # All binary digits forced; different n may have different physical width.
    return [[(i+1)*(1 if x else -1)] for i,x in enumerate(bits)]
def witness(n):return list(map(int,bin(n)[2:]))
def bad_scales(F,scales):
    clauses=parse_literal(F);N=width(clauses);rows=[list(c) for c in clauses];z=N;V={}
    for n in scales:
        H=anchor(n);k=width(H)
        for t in range(max(0,N-k+1)):
            vs=[]
            for c in H:
                z+=1;vs.append(z);cl=shift(c,t)
                rows.extend([[-x,z] for x in cl]);rows.append([-z]+cl)
            rows.append([-x for x in vs]);V[n,t]=vs
    return raw(rows),V
def verify(m,F,scales,proof):
    if not scales or len(scales)!=len(set(scales)) or not all(allowed(m,n) for n in scales):return False
    try:
        G,_=bad_scales(F,scales);return check_er_native(G,proof)
    except (AssertionError,ValueError,IndexError):return False
def witness_only_scan(m,w):
    for n in range(min_scale(m),m+1):
        a=decode(anchor(n),w)
        if a is not None:return n,a
    return None
def producer(m,items):
    Fs=[x[0] for x in items];F=family(Fs);scales=sorted({x[1] for x in items if x[1] is not None})
    G,V=bad_scales(raw(F),scales);P=RUP(G);ps=paths(Fs)
    for (row,n,starts,sels),path in zip(items,ps):
        no=tuple(-x for x in path)
        if n is None:
            P.prove(no);continue
        for t,y in zip(starts,sels):
            for v in V[n,t]:P.prove(no+(-y,v))
            P.prove(no+(-y,))
        P.prove(no)
    P.prove(tuple(-x for x in ps[-1]))
    p=P.finish();assert verify(m,raw(F),scales,p)
    return F,scales,p
checks=rt=rb=pb=bb=tamper=0
for m in [64,80,100,128]:
    ns=[min_scale(m),m]
    assert all(allowed(m,n) for n in ns)
    items=[]
    F,S=source(anchor(ns[0]),[0,3],2);items.append((F,ns[0],[0,3],S))
    items.append(([[1],[-1]],None,[],[]))
    F,S=source(anchor(ns[1]),[1,5],1);items.append((F,ns[1],[1,5],S))
    F,scales,p=producer(m,items)
    rt+=1;rb+=len(raw(F));pb+=len(p);bb+=len(bad_scales(raw(F),scales)[0])
    for j,(row,n,starts,sels) in enumerate(items):
        if n is None:continue
        for t,y in zip(starts,sels):
            a=[0]*width(row);w=witness(n);a[t:t+len(w)]=w;a[y-1]=1
            b=lift_row([x[0] for x in items],j,a)
            assert sat(F,b)
            hit=witness_only_scan(m,b)
            assert hit is not None
            nn,v=hit;assert allowed(m,nn) and sat(anchor(nn),v)
            # The independently found scale need not equal receipt's selected source scale.
            checks+=3
    assert not verify(m,raw(F),[min_scale(m)-1,m],p)
    assert not verify(m,raw(F),scales,p[:-1])
    tamper+=2
# Inverse scale cap holds for every allowed n in explicit bounded source seeds.
inverse=0
for m in range(2,513):
    for n in range(min_scale(m),m+1):
        assert m+2<=2**isqrt(n)
        inverse+=1
# Inverse enumeration of an actual fixed witness menu: choose minimal scale.
def h(m,a):
    n=min_scale(m)
    if not allowed(m,n):return []
    return [a%2]+witness(n)+[0,0]
found=0
for n in sorted({min_scale(m) for m in range(64,129)}):
    cap=2**isqrt(n)
    hits=[]
    for m in range(2,cap+1):
        for a in range(2):
            if not allowed(m,n):continue
            w=decode(anchor(n),h(m,a))
            if w is not None:hits.append((m,a,w))
    assert hits
    assert all(sat(anchor(n),w) for _,_,w in hits)
    found+=len(hits)
print("adaptive mixed historical residuals",rt,"raw bits",rb,"bad implication raw bits",bb,
      "native proof bits",pb,"genuine lifted Val controls",checks,"tamper",tamper)
print("exact scale inverse cap comparisons",inverse,"actual witness-menu target recoveries",found)

# Strict scope separation calibration: reindexed anchor itself has an identity
# window at its only offset; selected scale is paid but not part of witness decoder.
identity=ipbits=0
for m in [64,80,100,128]:
    n=min_scale(m)
    F=raw(anchor(n));G,V=bad_scales(F,[n]);P=RUP(G)
    for v in V[n,0]:P.prove((v,))
    p=P.finish();assert verify(m,F,[n],p)
    assert sat(anchor(n),witness(n))
    assert witness_only_scan(m,witness(n)) is not None
    identity+=1;ipbits+=len(p)
print("identity transport at varying admitted scales",identity,"native proof bits",ipbits)
