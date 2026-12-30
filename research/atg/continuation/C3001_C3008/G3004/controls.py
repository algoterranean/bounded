"""Native raw graph coloring through true modular-square constraints."""
from pathlib import Path
from collections import deque,Counter
import itertools,math
base=Path(__file__).resolve().parents[2]
p=base/'C2929_C2936/G2932/controls.py';ctx={'__file__':str(p)}
exec(p.read_text().split('# Two-copy actual source relation')[0],ctx)
N,Q,packet,legal=(ctx[k] for k in ('N','Q','packet','legal'))
p=base/'C2977_C2984/G2980/controls.py';s=p.read_text()
ns={'itertools':itertools}
exec(s[s.index('def lle(v,L):'):s.index('def build(n,L,targets):')],ns)
Builder,lle=ns['Builder'],ns['lle']
def bip(V,E):
    c={}
    adj=[[] for _ in range(V)]
    for v,w in E:adj[v].append(w);adj[w].append(v)
    for v in range(V):
        if v in c:continue
        c[v]=0;todo=deque([v])
        while todo:
            v=todo.popleft()
            for w in adj[v]:
                if w in c:
                    if c[v]==c[w]:return None
                else:c[w]=1-c[v];todo.append(w)
    return tuple(c[i] for i in range(V))
def build(h,V,E):
    L=h.bit_length();B=Builder(L,V)
    # Full polynomial size ripple arithmetic. x and quotient q are
    # actual input bits; exclude x>=h using first unequal high bit.
    for v in range(V):
        x=list(range(2*L*v,2*L*v+L));q=list(range(2*L*v+L,2*L*(v+1)))
        A=B.mult(x,x)
        hb=[B.const(b) for b in lle(h,L)]
        H=B.mult(q,hb)
        carry=B.const(True);C=[]
        for a in H:
            C.append(B.XOR(a,carry));carry=B.AND(a,carry)
        B.rows.append([(carry,False)])
        for a,b in zip(A,C):
            # Equality of computed square and h*q+1.
            B.rows += [[(a,False),(b,True)],[(a,True),(b,False)]]
        # Forbid x>=h succinctly: equality and first greater bit.
        bits=lle(h,L);B.rows.append([(a,not b) for a,b in zip(x,bits)])
        for i,b in enumerate(bits):
            if not b:
                B.rows.append([(x[j],not bits[j]) for j in range(i+1,L)]+[(x[i],False)])
    for v,w in E:
        diffs=[B.XOR(2*L*v+i,2*L*w+i) for i in range(L)]
        B.rows.append([(d,True) for d in diffs])
    # literal orientation first slot gives genuine native fixture bit
    b=bip(V,E) is None
    header=[[(0,not b),(0,b)]]
    return N.encode_formula(header+B.rows),B
def lift(B,h,x):
    return B.lift([(a,(a*a-1)//h if a else 0) for a in x])
cnt=Counter()
h=15
roots=[x for x in range(h) if x*x%h==1];assert roots==[1,4,11,14]
for V,E,tup in [(2,[(0,1)],(1,14)),(3,[(0,1),(1,2),(2,0)],(1,4,14))]:
    F,B=build(h,V,E)
    cs=bip(V,E);w=lift(B,h,tup);assert N.raw_verify(F,w)
    tests=[tup,tuple([1]*V),tuple([2]*V),tuple([4]*V),tuple([h]*V)]
    for t in tests:
        got=N.raw_verify(F,lift(B,h,t))
        assert got== (all(0<=x<h and x*x%h==1 for x in t) and all(t[v]!=t[z] for v,z in E))
        cnt['actual_Val']+=1
    if cs is not None:
        w2=lift(B,h,tuple(1 if c==0 else h-1 for c in cs));assert N.raw_verify(F,w2)
        cnt['visible_lift']+=1
    else:
        fac=next(math.gcd(x-1,h) for x in tup if x not in (1,h-1))
        assert 1<fac<h and h%fac==0;cnt['split']+=1
    # Existing 7-step sign machine is fixture-specific, not the uniform
    # bipartiteness compiler. Choose sign via first raw literal order.
    ctx['code'],ctx['parsed']=ctx['literal_code']((0,1,1,1,1))
    rec=packet(F,w2) if cs is not None else packet(F)
    print('vertices',V,'raw',len(F),'vars',B.n,'truth',cs is not None,'physical sign',rec.yes,flush=True)
    assert rec.yes==(cs is not None) and legal(F,rec,())
    if cs is None:assert not legal(F,rec,w);cnt['actual_NO_challenge']+=1
    cnt['Q']+=1
# Exhaust all graphs on four vertices, all root label tuples. Exact
# arithmetic controls independently of expensive native raw framing.
for mask in range(1<<6):
    E=[e for i,e in enumerate(itertools.combinations(range(4),2)) if mask>>i&1]
    cs=bip(4,E)
    for x in itertools.product(roots,repeat=4):
        if all(x[v]!=x[w] for v,w in E):
            cnt['valid_4color']+=1
            if cs is None:
                assert any(1<math.gcd(z-1,h)<h for z in x);cnt['forced_factor']+=1
            if all(z in (1,h-1) for z in x):assert cs is not None
    cnt['graph']+=1
print(dict(cnt),flush=True)
