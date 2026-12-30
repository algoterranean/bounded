"""Exact finite modular peeling and actual historical repaired Q relation."""
from itertools import product
from pathlib import Path
import sys,random
root=Path(__file__).resolve().parents[2]
p=root/'C2201_C2208/ROOT2207/check.py'
ns={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2207)')[0],ns)
dot,gens=ns['dot'],ns['chain_ring_generators']
def peel(V,p,s,q):
    remaining=list(range(len(V)));out=[]
    for _ in range(q+1):
        if not remaining:break
        ix=[remaining[j] for j in gens([V[j] for j in remaining],p,s)]
        assert len(ix)<=len(V[0])
        out.extend(ix)
        remaining=[j for j in remaining if j not in ix]
    assert len(out)==len(set(out))
    return out
rng=random.Random(2234);checks=0
for p,s in ((2,1),(2,2),(2,3),(3,2),(5,1)):
    M=p**s
    for r in (1,2,3):
        for q in (0,1,2,3):
            for _ in range(6):
                V=[tuple(rng.randrange(M) for i in range(r)) for j in range(9)]
                U=[tuple(rng.randrange(M) for i in range(r)) for j in range(8)]
                selected=peel(V,p,s,q)
                assert len(selected)<=(q+1)*r
                for u in U:
                    nz=[j for j,v in enumerate(V) if dot(u,v,M)]
                    if not nz:continue
                    bad=set(rng.sample(nz,min(q,len(nz)-1)))
                    assert any(j in nz and j not in bad for j in selected)
                    checks+=1
print('random prime-power bounded bad row, disjoint generator controls',checks)
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
N=Q.N;P=Q.P
def marked(x):return bytes(Q.mark(x))
E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5)
ep=N.parse(E,5);clock=Q.mark((1,))
m=3;words=list(product((0,1),repeat=m));actual=[]
# Source record acceptance uses the unchanged old Q packet. Only the
# comparison of copied assignment payload to separate exterior word is
# relaxed, on a specified row-local coordinate set.
qchecks=packbits=valchecks=repairchecks=0
for v in words:
    F=marked(N.encode_formula(tuple(((i,b),) for i,b in enumerate(v))))
    M=N.Machine(Q.unmark(F),5,1,lambda s,a,w:ep[1][N.scan_index(s,a,w)])
    hist=[P.snap(M)];M.step();hist.append(P.snap(M))
    rec=P.build(E,Q.unmark(F),hist,1,v)
    z=bytes(Q.packet(rec));assert Q.qcheck(E,clock,F,b'',z,ep)
    qchecks+=1;packbits+=len(z)
    u=tuple(Q.unmark(Q.fields(z)[-1]));assert u==v
    mask={v[0]} # row-local erased address 0 or 1
    relax=[];real=[]
    for w in words:
        ok=bool(Q.val(F,marked(w)));assert ok==(v==w);valchecks+=1
        hit=all(w[i]==u[i] for i in range(m) if i not in mask)
        completions=[a for a in words if all(a[i]==w[i] for i in range(m) if i not in mask)]
        assert len(completions)==2
        canrepair=any(Q.val(F,marked(a)) for a in completions)
        assert canrepair==hit;repairchecks+=len(completions)
        relax.append(hit);real.append(canrepair)
    # Explicit one exceptional fallback word (not claimed genuine Q).
    # Diagnose a guard which skipped packet validation once on an invalid
    # repair address. It has one BAD external word despite any #record copies.
    bad=next(j for j,h in enumerate(real) if not h)
    relax[bad]=True
    assert sum(h and not g for h,g in zip(relax,real))==1
    actual.append((relax,real))
# Exact arbitrary actual matrix factorization B=U I; peeling over
# Z/4Z with scale 2 ensures all nonzero supports survive modulo 4,
# while reduction modulo 2 loses every hit.
U=[tuple(2*int(h) for h in hit) for hit,_ in actual]
V=[tuple(int(i==j) for i in range(len(words))) for j in range(len(words))]
chosen=peel(V,2,2,1)
assert all(any(dot(u,V[j],4) and real[j] for j in chosen) for u,(_,real) in zip(U,actual))
# Sharpness: drop all witness comparison, retain one genuine Q per row.
# Full relaxed matrix J rank one; singleton true witness per row. There
# are N-1 invalid external words per row and N chosen columns necessary.
r1=[(2,) for _ in words]
ix=peel(r1,2,2,len(words)-1)
assert len(ix)==len(words)
assert len(peel(r1,2,2,len(words)-2))==len(words)-1
print('genuine historical Q packets',qchecks,'packet bits',packbits,'raw Val checks',valchecks,
      'row-local exact completion tests',repairchecks,'false fallback row bounds',len(actual))
print('rank-one complete-comparison omission sharpness',len(words),'columns;',
      'no claim low width for arbitrary real W')
