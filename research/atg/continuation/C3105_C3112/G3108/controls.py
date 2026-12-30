"""Actual functional-extension alias summary and coherent candidate projection."""
from pathlib import Path
base=Path(__file__).resolve().parents[2]
s=(base/'C3097_C3104/G3100/controls.py').read_text()
start=s.index('def core(b)')
end=s.index('# Concrete fixture canonical router',start)
s=s[:start]+'''# Actual ROOT3103 parser, functional sink normalizer and reverse lift.
root=(base/'C3097_C3104/ROOT3103/controls.py').read_text()
exec(compile(root[root.index('def parse(raw):'):root.index('def pad(')],'functional3103','exec'),globals())
root_lift=lift;root_project=project;from itertools import product
def core(b):return tuple(N.encode_formula([[(0,b)],[(1,True)]]))
C=[core(True),core(False)]
def alias(i,k):
    F=[[(0,i==0)],[(1,True)]];last=1;n=2
    for h in range(k):
        # gap, arbitrary truth table, genuine dependency on prior output
        z=n+1;n=z+1
        tab=(0,1,1,0) if (i+h+k)%2 else (1,0,1,1)
        G=gclauses(0,last,z,tab)
        # Interleave between original core clauses, preserving their order.
        for r,c in enumerate(G):F.insert(1+(r%(len(F)-1)),c)
        last=z
    return tuple(N.encode_formula(F))
def lift(i,k,w):
    key,d=normalize(alias(i,k));assert key==normalize(C[i])[0]
    return tuple(root_lift(d,w))
def proj(w):return tuple(w[:2]) # fixture surviving canonical names [0,1]
coherent=0;mismatch=0
for i,k in product(range(2),range(3)):
    F=alias(i,k);key,d=normalize(F)
    assert key==normalize(C[i])[0] and d[1]==[0,1]
    for a in product(range(2),repeat=2):
        w=lift(i,k,a);assert proj(w)==a
        assert N.raw_verify(F,w)==N.raw_verify(C[i],a);coherent+=1
    if k:
        w=list(lift(i,k,(1-i,1)));last=max(r[2] for r in d[2]);w[last]^=1
        assert N.raw_verify(C[i],proj(w)) and not N.raw_verify(F,w);mismatch+=1
'''+s[end:]
s=s.replace('return (C[i],z.yes,proj(Q.unmark(z.assignment)) if z.yes else ())','return (normalize(C[i])[0],z.yes,proj(Q.unmark(z.assignment)) if z.yes else ())')
s=s.replace('k=2 if E()[bitpos] else 0\n return 0,k,lift(0,k,(0,))','k=1 if E()[bitpos] else 0\n return 0,k,lift(0,k,(0,1))')
s=s.replace('s[2]==(1,)','s[2]==(1,1)')
s=s.replace('k=3 if z.n>len(C[0]) else 1','k=1 if z.n>len(C[0]) else 0')
s=s.replace('lift(i,k,(1-i,))','lift(i,k,(1-i,1))')
s=s.replace('run(i,k,w,(1,))','run(i,k,w,(1,1))').replace('run(i2,k2,w2,(0,))','run(i2,k2,w2,(0,1))').replace('run(i2b,k2b,w2b,(0,))','run(i2b,k2b,w2b,(0,1))')
s=s.replace('lift(1,k,(1,))','lift(1,k,(1,1))')
s=s.replace("'exhaustive alias witness projections',sum(2**(k+1) for k in range(4))*2","'coherent all-candidate exact checks',coherent,'valid core but rejected noncoherent gate witnesses',mismatch")
s=s.replace('actual alias native q','actual functional alias native q')
exec(compile(s,'functional_summary3108','exec'),{'__file__':__file__,'__name__':'__main__'})
