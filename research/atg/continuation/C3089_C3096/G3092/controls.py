"""Actual pooled native query projection, mutable candidates not copied into Q."""
from pathlib import Path
base=Path(__file__).resolve().parents[2]
s=(base/'C3073_C3080/R3073/controls.py').read_text()
s=s[:s.index('a,fa=alloc(0)')]+'''
# Full submitted candidate exposes all switch bits in order. For a unit
# formula this over-width word is always invalid, independently of code.
# Preserving it would freeze every mutable switch (full rank h), whereas
# preserving its exact native Val is merely the constant false bit.
def challenge():return tuple(v for g in groups for v in vals(g))
c0=challenge();a,fa=alloc(0);c1=challenge()
assert c0!=c1 and len(c1)>1 and not N.raw_verify(F0,c1)
s0,ok,r0=run(F0,c1,(1,));assert not s0 and ok
b,fb=alloc(1);c2=challenge();assert c2!=c1
# Earlier NO receipt is exact, despite differing entire submitted word.
s0,ok,r0b=run(F0,c2,(1,));assert not s0 and ok and r0==r0b
s1,ok,r1=run(F1,c2,(0,));assert not s1 and ok
# A later actual valid challenge demands F0 repair. Earliest F0 query
# was invalid; new YES accepts regenerated wide candidate anyway.
assert not run(F0,(1,),(1,))[1]
_,fpa=select(('end',a),list(range(m)))
c3=challenge();assert c3!=c2
s0,ok,ry=run(F0,c3,(1,));assert s0 and ok
# A genuine separate valid F0 challenge gives exactly that same YES Q.
assert run(F0,(1,),(1,))[2]==ry
# F1 prior NO unchanged with another changed invalid word.
assert run(F1,c3,(0,))[2]==r1
assert not run(F1,(0,),(0,))[1]
_,fpb=select(('end',b),list(range(m)))
c4=challenge();assert c4!=c3
# Preserved earlier YES despite changed submitted witness.
assert run(F0,c4,(1,))[2]==ry
s1,ok,_=run(F1,c4,(0,));assert s1 and ok
assert E==bytearray(N.serialize(rows,q,5))
assert N.parse(E,5)==(q,tuple(rows))
print('actual status-projected pooled states',q,'full challenge bits',len(c4),
      'independent candidate rank per block',m,'projected invalidity rank',0,
      'dynamic targets',a,b,'fibers',fa,fb,fpa,fpb,'native Q checks',10,
      'changed candidate at all four mutations; exact same earlier NO and YES receipts')
'''
exec(compile(s,'status_pool3092','exec'),{'__file__':__file__,'__name__':'__main__'})
