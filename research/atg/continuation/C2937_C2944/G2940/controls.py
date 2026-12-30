"""Actual bidirectional nonlinear gate transport / finite pair KPT game."""
from pathlib import Path
import itertools,sys,collections
old=Path(__file__).resolve().parents[2]/'C2929_C2936/G2932/controls.py'
ctx={'__file__':str(old)}
# Reuse exact prior native table and circuit helpers, not prior fixtures.
src=old.read_text().split('# Two-copy actual source relation')[0]
# Physical sign direction can be reversed by changing one live row selector.
src=src.replace('def literal_code(y):','def literal_code(y,flip=False):').replace('dst=q if a==1 else q+1','dst=q if (a==1)!=flip else q+1')
exec(src,ctx)
Q=ctx['Q'];N=ctx['N'];raw=ctx['raw'];lit=ctx['lit']
gates=ctx['gates'];outs=ctx['outs'];gateRows=ctx['gateRows']
f=ctx['f'];evalw=ctx['evalw'];Frows=ctx['target']
packet=ctx['packet'];legal=ctx['legal']
def perm(x):
    a,b,c=x;d=c^(a&b);return (a,b^d,d)
def inv(u):
    a,b,c=u;d=b^c;return (a,d,c^(a&d))
# Nonlinear inverse Toffoli/CNOT block, then literally copied f gate relation.
# x=(u1,v2,v3), original gates 4..7 map to fresh 7..10.
pre=[(4,(2,3),lambda b,c:b^c),(5,(1,4),lambda a,b:a&b),(6,(3,5),lambda c,d:c^d)]
wire={1:1,2:4,3:6,4:7,5:8,6:9,7:10}
gs=pre+[(wire[j],tuple(wire[i] for i in I),g) for j,I,g in gates]
def Grows(y):
    return [(1,-1)]+[c for j,I,g in gs for c in gateRows(j,I,g)]+[(lit(wire[i],b),) for i,b in zip(outs,y)]
def evG(u):
    z=[None]+list(u)
    for j,I,g in gs:
        assert j==len(z);z.append(int(g(*(z[i] for i in I))))
    return tuple(z[1:])
def back(z):return tuple(z[wire[i]-1] for i in range(1,8))
def forth(z):
    x=z[:3]
    return evG(perm(x))
# Gate rows of F are a literal projection subset of G after wire renaming.
def project_row(c):return tuple(lit(wire[abs(l)],l>0) for l in c)
counts=collections.Counter()
for y in itertools.product((0,1),repeat=3):
    F=raw(Frows(y));G=raw(Grows(y))
    assert all(project_row(c) in Grows(y) for c in Frows(y)[1:])
    goodF=[];goodG=[]
    for z in itertools.product((0,1),repeat=7):
        ok=N.raw_verify(F,z);counts['F_assignments']+=1
        if ok:
            goodF.append(z);zp=forth(z)
            assert N.raw_verify(G,zp) and back(zp)==z
            counts['forward']+=1
    for zp in itertools.product((0,1),repeat=10):
        ok=N.raw_verify(G,zp);counts['G_assignments']+=1
        if ok:
            goodG.append(zp);z=back(zp)
            assert N.raw_verify(F,z) and forth(z)==zp
            counts['reverse']+=1
    assert len(goodF)==len(goodG)==1
    # Both orientations. The same fixed raw F/G first query order is used.
    for flip in (False,True):
        ctx['code'],ctx['parsed']=ctx['literal_code'](y,flip)
        assert ctx['payload'](ctx['parsed'])==y
        x=goodF[0];z=goodG[0]
        pF=packet(F,x);pG=packet(G,z)
        assert pF.yes!=pG.yes and pF.t==pG.t==7
        assert legal(F,pF,()) and legal(G,pG,())
        counts['genuine_initial_Q']+=2
        if pF.yes:
            # First YES, transfer to G challenge; conflict at second query.
            reply=tuple(Q.unmark(pF.assignment));candidate=forth(reply)
            assert candidate==z and not legal(G,pG,candidate)
            counts['YES_first_second_fails']+=1
        else:
            # First NO: dummy accepted; G produces only valid reply; repeat F.
            reply=tuple(Q.unmark(pG.assignment));candidate=back(reply)
            assert candidate==x and not legal(F,pF,candidate)
            counts['NO_first_third_fails']+=1
        # Exhaust true NO rejection condition on all possible complete
        # challenges to the selected negative key; exact native Q and Val.
        neg,rec,width=(F,pF,7) if not pF.yes else (G,pG,10)
        for a in itertools.product((0,1),repeat=width):
            assert legal(neg,rec,a)==(not N.raw_verify(neg,a))
            counts['native_negative_checks']+=1
print(dict(counts))
print('physical nonlinear inverse block 3 gates, copied f gate block 4 gates, distinct raw keys, both orientations')
