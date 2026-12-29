"""Historical raw SAT source, real returning bit chart; no arbitrary W compiler."""
from pathlib import Path
import importlib.util,sys
from lattice import *
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('z2091_codec',p)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
def lit(C):return tuple(tuple((v+1) if b else -(v+1) for v,b in cl) for cl in C)
# Four independent groups, actual raw first key has 16 disjoint 3-literal
# clauses on 48 variables, all distinct. Source evaluator shares two bits
# per group among the four raw clauses, with exact sign correction.
m=48;n=24
signs=[int(((j*11+2)%17)<8) for j in range(m)]
F1=a.encode(tuple(tuple((3*i+j,signs[3*i+j]) for j in range(3)) for i in range(16)))
C1=a.parse(F1);cs=lit(C1)
good=[]
C2=tuple(tuple((v,1) for v in (2*g,2*g+1,8+4*g+j)) for g in range(4) for j in range(4))
for cl in C2:
    for v,b in cl:good.append((1<<v,1-signs[len(good)]))
B=[];proof=[]
for j,cl in enumerate(C2):
    if j<2:
        k=len(B);v=n+j
        B.extend((cl+((v,0),),cl+((v,1),)))
        proof.append((k,k+1,v,cl))
    else:B.append(cl)
sel=n+2
B.append(((sel,0),(sel,1)))
F2=a.encode(tuple(B));assert a.parse(F2)==tuple(B)
dead=list(good)
target=((0,1),(1,1),(1,1),(0,0),(0,0),(0,0),(1,0),(1,0),(1,0))
for j,(v,b) in enumerate(target):dead[j]=(1<<v,b^signs[j])
def evaluator(y):
    assert len(y)==sel+1
    u=sum(b<<i for i,b in enumerate(y[:n]))
    return output(good if y[sel] else dead,u)
Q=[eqs(c,good) for c in cs]
E=forest(n,Q);old=mass(n,Q,E);assert old>=1<<n
bags=[set(range(4*g,4*g+4)) for g in range(4)]
D,peak=bag_compile(n,Q,bags,[],128);assert D is not None
w,M=recover(n,cs,good,D)
assert w and a.verify(F1,a.mark(w))
assert M*16==15*(1<<n)
print('actual marked F1/F2 lengths',len(F1),len(F2),'actual source rank',n)
print('single-clause optimal forest mass',old,'bag mass',M,'capacity',1<<n,'peak dictionary',peak,'actual Val PASS')
r=Random(2091)
for k in range(120):
    root=tuple(1 if j<8 else r.randrange(2) for j in range(n))
    y=root+(r.randrange(2),r.randrange(2),1)
    assert a.verify(F2,a.mark(y)) and a.verify(F1,a.mark(evaluator(y)))
    y0=y[:-1]+(0,)
    assert a.verify(F2,a.mark(y0)) and not a.verify(F1,a.mark(evaluator(y0)))
# Exact actual first three clause preimages by copy/complement substitution.
pre=[]
for cl in C1[:3]:
    z=set()
    for i,b in cl:
        k,c=dead[i];assert k.bit_count()==1
        z.add((k.bit_length()-1,b^c))
    pre.append(tuple(sorted(z)))
assert pre==[((0,1),(1,1)),((0,0),),((1,0),)]
deadRaw=a.encode(tuple(pre));assert a.parse(deadRaw)==tuple(pre)
dq=[eqs(c,dead) for c in cs[:3]]
for i,j in combinations(range(3),2):
    U,_=union(n,[dq[i],dq[j]],16);assert union_mass(n,U)<1<<n
U,k=union(n,dq,16);assert union_mass(n,U)==1<<n
print('120 actual positive/dead pairs; each pair of dead preimage clauses compatible, triple exactly covers entire affine image, raw dead key',len(deadRaw),'bits')
# Genuine overlapping bags with nonempty separators: first three group unions
# split into size-three bags with the middle two clause indices shared.
mixed=[];edges=[]
for g in range(3):
    j=len(mixed);z=4*g
    mixed.extend(({z,z+1,z+2},{z+1,z+2,z+3}));edges.append((j,j+1))
mixed.append(set(range(12,16)))
DD,k=bag_compile(n,Q,mixed,edges,128);assert DD is not None
noedge,_=bag_compile(n,Q,mixed,[],128);assert noedge is not None
assert union_mass(n,noedge)>=1<<n
ww,MM=recover(n,cs,good,DD)
assert ww and a.verify(F1,a.mark(ww)) and MM*64==63*(1<<n)
print('actual nonempty-separator mass',MM,'without separator',union_mass(n,noedge),'capacity',1<<n,'peak',k,'PASS')
