"""Actual native Horn transport closure, nonlinear bijection and tensor product."""
from pathlib import Path
import collections,itertools
old=Path(__file__).resolve().parents[2]/'C2937_C2944/G2940/controls.py'
ns={'__file__':str(old)}
exec(old.read_text().split('counts=collections.Counter()')[0],ns)
ctx=ns['ctx'];Q=ns['Q'];N=ns['N'];raw=ns['raw'];packet=ns['packet'];legal=ns['legal']
Frows,Grows=ns['Frows'],ns['Grows'];back,forth=ns['back'],ns['forth']
evalw,evG=ns['evalw'],ns['evG']
y=(0,0,0)
A=[(1,-1)]+Frows(y)[1:-3];B=Grows(y)[:-3]
C=[(1,-1)] # independent free bit
E=[(-1,1),(1,)] # satisfiable, but no positive seed
def combine(F,G,width):
    return F+[tuple((1 if l>0 else -1)*(abs(l)+width) for l in c) for c in G]
D=combine(B,C,10);H=combine(E,A,1)
names=['A','B','C','D','E','H']
rows=[A,B,C,D,E,H];keys=list(map(raw,rows));width=[7,10,1,11,1,8]
assert len(set(keys))==6
def val(i,w):return N.raw_verify(keys[i],w)
# Rules: actual circuit transport, and independent witness product/projections.
edges=[(0,1,forth),(1,0,back),(3,1,lambda z:z[:10]),(3,2,lambda z:z[10:]),
       (5,4,lambda z:z[:1]),(5,0,lambda z:z[1:])]
joins=[(1,2,3,lambda a,b:tuple(a)+tuple(b)),(4,0,5,lambda a,b:tuple(a)+tuple(b))]
seeds=[(0,evalw((0,0,0))),(2,(0,)),(4,(0,)),(5,())]
# finite closure, store concrete verified witness per newly reached vertex
picked={i:tuple(w) for i,w in seeds if val(i,w)}
iterations=0
while True:
    oldcount=len(picked)
    for i,j,f in edges:
        if i in picked and j not in picked:
            w=f(picked[i]);assert val(j,w);picked[j]=w
    for i,j,k,f in joins:
        if i in picked and j in picked and k not in picked:
            w=f(picked[i],picked[j]);assert val(k,w);picked[k]=w
    iterations+=1
    if len(picked)==oldcount:break
assert set(picked)=={0,1,2,3}
# Actual code reads harmless first literal orientation, matching closure.
# This is a fixture, not the general self-specializing graph solver.
ctx['code'],ctx['parsed']=ctx['literal_code']((0,0,0),False)
certs=[packet(F,picked.get(i)) for i,F in enumerate(keys)]
assert all(c.yes==(i in picked) and c.t==7 for i,c in enumerate(certs))
counts=collections.Counter()
def check(i,w):
    assert legal(keys[i],certs[i],w)
    counts['native_Q']+=1
for i,w in seeds:check(i,w)
sats=[]
for i,n in enumerate(width):
    xs=[]
    for w in itertools.product((0,1),repeat=n):
        if val(i,w):xs.append(w)
        counts['Val']+=1
    sats.append(xs)
# Even allowing ANY genuine earlier YES witness, not just chosen one,
# valid transport candidates stay in marked set.
for i in picked:
    for w in sats[i]:
        q=packet(keys[i],w);assert legal(keys[i],q,())
        read=tuple(Q.unmark(q.assignment));assert read==w
        check(i,read);counts['genuine_teacher']+=1
        for u,v,f in edges:
            if u==i:
                z=f(read);assert val(v,z) and v in picked;check(v,z)
                counts['unary']+=1
for i,j,k,f in joins:
    if i in picked and j in picked:
        for a,b in itertools.product(sats[i],sats[j]):
            z=f(a,b);assert val(k,z) and k in picked;check(k,z);counts['product']+=1
    # Actual semantic join soundness also checked for unmarked components.
    for a,b in itertools.product(sats[i],sats[j]):
        assert val(k,f(a,b));counts['join_semantics']+=1
for i,j,f in edges:
    for w in sats[i]:
        assert val(j,f(w));counts['edge_semantics']+=1
# Unmarked keys are genuinely satisfiable; recipe excludes their positive
# candidates because no roots/teachers/transport into them are enabled.
for i in (4,5):
    assert sats[i]
    for w in sats[i]:assert not legal(keys[i],certs[i],w);counts['omitted_valid']+=1
print('keys',len(keys),'reached',sorted(names[i] for i in picked),'closure iterations',iterations,
      'exact support counts',[len(xs) for xs in sats])
print(dict(counts))
