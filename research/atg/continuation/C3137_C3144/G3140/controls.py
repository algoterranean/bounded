"""Actual adaptive source path miters with old Q and ER-bearing alias."""
from pathlib import Path
import importlib.util,contextlib,io
from itertools import product
base=Path(__file__).resolve().parents[2]
sp=importlib.util.spec_from_file_location('g3124',base/'C3121_C3128/G3124/controls.py')
T=importlib.util.module_from_spec(sp)
with contextlib.redirect_stdout(io.StringIO()):sp.loader.exec_module(T)
S,R,G,N,Q,P=T.S,T.R,T.G,T.N,T.Q,T.P
h=6;q=3
rows0=[N.Row(q+1,(0,)*5+(1,)*6)]*(q*N.SCAN_D)
inds=[N.scan_index(1,i,(0,)*5) for i in range(4)]
inds.extend(N.scan_index(1,i,(1,0,0,0,0)) for i in (0,1))
for i in inds:rows0[i]=N.Row(0,(0,)*5+(1,)*6)
E0=bytearray(N.serialize(rows0,q,5))
positions=[q+1+i*(N.width(q)+22)+N.width(q)-1 for i in inds]
D=[];gates=[];nv=h
def gate(i,j,t):
    global nv
    z=nv;nv+=1;D.extend(G.gclauses(i,j,z,t));gates.append((i,j,z,t));return z
xor=(0,1,1,0);And=(0,0,0,1);Or=(0,1,1,1)
g=gate(0,1,xor);left=gate(4,5,xor);right=gate(2,3,And)
l=gate(g,left,(0,1,0,0));r=gate(g,right,And);selected=gate(l,r,Or)
outputs=[gate(selected,i,And) for i in range(h)]
w0=nv;nv+=1;w1=nv;nv+=1;D.extend([[(w0,True)],[(w1,False)]])
# Two paid proof suites. Actual source branches on g and THEN reads a
# different predicate coordinate. Only chosen predicate is observed.
records=0;proofs=[];goals={};crossreject=0
for b,loc in ((0,left),(1,right)):
    obs=[(g,bool(b)),(loc,False)]
    V=[(g,bool(b)),(selected,False),(w0,True),(w1,False)]+[(v,False) for v in outputs]
    goals[b]=V
    for v in V:
        F=D+[[p] for p in obs]+[[(v[0],not v[1])]]
        E=P.ER(S.signed(F),G.width(F))
        for z0 in (l,r,selected):E.rup((-(z0+1),))
        for z0 in outputs:E.rup((-(z0+1),))
        fin=E.rup(())
        rs,fin=P.expand(E,fin);p=P.encode_proof(rs,fin)
        assert P.check_er_native(P.raw(F),p);records+=len(rs);proofs.append(p)
        if v==(selected,False):
            wrong=D+[[(g,not bool(b))],[(loc,False)],[(selected,True)]]
            assert not P.check_er_native(P.raw(wrong),p);crossreject+=1
    # Actual selected source target is not implied by a wrong path.
    wrong=D+[[(g,not bool(b))],[(loc,False)],[(selected,True)]]
    # For both branches there is a concrete off-path satisfying valuation.
    # Check later below; also reject one syntactically altered proof.
    assert not P.check_er_native(P.raw(F),p[:-1])
core=[[(0,True),(1,True)]]
body,drop,_,z=R.mk_alias(core,0);B=[c for i,c in enumerate(body) if i not in drop]
p,_,_=T.active_chain(B,body[drop[0]],4)
raw=N.encode_formula(S.frame(body,drop,[p]));key,d=S.normalize(raw)
assert d and N.raw_verify(key[1:],[1,0])
badcl=[(0,False),(1,True),(z,True)];assert badcl in B
other=next(zz for _,_,zz,_ in d[1][2] if zz!=z)
fibers=[[],[]];passing=[0,0];offpath=[0,0];checks=0;states=[set(),set()];truth=[]
for x in product((0,1),repeat=h):
    E=E0.copy()
    for pos,b in zip(positions,x):E[pos]=b
    dec=N.parse(E,5);assert dec is not None
    xx=tuple(E[p] for p in positions);assert xx==x
    a=list(x)+[0]*(nv-h)
    for i,j,k,t in gates:a[k]=t[2*a[i]+a[j]]
    a[w0]=1;a[w1]=0
    assert N.raw_verify(N.encode_formula(D),a)
    b=a[g];loc=right if b else left;v=a[loc]
    assert v==a[selected]
    # Adaptive source actual key branch id and selected-gated signs.
    current=N.encode_formula([[(0,bool(b))]]+[[(i+1,not bool(a[o]))] for i,o in enumerate(outputs)])
    if not v:
        assert all(a[i]==s for i,s in goals[b]);fibers[b].append(x)
        target=N.encode_formula([[(0,bool(b))]]+[[(i+1,True)] for i in range(h)])
        assert G.normalize(current)[0]==G.normalize(target)[0]
    if a[left]==0 and a[g]==1 and a[selected]==1:offpath[0]+=1
    if a[right]==0 and a[g]==0 and a[selected]==1:offpath[1]+=1
    w=R.lift(d,[1,0]);w[z]=v
    if not v:w[other]^=x[0]
    assert N.raw_verify(key[1:],R.project(d,w))
    assert N.raw_verify(raw,w)==bool(v)
    if not v:
        assert not any(w[i]==s for i,s in badcl);states[b].add(tuple(w))
    qq,tab=dec;m=N.Machine(raw,5,qq,lambda s,u,v:tab[N.scan_index(s,u,v)])
    H=[Q.snap(m)];m.step();H.append(Q.snap(m));assert m.s==qq+1
    rec=Q.build(E,raw,H,3,None)
    ok=Q.check_q(E,Q.mark(raw),Q.mark([1]*3),Q.mark(w),rec,dec)
    assert ok==(not bool(v));checks+=1;passing[b]+=int(ok)
    truth.append((x,v))
assert list(map(len,fibers))==[16,24]
assert all(offpath) and all(len(s)>1 for s in states)
# Both observed branch paths have nonzero equal-observation mutations
# relative to their actual origin (translated variable set).
origins=[(0,)*h,(1,0,0,0,0,0)]
for origin,fs in zip(origins,fibers):
    assert origin in fs and any(x!=origin for x in fs)
# Actual global mux Boolean polynomial has degree 3; local paths have
# degree sums 1+1 and 1+2. Exact Mobius coefficients, not sampling.
A=[0]*(1<<h)
for x,v in truth:A[sum(b<<i for i,b in enumerate(x))]=v
for i in range(h):
    for s in range(1<<h):
        if s>>i&1:A[s]^=A[s^(1<<i)]
assert max(s.bit_count() for s,b in enumerate(A) if b)==3
print('actual adaptive source',h,'private bits','paid defining clauses',len(D),'path ER proofs',len(proofs),'proof records',records,'cross-path rejects',crossreject,'native Q',checks)
print('path fibers',list(map(len,fibers)),'actual passing Q',passing,'distinct raw candidates',list(map(len,states)),'off-path counterexamples',offpath,'global ANF degree',3,'path degree sums',[2,3],'raw prior bits',len(raw))
